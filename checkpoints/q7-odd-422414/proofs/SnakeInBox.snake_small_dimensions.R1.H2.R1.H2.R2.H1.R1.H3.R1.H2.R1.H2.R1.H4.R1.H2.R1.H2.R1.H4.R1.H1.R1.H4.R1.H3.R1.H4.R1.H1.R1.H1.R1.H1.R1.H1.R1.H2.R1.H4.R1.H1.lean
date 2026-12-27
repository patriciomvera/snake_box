import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2527455 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126458467762266) (lf 141838208024582) (lf 141838208024582)) (lf 7852204085) (lf 14832836821) (lf 778303)) (node (lf 945853788618653843) (lf 11584834534455804051498) (lf 990912328639266970) (lf 3350935)) (node (lf 56628540153895) (lf 12027736546106405347334) (lf 62129454243913) (lf 3506545)) (node (lf 15906349229) (lf 1695823) (lf 1085497268139327664) (lf 113260167282716))) (node (node (node (lf 891803995215036551) (lf 136355146301546) (lf 891803995215036551) (lf 891803995215036551)) (lf 11437260579666835849238) (lf 14497276102) (lf 3260675)) (node (lf 12416393353) (lf 4362575931) (lf 123709890977949) (lf 3162443)) (node (lf 1035927981531652230) (lf 5973352521) (lf 136904835670185) (lf 3539321)) (node (lf 96768768655502) (lf 114363102445710) (lf 16309313747) (lf 126455514972206))) (node (node (lf 11476885643) (lf 66524279136281) (lf 66526963769369) (lf 3522845)) (node (lf 102814874558603) (lf 864795044787617948) (lf 12986944728738600517712) (lf 3473755)) (node (lf 58827026571307) (lf 58829174317131) (lf 15906726059) (lf 1277980)) (node (lf 132504104607919) (lf 1008921229322191048) (lf 136355885252788) (lf 119859250413626))) (node (node (lf 13892706439) (lf 101717107875993) (lf 8265118743802991411352) (lf 3211569)) (node (lf 1843357) (lf 11806492703664705568816) (lf 1892455) (lf 3457383)) (node (lf 1053937981860438154) (lf 1679437) (lf 131957302050988) (lf 100065759117336)) (node (lf 102816619602099) (lf 120410953375891) (lf 1121530463204868280) (lf 117661569302606)))) (node (node (node (node (lf 9799024774) (lf 136354072559706) (lf 9799024774) (lf 9799024774)) (lf 16443154611) (lf 16443416725) (lf 1056865)) (node (lf 954862087250813074) (lf 103916399648939) (lf 6510321755) (lf 3473729)) (node (lf 10847144912192706764806) (lf 127008023060679) (lf 66528037642313) (lf 3424627)) (node (lf 26941189349391) (lf 43435743043599) (lf 1990771) (lf 126454307012636))) (node (node (lf 1812062219) (lf 101167352135846) (lf 66526426882133) (lf 3449251)) (node (lf 50029725442067) (lf 4362575925) (lf 1008927827197329564) (lf 3440975)) (node (lf 3825606697) (lf 14027399367) (lf 1117020816129196200) (lf 3391869)) (node (lf 62125695688749) (lf 62127843434573) (lf 1099011914909499570) (lf 105565330604086))) (node (node (lf 1155085) (lf 35737953443865) (lf 119311441764505) (lf 3260709)) (node (lf 14698111115) (lf 4362592311) (lf 12987084341976316444752) (lf 3375457)) (node (lf 58827026554891) (lf 12175328519691929477130) (lf 1062978719843958954) (lf 1572928)) (node (lf 1080961229026328744) (lf 63227757764691) (lf 66527500640313) (lf 131953878499386))) (node (node (lf 1204243) (lf 136902151184565) (lf 52233044189267) (lf 3326259)) (node (lf 12953297049) (lf 106115490054320) (lf 1612345848116068390) (lf 3342697)) (node (lf 3288703019) (lf 6241787981) (lf 62129722695729) (lf 117657945423896)) (node (lf 102816619585683) (lf 1089988771796639890) (lf 1990843) (lf 128656685744206)))) (node (node (node (node (lf 4764852231) (lf 133055940280416) (lf 4764852231) (lf 4764852231)) (lf 12685058197) (lf 12617996333166656897094) (lf 8658034753)) (node (lf 47830433718279) (lf 12550824107) (lf 6241869853) (lf 3178821)) (node (lf 127005875314855) (lf 127008023044231) (lf 13282196226605859799080) (lf 3342709)) (node (lf 11142112669538808283150) (lf 12322848423038629232654) (lf 1666395641519816786) (lf 136349911810076))) (node (node (lf 5033385995) (lf 12282380454) (lf 66526426882121) (lf 3383707)) (node (lf 50031738707979) (lf 106115557187765) (lf 6510338135) (lf 3359063)) (node (lf 12416524455) (lf 14564335817) (lf 59930564976683) (lf 3359103)) (node (lf 62126769446957) (lf 62128917192777) (lf 7852679221) (lf 123157516910646))) (node (node (lf 1171471) (lf 94298575369917379513745432) (lf 136903762043081) (lf 3162411)) (node (lf 10478164998020038606868) (lf 4228309039) (lf 123709823844560) (lf 3490145)) (node (lf 96218878664843) (lf 120410282221707) (lf 7315742765) (lf 1835104)) (node (lf 1466419) (lf 12470404365078758055954) (lf 13872528070709319761976) (lf 117660629778496))) (node (node (lf 3422773267) (lf 7084382990303170461848) (lf 12765570287955624935450) (lf 3522871)) (node (lf 434221) (lf 1745097) (lf 127008828350631) (lf 3457387)) (node (lf 7315267629) (lf 14027432139) (lf 13577380161132188991536) (lf 128653061865496)) (node (lf 1089971177462849682) (lf 6241853525) (lf 133056612221114) (lf 119861129461846)))) (node (node (node (node (lf 11208302727) (lf 133056342933606) (lf 11208302727) (lf 11208302727)) (lf 31339772796951) (lf 12617996332616565440534) (lf 3162371)) (node (lf 1253401) (lf 1548349) (lf 6241820701) (lf 3342661)) (node (lf 127005875298439) (lf 1646665) (lf 136904835915977) (lf 3424633)) (node (lf 96218744414351) (lf 113813078204559) (lf 16443662563) (lf 113261375242286))) (node (node (lf 11476770955) (lf 35737953558569) (lf 53332287332377) (lf 3244315)) (node (lf 10537361547) (lf 106115557138589) (lf 6376054863) (lf 3490135)) (node (lf 15637881001) (lf 15638012041) (lf 1630361895557480490) (lf 3473791)) (node (lf 106114751783085) (lf 132505178595529) (lf 136905641320661) (lf 136351656640566))) (node (node (lf 11745222795) (lf 136901614297269) (lf 136903762026649) (lf 3408175)) (node (lf 1269903) (lf 11806208975238779568176) (lf 194621209362531) (lf 3309923)) (node (lf 129205167055019) (lf 1053962173398221003) (lf 132507057873101) (lf 1982578)) (node (lf 63225878470707) (lf 118211795902611) (lf 136904835801273) (lf 128655746220096))) (node (node (lf 12013707411) (lf 9150449853405299277976) (lf 121510733373595) (lf 3359035)) (node (lf 1482925) (lf 47834058006599) (lf 127558852591782) (lf 3375473)) (node (lf 15906218155) (lf 14832771277) (lf 132507057660081) (lf 95667980976156)) (node (lf 4094074931) (lf 14564368595) (lf 1711438234930348092) (lf 131955757547606))))) (node (node (node (node (node (lf 1138823) (lf 128657491050586) (lf 1138823) (lf 1138823)) (lf 12416622771) (lf 16443449557) (lf 210015311609918)) (node (lf 10182981059645284720658) (lf 11584834534455804051482) (lf 1810525) (lf 3375425)) (node (lf 56628540203047) (lf 118211393167559) (lf 62129454243881) (lf 3539313)) (node (lf 8707709976289488486540) (lf 44535523139655) (lf 132506990543024) (lf 117658213859356))) (node (node (node (lf 92369178402950) (lf 133057014022256) (lf 92369178402950) (lf 92369178402950)) (lf 11437260579116744491030) (lf 14430126278) (lf 3293443)) (node (lf 14564139161) (lf 4094124085) (lf 121510733455517) (lf 3342667)) (node (lf 3288670247) (lf 7047094345) (lf 1117024664621465800) (lf 3187075)) (node (lf 96218677297294) (lf 113813011087502) (lf 16309313715) (lf 133052584837166))) (node (node (lf 13624369291) (lf 35737953542169) (lf 66526426767385) (lf 3178789)) (node (lf 12550627475) (lf 851282596235411612) (lf 12987084341976450695256) (lf 3490139)) (node (lf 58827831877675) (lf 58829979639883) (lf 130307900137643) (lf 1425454)) (node (lf 132504104607917) (lf 1080978823360118984) (lf 2039929) (lf 123157785346106))) (node (node (lf 113811198697607) (lf 136901614297257) (lf 9150562459341049888920) (lf 3162419)) (node (lf 1581209) (lf 12953559225) (lf 57731273482279) (lf 3506535)) (node (lf 1053944578930204810) (lf 5436448843) (lf 130307833036972) (lf 102264782405656)) (node (lf 100617462112403) (lf 133605092909203) (lf 136904768684216) (lf 119860592590926)))) (node (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 12685090997) (lf 9003002018649834406036) (lf 1056833)) (node (lf 954862087519248530) (lf 12685107379) (lf 53332555816989) (lf 3506497)) (node (lf 100617059377319) (lf 127008023109831) (lf 66528037642281) (lf 3473779)) (node (lf 11142112670088899674150) (lf 12322848423588720623686) (lf 64329148555347) (lf 128653330300956))) (node (node (lf 2885804043) (lf 12349530290) (lf 53332287348809) (lf 3482023)) (node (lf 50029725442059) (lf 4362575917) (lf 1008927827197264028) (lf 3457359)) (node (lf 7046832169) (lf 14564270279) (lf 1117024664621220008) (lf 3416479)) (node (lf 35737416622121) (lf 53331750412361) (lf 2007157) (lf 113261912113206))) (node (node (lf 95118293049483) (lf 66524816023593) (lf 123709622509769) (lf 3309861)) (node (lf 14698373275) (lf 4362592303) (lf 15101305049) (lf 3408225)) (node (lf 10994520702001000833034) (lf 120410416455883) (lf 1941613) (lf 1687630)) (node (lf 1080969475564880044) (lf 63228026200147) (lf 13872528070710125199448) (lf 133053390143546))) (node (node (lf 5570207763) (lf 136901614280857) (lf 52233044189259) (lf 3359031)) (node (lf 15100780697) (lf 630857) (lf 1612345298024710182) (lf 3359083)) (node (lf 4094009387) (lf 7315529805) (lf 62129722499121) (lf 119856968712216)) (node (lf 133603213631667) (lf 1089990970819895442) (lf 1925339) (lf 131955220676686)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 16443220149) (lf 12617996333166656897046) (lf 8657969249)) (node (lf 47832447000599) (lf 12550824091) (lf 6510321749) (lf 3195205)) (node (lf 100617059360903) (lf 963883583378350214) (lf 136905372803303) (lf 3252619)) (node (lf 97318524510375) (lf 114912858300615) (lf 1666395641519816754) (lf 100067235512366))) (node (node (lf 5033517067) (lf 1515577) (lf 48934106505241) (lf 3211535)) (node (lf 10404224881745549475850) (lf 106115557187757) (lf 6510338127) (lf 3408215)) (node (lf 15637749927) (lf 15638077641) (lf 1630362445917470794) (lf 3383707)) (node (lf 62126769446953) (lf 123709085573325) (lf 8121131093) (lf 126456051843126))) (node (node (lf 43433863536651) (lf 94300641405253634983526424) (lf 119311441666201) (lf 3244331)) (node (lf 10478164998020038606860) (lf 1581121) (lf 1859683) (lf 3514795)) (node (lf 129204361732267) (lf 129207314800843) (lf 7584194637) (lf 1884262)) (node (lf 63225610018867) (lf 12470512451469814947858) (lf 136905641238745) (lf 119859653066816))) (node (node (lf 5570256915) (lf 9150449853405433594008) (lf 12765570287405265141786) (lf 3211577)) (node (lf 160532187676712) (lf 1745101) (lf 127558852821190) (lf 3244397)) (node (lf 7315365933) (lf 14832738507) (lf 13577380161132188794928) (lf 131951596797976)) (node (lf 1089973376486105234) (lf 7852466261) (lf 7852630109) (lf 123159664394326)))) (node (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 30239992635415) (lf 119311441748167) (lf 3187075)) (node (lf 31337759301641) (lf 35738222026805) (lf 6241755165) (lf 3162439)) (node (lf 819750800968704134) (lf 5436416071) (lf 136904835915945) (lf 3449251)) (node (lf 792729753094504590) (lf 114363102478534) (lf 16443662547) (lf 117659421818926))) (node (node (lf 10403045515) (lf 35737953558553) (lf 66526426865689) (lf 3293467)) (node (lf 12550643867) (lf 106115557073053) (lf 1843297) (lf 3359067)) (node (lf 15637749897) (lf 8560262142083443769480) (lf 15906726115) (lf 3506559)) (node (lf 132503030849709) (lf 132506252353743) (lf 136905641320629) (lf 105565599039546))) (node (node (lf 13892706443) (lf 106115288719529) (lf 136904298930377) (lf 3440943)) (node (lf 1261710) (lf 96718788228421268288241712) (lf 15705358563) (lf 3359079)) (node (lf 129204361715851) (lf 981897982156300426) (lf 132507057873069) (lf 2031736)) (node (lf 63225610002451) (lf 120410819158163) (lf 136905574121688) (lf 131954281152576))) (node (node (lf 12013756563) (lf 1531963) (lf 120410684874907) (lf 3391803)) (node (lf 12081004712) (lf 56630687899719) (lf 127008761233574) (lf 3441009)) (node (lf 12685025453) (lf 15906513101) (lf 132506789224625) (lf 100066027552796)) (node (lf 7852171315) (lf 14832804051) (lf 1711438234393477180) (lf 133055269191766))))) (node (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 12685058227) (lf 14564368533) (lf 1056889)) (node (lf 99516071190675) (lf 11584834534455803985946) (lf 53332555817045) (lf 3408193)) (node (lf 56628003266567) (lf 127007486189767) (lf 66527500755017) (lf 3359091)) (node (lf 1433647) (lf 44535523139599) (lf 132506722107568) (lf 119857237147676))) (node (node (node (lf 109962438189190) (lf 136355548954736) (lf 109962438189190) (lf 109962438189190)) (lf 101717107957927) (lf 1777753) (lf 3326211)) (node (lf 972878684850651272) (lf 4094124077) (lf 121510733389981) (lf 3359055)) (node (lf 3825541159) (lf 7047159881) (lf 1117024664621465768) (lf 3219847)) (node (lf 1450033) (lf 1712209) (lf 16309182643) (lf 136351119769646))) (node (node (lf 13624500363) (lf 66524816023605) (lf 123709622509781) (lf 3195173)) (node (lf 14698111123) (lf 864795044384964764) (lf 12987084341976450695248) (lf 3539291)) (node (lf 32438747488267) (lf 50033081278475) (lf 15772442795) (lf 1490998)) (node (lf 132504104607913) (lf 1080987069898653896) (lf 66528306077785) (lf 126456320278586))) (node (node (lf 13892968591) (lf 136901614297241) (lf 9150593986187708924056) (lf 3277107)) (node (lf 1843353) (lf 12953559217) (lf 1612345848116297798) (lf 3211625)) (node (lf 1053944579064422538) (lf 6241755211) (lf 131957301805228) (lf 105563317338136)) (node (lf 133602945179827) (lf 1089990970954121427) (lf 1990891) (lf 123159127523406)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 12416622741) (lf 1761367) (lf 8658034801)) (node (lf 954862087519273109) (lf 12685107371) (lf 6241869909) (lf 3522881)) (node (lf 127005338443943) (lf 118211393151111) (lf 13282160193960348811304) (lf 3506547)) (node (lf 11142112670088899674126) (lf 12322848423588720623630) (lf 64329148555315) (lf 131951865233436))) (node (node (lf 5033287691) (lf 101167352135846) (lf 66526963769431) (lf 3514795)) (node (lf 50031738724379) (lf 4362575901) (lf 995415378645057692) (lf 3490127)) (node (lf 7046897705) (lf 15638012103) (lf 1925227) (lf 3441021)) (node (lf 62125695688745) (lf 62128917192783) (lf 8121131123) (lf 117659958689846))) (node (node (lf 112160656171146) (lf 66524816023577) (lf 136904298930391) (lf 3326245)) (node (lf 8043618171440365453450) (lf 4228341815) (lf 15101305041) (lf 3440993)) (node (lf 10994736874783114616842) (lf 129206509478091) (lf 7584194667) (lf 1753174)) (node (lf 1080969475564880040) (lf 63228026216531) (lf 13872528070710125199416) (lf 136351925076026))) (node (node (lf 1812127763) (lf 136902151184553) (lf 12765570287955625001034) (lf 3408183)) (node (lf 15101075613) (lf 178126521466952) (lf 128108608643239) (lf 3391851)) (node (lf 4094042157) (lf 5436448781) (lf 62129454063665) (lf 123155503644696)) (node (lf 133602945163411) (lf 6241820755) (lf 1925307) (lf 133054732320846)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 1499191) (lf 12617969311018801217558) (lf 8657969217)) (node (lf 47832446984211) (lf 12550758555) (lf 6510321741) (lf 3260741)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 132506789404873) (lf 3375481)) (node (lf 97318524510351) (lf 114912858300559) (lf 1666395641519685682) (lf 102266258800686))) (node (node (lf 9597722763) (lf 35737953558581) (lf 66526426882073) (lf 3277077)) (node (lf 10404368996933625331722) (lf 103916399665309) (lf 6376087639) (lf 3424599)) (node (lf 12416589993) (lf 14027399305) (lf 1630362445917470762) (lf 3408255)) (node (lf 11215908654132681343016) (lf 132505178595533) (lf 8121131061) (lf 128655075131446))) (node (node (lf 43433863536647) (lf 106115288719541) (lf 136903762043033) (lf 3309867)) (node (lf 14832345243) (lf 35738356260921) (lf 63229100089443) (lf 3539297)) (node (lf 102815948431499) (lf 120410416439435) (lf 7584194605) (lf 1917034)) (node (lf 63225878454323) (lf 120410953392339) (lf 136905641238713) (lf 123158187999296))) (node (node (lf 5570453523) (lf 9150418326558640242840) (lf 14832853203) (lf 3277113)) (node (lf 1417385) (lf 14228750536) (lf 127558852821158) (lf 3309933)) (node (lf 11879686315) (lf 15906480331) (lf 13577380161131920359472) (lf 133051108442136)) (node (lf 1482805) (lf 5973385237) (lf 1711438234930479196) (lf 126458199326806)))) (node (node (node (node (lf 13355835527) (lf 131957099724906) (lf 13355835527) (lf 13355835527)) (lf 11437260579666835947558) (lf 118761685926086) (lf 3195139)) (node (lf 48932092846101) (lf 35738222026797) (lf 123709890978005) (lf 3342663)) (node (lf 1035923583082487942) (lf 5973286983) (lf 136905372803273) (lf 3473785)) (node (lf 96768768688294) (lf 936862535504150670) (lf 16443662515) (lf 119858445107246))) (node (node (lf 11476787339) (lf 66524816023607) (lf 66526963769417) (lf 3391773)) (node (lf 14698127515) (lf 864795044787683500) (lf 53332555800657) (lf 3391835)) (node (lf 1400875) (lf 1663051) (lf 130307900334251) (lf 3539327)) (node (lf 106114751783081) (lf 132506252353741) (lf 136905641074869) (lf 113262180548666))) (node (node (lf 113811198697611) (lf 106115288719513) (lf 136904298930329) (lf 3457327)) (node (lf 1286297) (lf 11806492703664705601592) (lf 16242229475) (lf 3408231)) (node (lf 837765199746654346) (lf 1053955576194228362) (lf 132507057627309) (lf 85772107743256)) (node (lf 11289668611578937106450) (lf 133604958691475) (lf 136905574121656) (lf 133053792796736))) (node (node (lf 14161240211) (lf 33539064487979) (lf 14698569883) (lf 3506491)) (node (lf 1368103) (lf 56630687948871) (lf 1908841) (lf 3457393)) (node (lf 11879686285) (lf 15906611405) (lf 132506990739664) (lf 102265050841116)) (node (lf 4094107701) (lf 16443416787) (lf 1056863) (lf 136353804124246))))) (node (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 12148170901) (lf 16443482325) (lf 1056881)) (node (lf 99516339626131) (lf 11584834533905444192282) (lf 53332555817037) (lf 3440961)) (node (lf 10847144907794660253702) (lf 113812943986823) (lf 66527500754985) (lf 3391859)) (node (lf 26941189349415) (lf 44535523106831) (lf 1085497268139327664) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 101167352135846) (lf 53332287348821) (lf 3350935)) (node (lf 1269787) (lf 4094124061) (lf 1008927827197329612) (lf 3408207)) (node (lf 7046766631) (lf 99135754527527676485877768) (lf 1080992019110232232) (lf 3375485)) (node (lf 35737416622125) (lf 53331750412365) (lf 133605898215603) (lf 102266795671606))) (node (node (lf 7453250302387237781643) (lf 66524279119897) (lf 136903762043093) (lf 3227941)) (node (lf 12550627467) (lf 4362592315) (lf 12987084341976450662480) (lf 3318163)) (node (lf 58827831894059) (lf 12175328513094859710474) (lf 15772246187) (lf 1523770)) (node (lf 864788446912544936) (lf 1728595) (lf 66528305946681) (lf 128655343566906))) (node (node (lf 927837190347636870) (lf 106115288703129) (lf 1794139) (lf 3309875)) (node (lf 1843393) (lf 12953526449) (lf 1612345848116297766) (lf 3309929)) (node (lf 1417261) (lf 7315497035) (lf 1974385) (lf 113259898847256)) (node (lf 102816485367955) (lf 981902380739747986) (lf 1990875) (lf 126457662455886)))) (node (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 16443187381) (lf 48934106488855) (lf 8658034785)) (node (lf 47830433718291) (lf 102816351084699) (lf 6241869901) (lf 3547567)) (node (lf 100616656707719) (lf 127007486173319) (lf 13282196222757367775272) (lf 3309941)) (node (lf 11142112670088899641358) (lf 12322848423588720590862) (lf 64329148424243) (lf 133051376877596))) (node (node (lf 2885902347) (lf 12349530278) (lf 53332287348761) (lf 3547567)) (node (lf 50031738707987) (lf 4094009373) (lf 6510338139) (lf 3162451)) (node (lf 11879653543) (lf 13490512009) (lf 59930565173323) (lf 3539325)) (node (lf 62126769446959) (lf 62128917192781) (lf 7852679253) (lf 119858981978166))) (node (node (lf 112161729912970) (lf 66524279021593) (lf 123709622509721) (lf 3162407)) (node (lf 1286173) (lf 4228341807) (lf 15101272273) (lf 3473761)) (node (lf 102816082665643) (lf 113813212455051) (lf 7315742797) (lf 1785946)) (node (lf 1080969475564863656) (lf 63228026183699) (lf 13872528070710125068344) (lf 113262583201856))) (node (node (lf 3422740499) (lf 136901614182553) (lf 12765570287955625000986) (lf 3424567)) (node (lf 123158188490904) (lf 1679561) (lf 128108608413863) (lf 3441003)) (node (lf 3288702989) (lf 7315628109) (lf 13577380161132188991568) (lf 126454038577176)) (node (lf 837769598330101906) (lf 7852433491) (lf 1794235) (lf 136353267253326)))) (node (node (node (node (lf 9597689991) (lf 131956831289446) (lf 9597689991) (lf 9597689991)) (lf 31339772796967) (lf 12617996333166656798742) (lf 8657838145)) (node (lf 47832446984199) (lf 846779546229620890) (lf 6510321693) (lf 3293509)) (node (lf 127005338427527) (lf 1035945575462789254) (lf 132506789404841) (lf 3408249)) (node (lf 97318524477583) (lf 114912858267791) (lf 1666395090623021106) (lf 105564793733166))) (node (node (lf 10403029131) (lf 66524279136309) (lf 66526963769429) (lf 3162395)) (node (lf 10537361555) (lf 103916399599773) (lf 6376087631) (lf 3473751)) (node (lf 15637815465) (lf 15638143177) (lf 1630362445917274154) (lf 3441023)) (node (lf 11216124826914795126824) (lf 123709085573321) (lf 13724918087124272185396) (lf 131953610063926))) (node (node (lf 1215997189164187654) (lf 101717107974297) (lf 136904298930389) (lf 3359023)) (node (lf 8117414155484147122316) (lf 35738222010417) (lf 194620672491619) (lf 3162467)) (node (lf 102816082649227) (lf 129206509461643) (lf 13429734148749316948012) (lf 1966192)) (node (lf 32439284424723) (lf 133605092925651) (lf 136905641107641) (lf 126456722931776))) (node (node (lf 10403094675) (lf 9150449853405433495704) (lf 14832853195) (lf 3326265)) (node (lf 1482921) (lf 1630279) (lf 1044962122311188646) (lf 3285391)) (node (lf 12684992683) (lf 13758980237) (lf 132507057856689) (lf 136349643374616)) (node (lf 3825639475) (lf 7852499029) (lf 1711438234930479164) (lf 128657222615126)))) (node (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 11437260579666835947542) (lf 14497276114) (lf 3227907)) (node (lf 119309428007061) (lf 35738222026781) (lf 123709890977997) (lf 3490121)) (node (lf 1035927981128999046) (lf 7047028807) (lf 136905372803241) (lf 3506553)) (node (lf 96768768688270) (lf 114363102478478) (lf 134706483585203) (lf 123156980039726))) (node (node (lf 13624270987) (lf 66524279136297) (lf 53332287234073) (lf 3490077)) (node (lf 102814874558611) (lf 864795044787683484) (lf 106390194929471084095537232) (lf 3440987)) (node (lf 32438747504683) (lf 50033081294923) (lf 15906726091) (lf 1245208)) (node (lf 132503030849705) (lf 132506252353737) (lf 134706416484532) (lf 117660227125306))) (node (node (lf 11745222791) (lf 136902151184567) (lf 136903761928345) (lf 3522863)) (node (lf 1581213) (lf 11806492703664705601584) (lf 16242262243) (lf 3424615)) (node (lf 1053944579064430763) (lf 1053962173263995018) (lf 131957302051020) (lf 95667712540696)) (node (lf 11289920813158069854226) (lf 133605361377491) (lf 136905573990584) (lf 136352327729216))) (node (node (lf 14161436819) (lf 34638576115755) (lf 14698504347) (lf 3522875)) (node (lf 56628003282983) (lf 56630151012359) (lf 66528037642343) (lf 3482023)) (node (lf 15906250925) (lf 8707854109071898132620) (lf 132506990739632) (lf 105563585773596)) (node (lf 3825639445) (lf 14295916693) (lf 1056831) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a63a181af0e91 0x20ae1d684b30715 0xe7a416c33105e9 0x1072417c3a30652) (w 0x20a42ba483185ee 0x1b6e39986da9067 0x20d640584ff1025 0x13fc41bc4410edd)) (q (w 0x20ee39986829073 0x209440784410ee5 0x1a36317868c907b 0x202a41fc4410e7d) (w 0x1c6241bc81b106e 0x210e34388418e36 0x1bea422c83f0eb5 0xbd2423c7190e36))) (q (q (w 0x1ccc32b445388a6 0xb2c16487929093 0x213638d86cc9097 0x173c263884f8e32) (w 0x214e27f85ca90a3 0x215631887310c05 0x1ccc38a48578e2a 0x18a438c85ce90b3)) (q (w 0x1b2439987308e33 0x2176263885b8c06 0x19e242fc6db0e29 0x18ac37046798e66) (w 0x214a430c4eb0dc3 0x20ec32b486390ae 0x219642b85cc8caf 0x14aa433c2330455)))) (q (q (q (w 0xdc441648698266 0x1be2436c3a110d7 0xd7a437c7310e66 0x18b438f487185de) (w 0x21d60ac81a290e7 0xb8243bc1030315 0x122c3c64879835e 0x215c2e7487b900a)) (q (w 0x21f639d860290af 0x47a43fc2f70741 0x22060cf81a3025e 0x1e9a441c2cf0f2d) (w 0xe8a442c2c70592 0x13fc419486d90da 0x221e0a3818c9067 0x222616582c70f29))) (q (q (w 0x131c445c5c90ae9 0x1a0c36486f905c2 0x190c3918662911b 0x8720efc0f303be) (w 0x13bc2944663847a 0xa8416d488f865a 0x170610785c09123 0x18142da82a30bed)) (q (w 0x16141bd857e9127 0x6b42858570912b 0xca41988420835b 0xc541da82f48a17) (w 0x80c0f748978652 0x226633c868283df 0x13d2435c3f910d5 0x11542f1489b822a))))) (q (q (q (q (w 0x1ca439586ca913b 0x1e4c03287aa913f 0x228631887268f27 0x1b42451c2c705bd) (w 0x229e34588a58da6 0x1bfc35548a9898a 0x1ab636986ac8d57 0x1a12314c6290cdd)) (q (w 0xb7c337c7290e56 0x22b639986ba9157 0x18b433e48af8d92 0x22ce395867a9163) (w 0x1c9a458c8b10d85 0x2e400448b5915a 0x18d437b8648916f 0x1a62041c08301e6))) (q (q (w 0x18d632682ed0c4e 0x180a45cc30b0735 0x112422947378e6e 0x22ee1ef841c88a7) (w 0x22f63ce80650fc5 0x22fe25b84b90fe1 0x1f92460c62b0cb9 0x22461c00900b6)) (q (w 0x1943cf48c580b6 0xecc17a48c78fca 0x232e06480089193 0x1ccc33548cd818a) (w 0x21ce43985ce8cd7 0x1a0a467c8430b9d 0x1c6c35a466b8cd6 0x1ac639986b091a3)))) (q (q (q (w 0x180c32e86ff0e71 0x197a469c18f0cbb 0x21cc35c465f8c5e 0x235646886a890e7) (w 0x1ee246bc1150461 0x23663d887ad085a 0x1ca246dc6b10d91 0x11542ef48dd8e56)) (q (w 0x238609980fa91bf 0x1ec43ea823d1025 0x19cc392864491c7 0x1b44262467381e6) (w 0x127417a462d8c5a 0x239e0dc80fa91cb 0xbb2474c065033d 0x189c32648eb8d22))) (q (q (w 0x7fc34c862781e6 0x6f4473464d85da 0x178c2dd88e091cf 0x229c16f48e18bbe) (w 0x1f0c25887be91db 0x23c60ab800891df 0x22479c3e1083d 0x23de06388f58186)) (q (w 0x31c47cc05901b5 0x23f646287ce91f7 0x36a47fc2d10f2d 0x1ec004490180ca) (w 0x24160e082e89207 0x1a92483c0410011 0x242e36489098e66 0x1acc35ec72b0d79)))))) (q (q (q (q (q (w 0x18243028812921b 0x43428b84f8921f 0x13a437086b69223 0x4540d14913882e) (w 0x20641e68800922b 0xb7c41d8730922f 0x20ee15687318c06 0x24663e2829f0f11)) (q (w 0x246e3e983cd0fb9 0x1de248ec5ef0bd2 0xab43c5491f855a 0x160c0bc819c9243) (w 0x246a491c3bb0376 0x13a2492c5eb0bca 0x19cc129492789fe 0x24a626a880c8ce7))) (q (q (w 0x67a045c2070115 0x225c2c2420782ae 0x24b61ec841e9257 0xccc29444498892) (w 0x7ca497c5830afe 0x682498c2090b3a 0x1cea499c10b037a 0x7a4115473b8da6)) (q (w 0xcc419b8584926b 0xcc41b883c4926f 0x1bf249cc3a10746 0x10b43d2493b8c56) (w 0x12443ff493d8f36 0xdec2b2493f8f0e 0xbc417983c48acb 0x1bae39986ea878b)))) (q (q (q (w 0xc3c1d049418e2a 0xa9c0a382849287 0x9dc07b8272928b 0x3d407c827484e7) (w 0x1c2638d870884ef 0x1c124a3c37106bd 0xdec2b147338e66 0x4e44a4c5850afe)) (q (w 0x253629485849297 0x24bc2b182ef06f6 0x254609a81c6929f 0x224a9c4af0e9d) (w 0x19bc16e495580c2 0x20024abc5f90cdf 0x1be24acc7af0206 0x1cac336495b8e66))) (q (q (w 0x2284382466d8e0e 0x228603088c48e0b 0x1c5a4aec7150ba1 0x25862fa895f91ba) (w 0x5d407d49638b9a 0x259e44c828292cb 0x4d407d496985ba 0x25b6391861892d7)) (q (w 0x25be07980010c86 0x1c1a4b8c1410292 0x1ccc38a47078e56 0x51c0c849738b26) (w 0x25de07e84ea92eb 0x25e60c6865705bd 0x24bdc1d1044d 0xc5a30cc61b0c32))))) (q (q (q (q (w 0x16b42ca461b8652 0xe8c30d839e92fb 0x58a4bfc3550c37 0x1cac32c498182ea) (w 0x26040d0467b8cf6 0xad407d49818346 0x8ec11e87769307 0x261e44c8284930b)) (q (w 0x7144c4c2c305d1 0x263607a80f71317 0x263e3e681470f49 0x6424c8c3b905e9) (w 0x18bc33f49938206 0x19fe2d685f88c5f 0x1c9a4cac10309d5 0x38c3b649978cf2))) (q (q (w 0x204c10a88e30482 0x266e1a983a29333 0x17424cec23d05c1 0x18ac344499f89fe) (w 0x26864a987508c57 0x18042fe829f12d1 0x18ae31586fc92d3 0x47237ec1d912d1)) (q (w 0x17c0044969825e 0x1d2c25987509347 0x264e3008992934b 0x19ae16e866b043d) (w 0x67a4d3c6ff0de1 0x67a4d4c17702f6 0x1cac37649ab825e 0x26b612d82e88ddb)))) (q (q (q (w 0xa024d7c3b90741 0x152c2be49b18c5e 0x1abe39186ae9367 0x1943a149b58d22) (w 0x1a8639186a0936f 0x13424dcc0e50e7d 0x13f42e849bb8776 0x12d43a749bd8b0a)) (q (w 0x27060d78756937f 0x267a4e1c8290ead 0x15342fd499f8bfa 0x271e0e8822a938b) (w 0x36a4e4c2410fbd 0x101404649cb80c2 0xbd24e6c081041a 0x108c20f8303088a))) (q (q (w 0x27461958314939f 0x10824e9c423083e 0x275e22589d58606 0xfec26883930841) (w 0x275c4e782f507f2 0x276e2a6857293b3 0x8aa36fc71b0dbd 0xc2c1d1471b83e6)) (q (w 0x277e24f82f493bb 0x108a4f0c2a70efd 0x100417a49e3803e 0x279e032839e93cb) (w 0x27a600d801f0739 0x23f63e7806111f9 0xbd2352c8590d49 0x3e40e748598696))))))) (q (q (q (q (q (q (w 0x21ae435842093d7 0x15f42c181370a51 0x27be20182f493db 0x27c6222844b05e9) (w 0xbd24f9c30d0845 0x3d413c49f588b6 0x27e60a387ba93ef 0xbd24fdc9f10841)) (q (w 0x83c2df49fd87f6 0x277a4ffc5db0bc6 0x10d42e74a01893a 0x73407a81ca9407) (w 0x1f5c26a87d88397 0x177c09c8526839b 0x4dc2f14a058bb6 0x68c0a881cf026a))) (q (q (w 0x56c0d14a078342 0x282e4d385369413 0xe8a464c3b71191 0xeec1cd4a0d80ca) (w 0x8ac098811c941f 0x1d3a509c2311423 0x17ea50ac74b096e 0x1a42318c6310e4e)) (q (w 0x1a46176800112da 0x25b63f784b71011 0x1daa50bc3bf05e9 0x8c250cc767096e) (w 0x12d43f04a1b83d6 0x1d2a45fc8bf0fc6 0x18d40794a1d8972 0x287650e874c8c6b)))) (q (q (q (w 0x287e3f484b90fed 0x28863fc84b90fd5 0x288e3f880ad0f05 0x17f42a684910bf5) (w 0x23b647684c2944b 0x12a625482f30955 0x22255c6d30e01 0x228a513c03b0036)) (q (w 0xd4c1cd496792ce 0x176c09c85de9453 0x13c627884dc9457 0x8aa516c25511cd) (w 0x16b442b4a2f83c6 0x28ce42d84c29463 0x11b451ac6bd0e69 0x18242448a378c06))) (q (q (w 0xd143484a39895e 0xca427c433f867e 0x113420f4a3b8666 0x28fe0c080fa947b) (w 0x290630582ad05b9 0x233e30888cf05b9 0xbc4521c3c309a1 0xdf42b14a4585e6)) (q (w 0x11b431886ba948f 0x1aee2a685328c63 0x131a524c5130b09 0x1612525c41711b6) (w 0x1744526c1a509fa 0x294612682e1149f 0x285a4fac45713e9 0x5fc5234a17877a))))) (q (q (q (q (w 0x1b02529c5850afa 0x14e423686f10dfe 0x1bfe0a880fa8de3 0x29562f585e507d5) (w 0x11c252bc30b0845 0x26ac0d14a598912 0x10c01d839e9357 0x11bc45784c294b7)) (q (w 0x189434086a294bb 0x1b42351c001068e 0xec42b744ab8956 0x9b407d46d18a02) (w 0x1ad442684c294bf 0x44428b84f48d6b 0x29861d584c6909b 0x1ae2531c4410985))) (q (q (w 0x180a39dc6030e76 0x125c5194a658e6a 0x29a62448a3294cf 0x180c394872b0e69) (w 0xbb239ac5f50e53 0x1c9c2fb46998d32 0x1ae636986b894d7 0xa1c536c62f0e79)) (q (w 0x1a3c33842878c06 0x180c10f873d0ce3 0xe7c00e839a94df 0x29ce153828294e3) (w 0x107253ac3bb14e1 0x29c418b4a77884a 0x11345024a798736 0x29f622684d094f7)))) (q (q (q (w 0x134253fc8af0989 0x2812540c37d06f6 0x21bc3014a8387fa 0x2a1627f84e490df) (w 0x3ea543c135045d 0x44427a4a898406 0x3ea546c51b1517 0x7c1894a8f84d6)) (q (w 0x13ea548c4f309ea 0x21a427d4a93861e 0x144c2ed486989e6 0x2a5e00d83a0952b) (w 0x17e254cc1330a4d 0xb41a44a9b8b56 0x105c46d84be8693 0x1a5e34b82ec953b))) (q (q (w 0x1442387c70f0b6d 0x49e27284eb024e 0x177a4dac9b505d9 0x1b4c3614a9f88b2) (w 0x29b653686028d87 0xa0a1e1c2f30785 0x70c07d4a6d94da 0x180c51a846e9543)) (q (w 0x2a8e17e838a946b 0x15f2415c2fd1055 0xfec5214aa58a26 0x2a9e07e84e69487) (w 0xe3a554c24d119d 0x97c2ef4aab85ee 0x22e03c808a955b 0x214a4e1c2d31385)))))) (q (q (q (q (q (w 0x16450448538c1a 0x29662578a589413 0x22420d6c60d0359 0xb243314891858e) (w 0x292e2588a4a8cc7 0x29a2476c61711d9 0x12c454e4aaf895e 0x29762578a5c953b)) (q (w 0x223241dc60b1075 0x164503488d8c22 0x188e3118000940f 0x2312c6250001) (w 0x187c000461d8c3a 0x631080008c3f 0x3ca310c64301e5 0x191c07946438c8a))) (q (q (w 0x191e32480f28c8b 0xbb2079c64b01e5 0x1a5417646498d26 0xc9e34f832685db) (w 0x180a325c73d0c05 0x1cac31e46038e72 0x18fe369863e8c7b 0x1902193c6d3064d)) (q (w 0x1c8c36b46418d1e 0x1a4e391869a8d1f 0x193a31bc7230c6d 0x1c8c328464f8e46) (w 0x1876392861c8ca3 0x1922321c7250c85 0x1c4c30f46498e4a 0x191638986448c3f)))) (q (q (q (w 0x191a000c6f70001 0x1bdc17646478dee 0x18ee363863a85db 0x1a5a311c6c70c45) (w 0x1a0433446958d8e 0x19de34086768cd3 0x223a312c6810c49 0x182c44846818266)) (q (w 0x1a6e16789448d2f 0x2aba34fc60d1065 0x10a434a46c78c12 0xe9434f46d38862) (w 0x1b5e1a18aa28d3f 0x253237bc6bd0d4d 0x1c4e2b1817f01ea 0x2b4539472393da))) (q (q (w 0x17dc16b85cc8e4b 0x24ec46e87150ae2 0x1cae3018a6510aa 0xb7239cc01b0461) (w 0xdf42c1473d853e 0x223e19086349067 0x224628285070c69 0x1a0a4a2c0051425)) (q (w 0x21bc2b9494d90aa 0x199e311866694e7 0xe42551c34b14f1 0x24342394aaf91aa) (w 0x2ac601f835e921b 0x158a559c3a10736 0x2ad62be858502fe 0x189a318c4910c61))))) (q (q (q (q (w 0x31c0044ab78556 0x17ec45a84709573 0x2aee1538491015a 0x228a55ec5b91529) (w 0x299255fc2a10c56 0xf40b04ac18d7a 0x2b164a682e09587 0x2b1e17088430ba1)) (q (w 0x160c2be81a509fa 0x2b2e00280cc9593 0x97c566c1ed0455 0x2b460e88866959f) (w 0x108a539c54d14e5 0xc442114ad387c6 0x1bde37b846c95ab 0x11ba56bc8dd0db9))) (q (q (w 0x1c9c2fc4ad9916a 0x297e1348a5e95b7 0xa9c0568ad90bf1 0x164429785f495b3) (w 0xe8256ec8dd08da 0xd7c01f8003062e 0x1c942c7846e95bf 0x156c2c14ae18bf2)) (q (w 0xab445585f895c7 0x1642455c5ad0922 0x23542084ae58b56 0x155c34a86f491ab) (w 0x1432573c1730deb 0x1aea574c6430dca 0x16b426a88531282 0x190c33081b69283)))) (q (q (q (w 0x2b662488ad8836f 0x18d2575c2b901f5 0x233a576c5550aa6 0x1202577c24d0542) (w 0x21bc2b74af1919a 0x2bd62a6856e95e7 0x107a57bc5131521 0x156c2bf4af9878e)) (q (w 0x12440568ae095f7 0xb84315857495c3 0x251603f89448c57 0x108a57ec2f70845) (w 0x26d41e94aff803a 0x26d61a18a3687a7 0xf02286c12d0a19 0x15342fa4a3786f2))) (q (q (w 0x155e37985569603 0x1bce184851509e5 0x2c0e2c183330afd 0x2c161b483650715) (w 0xe2c016800d0c49 0x79407d400d871e 0x172c28685ce960f 0x164403a83d08a1b)) (q (w 0xd241c540758b26 0xbdc2104349871e 0xdbc1b2853287a3 0x2c2e175850c9613) (w 0x130a586c6270dd1 0x2c462fc8b0f913e 0x229e16e88a70985 0x3ea580c5ad1601)))))))) (q (q (q (q (q (q (q (w 0x19c06d4b138412 0x13ec19684f4962b 0x2c661888420962f 0x8aa58dc68305c1) (w 0x92c34b4b1d80f6 0x25344514b1f8366 0xbf42084b218542 0x2c962e385f89647)) (q (w 0x1082593c5530add 0xc242104b298652 0xbbc28a8ab49657 0x2cb61e385948a2b) (w 0x125434c4b2f83a2 0x129425182f49663 0x1914329814c8947 0xcb44ff414d82d2))) (q (q (w 0x194e25180ee894b 0xd261a486a111d5 0xba2316c62d10f9 0x227c2fd4b3384be) (w 0x125c15384c5166b 0x13cc00f811a966f 0x80c0f94b3989ea 0x46459dc231045e)) (q (w 0xc242288420967b 0x2d0621285de967f 0x8cc1704b438466 0x10840288aaa968b) (w 0x8cc2ee4aab81b6 0x2d2628e82f4968f 0x2d2e228844705e9 0x2a425a6c51909e5)))) (q (q (q (w 0xbd25a7c4f30656 0x27fa22fc45f08b2 0x144c54a8b51880e 0x10041bc882c96a7) (w 0xbc428e89fe905b 0x2d5e2ac857c96ab 0x3ea5acc5bf0bbd 0xa8416e426f84de)) (q (w 0x2d7615088a296b7 0x27fa5afc23312f5 0x52a5b0c2f10666 0x1642328c6210ca2) (w 0x13545b1c7370e12 0x2d9e0f4823096cb 0x178a5b4c2130b7d 0x5d40e34b6b84c6))) (q (q (w 0xdc41b98a7c96db 0x2afe55f857496df 0x2dc629380f70b7d 0x23b25b9c1e90011) (w 0x78407d4b758542 0x3ea5bcc11116ef 0x22bc2384b7b84b2 0xf345914b7d8986)) (q (w 0x2d5e50b8b569647 0x160a39dc73b1645 0xcc428a4b7f874a 0x2bae15d8aea9703) (w 0x2bd25c1c2650bbd 0xacc1744af5875a 0x2e1e0f5822a970b 0x22570c2a715c1))))) (q (q (q (q (w 0x156417a4b8980fe 0x2e3618584f29717 0x2e3e1cd832b14f1 0x1a8c34e82eb0601) (w 0x54018806d0c4a 0x104c208846d08de 0x1a762de85de85d7 0xd1a351c30d0841)) (q (w 0x4721a3c8eb0d42 0xd1a350c51f0a26 0x8cc2f04b918062 0x74c2c94b938b56) (w 0x5418041d38b62 0xbaa180c4130822 0xf41cf42eb879a 0x213e42784c2972b))) (q (q (w 0x2e5e0d881b30c4d 0x406283810109cd 0x13920fbc1f703bd 0x6c08d4b9985ee) (w 0x1c3e34a870e9737 0xe7a5cec32d0735 0xf8c20f4b9f86ae 0x2e8e1ba857c9743)) (q (w 0x2e961da85131172 0x26425d3c34d0735 0x147455a4991876a 0x29e25d4c2f50772) (w 0x16125d5c2ef069a 0x2ac41d04bad826a 0x1602558c30b1172 0xc0c5594baf8a96)))) (q (q (q (w 0x1c4e1ba87129763 0x27b25d1cba31569 0xcb455a47138e26 0xbbc2f385e51566) (w 0xdcc4fe4bb38772 0x1ac445682ea93fb 0x772175c4c30d92 0x28ac54746658cca)) (q (w 0x1202547c5ab0bbe 0x19aa5dac4230732 0xe6406d4bb783b2 0x2a4a5dcc4810733) (w 0xc3c27c4bbb8232 0xfe41f54bbd8232 0x2f061858420977f 0x21a25e1c07d14ad))) (q (q (w 0x3ea5e2c4f3066e 0xc145a64bc7841e 0x146c13185dc969b 0x17442b682e09793) (w 0x22944208683098e 0x2f2e43e873710aa 0x104a255c4ab0ae9 0x114c2104bcd879a)) (q (w 0x2f3e1e6841088a7 0xa125e8c5ad119d 0x19a434c4bd39162 0x101c17a466983ba) (w 0x2f5e317828497ab 0x2f6617a837d0af9 0x178a5edc51309e5 0x6941744bdd84da)))))) (q (q (q (q (q (w 0x19840da4bdf8532 0x2cd426141b58c86 0x3ea330c4970c87 0x100c2df4b358562) (w 0x2c425f1c5dd17c3 0x3e40e44b11892e 0x16cc5764be581ee 0x2b42374be78b6a)) (q (w 0x2dd62448b7497d3 0xfd40ff806b0105 0x11bc094816f013a 0xb7445180d301a2) (w 0x1b243468641115a 0x1932035c29f0daa 0x4a40b7836d07ea 0x1ee2041c0d301a2))) (q (q (w 0x11043b0409d849a 0x22a45ae40d18f72 0xa9c2fd416f8912 0xc3423d83a283ff) (w 0xfe4436436d93e6 0x27cc18683f58842 0x77e03881de8c9b 0x229a436c05d073d)) (q (w 0x260a453c441049a 0xaa416e48a9856e 0x8042fc4983848a 0x18825f5c2a905ba) (w 0x2d725f6c1a70356 0xb724c3c2a1130e 0x3ca5f7c29b0486 0x29725f8c1a70356)))) (q (q (q (w 0x6ec0cf4bf38916 0x12fe24484be97eb 0x6724efc40113bd 0x2d5c4fa4bf782c6) (w 0x15042c14bf988ae 0x2ff642085ca97f7 0x17d4264854b16fd 0x1c5c38f88dd114a)) (q (w 0x1c5e03283a08993 0x2dfe26188af08d9 0x2abe17e8aaf1645 0x24361e6890d1645) (w 0x2b1e0d784ff158d 0x217e2e8885f09d1 0x30061268bff89fe 0x672601c133023d))) (q (q (w 0xacc59a4c05821a 0x301e1be89ec966b 0xbd2604c0ad0d35 0xd9c2b74c0b860a) (w 0x1b8c35683a90716 0x1db21b3c6db0df2 0xea611d88e308aa 0xa9c34d89971389)) (q (w 0x303636f84e6932f 0x28125a8cb510bb5 0x15ba5b8c9ff16e2 0xee41cd4c0f92b6) (w 0x17862d585e09823 0x8cc2c8866d0441 0x19b62ed85e30b56 0x304e07a81bb125d))))) (q (q (q (q (w 0x30562c288950781 0x19aa60bc3710781 0xa7c30085fd0476 0x30665df84208cd7) (w 0x220408f80f502c5 0x17ac4c04c1b9302 0x251c1d04c1d84f6 0x97c0774947941a)) (q (w 0x307e05182f308ca 0x3ba610c17901f5 0x30961738c238146 0x17da435c86b0741) (w 0xf844e94c278aa2 0x30ae0b5896e9853 0x2692616c115045d 0x11fc5064c2f9202))) (q (q (w 0x244778c1d003e 0x30bc06580c9018a 0x2832477c9a500ca 0x23bc18689f308f6) (w 0x30bc06480c50012 0x307c115447b934a 0xc0c2a38c1b06be 0xc2c022888091df)) (q (w 0x1d3a60dc3a1073e 0x11ee3a884af08f6 0x13cc27d81330235 0xfd61fa8422983b) (w 0x225c4f68375073d 0xea61d487b0983f 0x1082617c835101d 0x30c618689f307f2)))) (q (q (q (w 0xa02619c4d30a71 0x22844d2467b8cf6 0x30d618584fa9143 0x1c6a61bc30b1839) (w 0x2cec08e80f70262 0x30e660c84228e37 0x30ee3a888cd12a5 0x3fe08280ff12dd)) (q (w 0x254a61ec4d50b21 0xdb63a88c3b06da 0x62a4a9c7070b29 0x76410e4c3b8cbe) (w 0x27744358a56987f 0x195c0c5486b8616 0x31060e18b848caf 0x36a621c1030f89))) (q (q (w 0xcb4210436d86da 0xdb44d24c45866e 0x311e153878c86db 0x28ac10582e304e1) (w 0x744e84a2b8bbe 0x2cea4e8c423083e 0x642624c71b0036 0x10941e8467b8cf6)) (q (w 0x6c00e84fa87a3 0x31362d685cc9897 0x1d62450c8a106d9 0x196c36f84eb09aa) (w 0xdb402881471326 0x1d1c2f387550206 0x1d4c23d87430bde 0x22841f0842305ee))))))) (q (q (q (q (q (q (w 0x97c329465b8e8a 0x196c11780a308ca 0x108c20f84010606 0x269406c83e1176a) (w 0x107a329c8a106da 0x100420f465b88ca 0x2ec24c9c3d91143 0x26825d8c2ef0a16)) (q (w 0x17ac4d046538ca6 0xf844d046538ca6 0x16c3298a570012 0x194e1b689a500c2) (w 0xb7c627c2a10e8d 0x18042fe88490d06 0xb0c17487491386 0x78c07a83030946))) (q (q (w 0x24ac09881211426 0x108c0978bb51326 0xf8452b811d0266 0x194c00489a10bde) (w 0x269406c806100b6 0x1d0a628c47b06da 0x270c6288c53831e 0x128c16182e90e92)) (q (w 0x4c4099812f1256 0xc0c50981e301ea 0x108c090811d1326 0xf842f78a57176a) (w 0x194c07e80091342 0x3644d2805b00c2 0x11ec300836d00a2 0xdb63a884b10e9a)))) (q (q (q (w 0x62c14080fd12f5 0x17da23dc65f0c5e 0x40c40544a392be 0x257e18389ae8ca7) (w 0xee455a832d0741 0x268628984f49327 0x262607a812f1311 0x201a4a1c0611285)) (q (w 0x24dc5c549a58b5a 0x19ae0ec866a935f 0xc5a5c5c37306bd 0x15342fb4c51865a) (w 0x315e195831698ab 0x10d41708843133d 0x316630085fd049a 0x15f262dc4d50b25))) (q (q (w 0xbf41c74c5d8a3a 0x31861d6874a98bf 0x1ea232ec65d0321 0x1f4a425c84b11fe) (w 0x194c3d848ff8d8e 0x318e16887448ca7 0x1d0a632c2ad0f0d 0x125c2614c6785a2)) (q (w 0x31ae07c815c98d3 0x12b2636c6070add 0x192a06ac4d101aa 0x31be15089b19362) (w 0x17fc2458a7f08e1 0x188c32a4a7f8c02 0x2294386414b8296 0x67c513819c8cab))))) (q (q (q (q (w 0x289e02c89a28e1b 0x17a40f84c719352 0x318c3a141f1852e 0x25ce4b985cc98c7) (w 0x128e2ff84a30b99 0x1d22639c1bb0e19 0x13fc2514c7581c6 0xa340ce44a38a9a)) (q (w 0x31e606180da98ef 0x31ee1e685ad15b1 0x6740d081511345 0x28c20f4c7d8376) (w 0x320642785ce98ff 0x320e00d80650239 0x1eea642c42d0fa1 0x4643cb88f7059e))) (q (q (w 0x23dc3dd4c87822a 0x212c3d48117059a 0x220c3dd484b990e 0x8c40f684de9107) (w 0x1ea43cb8a2709f6 0xc4a3cbc2cd059e 0x4c40ce4c87962e 0x10841f34c89826a)) (q (w 0x322e163874687cf 0x54c4c04c8d98ea 0x7a46464c8f8346 0x235646a838e9923) (w 0x1d0a648cc910461 0x325663a8c938596 0x1d4c3aa85ad0945 0x304c3ac875b0eae)))) (q (q (q (w 0xa5c14c82c50302 0x17a406d80dd0332 0x325408a8c8d0bda 0x38c1198c91044a) (w 0x36a162c26504ae 0x32541628c8d944e 0x32461648744858b 0xb161628c9798ea)) (q (w 0x326664b81130345 0x1d1a64dc0c70e8d 0x326c0048c9d8186 0x327e47b87c29937) (w 0x322a650c2c71939 0x31d464c8ca11572 0x32741624c8b858a 0x1640048c75058e))) (q (q (w 0xb1664a8c8b00be 0x1d0a645c25701f5 0x3ec1658c95829e 0x325c12b8261058a) (w 0x31d4163874718ea 0x284c5e18066858b 0x2403d82310332 0x1d0c16787469787)) (q (w 0x23bc1e289e698eb 0x97c073892f08ca 0x45418a81930262 0x23be0bc832b0462) (w 0x325e077844d04f1 0x3e4118813111de 0x133c1a689e691df 0x326620f80ef139e)))))) (q (q (q (q (q (w 0x326464ec25501f5 0x45418a88ef02c6 0xcac06280b718ea 0x2f0c03e8423083e) (w 0x2403d82310262 0x111460f48ef858a 0x1f245e1cc25139e 0x3ec12c87cd1802)) (q (w 0x17fc16387630f8a 0x4c407e80b7058a 0x45418a82f7084a 0x107c195807b0462) (w 0xc52600c07d0846 0x108c20f832b1786 0x2f0c5ff87da9787 0x1f5c07d82590fbe))) (q (q (w 0x2dc11985ff1802 0x107c212813101fa 0x45403e842305ee 0x2f0e173807b0462) (w 0xb9c5e180f9192d 0x4c405b82c5033e 0x1f420f807b0462 0x131a477c8ef0012)) (q (w 0x2f0e30085ff18c2 0x2ffe3cf82cf193d 0x19a477c8ef18e9 0x320a600c9d1022a) (w 0x307e0988c0114ae 0x1f403d823111de 0x212c50948ef8012 0x17fc5f9484b9112)))) (q (q (q (w 0xb1425d80ee97e7 0x309406a8c9e984b 0xc5417782f10652 0x212c08a80b90842) (w 0x3243a482c7044a 0xab43184c2591de 0x152c52a87c70686 0x133c26589f106fe)) (q (w 0x10941fc8bf3193e 0x1df43e087bd184a 0x274c1e38749058e 0x1c05386010bfe) (w 0x32401b80b90086 0x894425811511de 0x9e454188c8806f 0xeec20f81cf01f2))) (q (q (w 0x20bc38680ef099e 0x212c08a803714b6 0x10c0208007058a 0x4c4477803b0172) (w 0xc2c5094037844a 0xf1407d83c118e6 0xdfe020800705e6 0x1f043e6844117e5)) (q (w 0x1d0c16787630efa 0x18c607380a717fe 0x131427f83ad0fdd 0x22b437086c909d2) (w 0x18042ff846f0d82 0x1e44220875c9097 0x212e245884a94ab 0x2a0e40484410ed5))))) (q (q (q (q (w 0xb141e3819f0c61 0x97c06480b90082 0x23bc01d803705ce 0x4544f389d28c63) (w 0xcac232837f18ea 0x39c318841f0846 0x89401b825f04aa 0x23bc02182c50262)) (q (w 0xdfe1678742806f 0x222444146319936 0x29ec62285da9107 0xdc0d186309113) (w 0xde477803b0082 0x108418a8c4513fd 0x14a2318c279192e 0x285c2c248ef988a))) (q (q (w 0x1d5c056884a97ff 0x37c12f85850e82 0x1d243a8874f0ea6 0x65c18a8b29188a) (w 0xbdc11880fd022a 0x10841e383e100fe 0x1640048065083e 0x2fca425c2c701b6)) (q (w 0xf1c1f0874f015a 0x309624085f09653 0xbcc2008c6186ba 0x67423281ed02a6) (w 0x108c600832b0462 0xb9c3a080fb1652 0x37c12f825504b6 0x19416287490ea2)))) (q (q (q (w 0xb1c06d80590012 0xdc3a3884b084a 0xbcc1e08582806f 0x2ca607387489097) (w 0xde3a38037058e 0x31d264cc3970845 0x80c1184037806e 0xb1444182790226)) (q (w 0x328e02f81a09943 0x96c09a81311106 0xb3c6518742994b 0x3294650874705ce) (w 0x44c63a4ca1806e 0x3ea63ac0371942 0x44c02f8ca1991e 0x31d412f82591106))) (q (q (w 0xde01b8003194a 0x22143dd82cd0f51 0xb361668744910b 0x1df201bc0370e8e) (w 0xe2a63ac7c30916 0xf8c4e94ca38686 0x278c00f8c18994b 0x32466488748994f)) (q (w 0x32441738295033d 0x32a601b8a2701b6 0x44c118828f0345 0x31c6548cab8012) (w 0x32a601b8a2701b6 0x82c31882b701f5 0xa5c1ec83e305c6 0x4c408a81991802))))))))) (q (q (q (q (q (q (q (q (w 0x1c00281e90462 0x130c48583908c63 0xbdc21284910686 0x108c20f87550e9e) (w 0xa5c03f85ed0bde 0x107a600c6010bfe 0xbdc1c849cd939a 0x1b043a986ab09f6)) (q (w 0xf1c378846d09aa 0x137c2488343139a 0x17a4148874f0eb2 0x1d0416286010bde) (w 0x6640ac8755027a 0x39c3a087511802 0xb243a480df05c6 0x1943a586310e8a))) (q (q (w 0x32a406180db00a2 0x36a318c037058a 0x44c11846f180be 0x2f042ec8b8c9803) (w 0x32b61ec82f49953 0x18c4657cc930e91 0x32ce16587489963 0xf465ac01d0011)) (q (w 0x244f18230996f 0x32dc06d80c7051e 0x307c06d4cb78846 0x1400380c316ce) (w 0x9a407d4c1f996e 0x32c412f8c62996f 0x7406d4cb98c62 0xbcc1f5865a9977)))) (q (q (q (w 0x16b42644cbd85de 0x1d643ad84890ba2 0x109411985ff0e9e 0x1a941c844c9883e) (w 0x1ffc40983430ba2 0x13f4264880d0fca 0x274421282f709ea 0x18042ff841f0846)) (q (w 0x132626f80510466 0xd0c352c6f70721 0x20343f287ff127e 0x180435246f78c02) (w 0x32fe1a187548d4b 0x1d3c244874b0d4a 0xfe421082f70dee 0x157c26483c707d6))) (q (q (w 0x8942f68183197a 0x17bc028803500b6 0x55406d85e9052e 0xb1413b8009018e) (w 0xb9c06f8cb9006e 0x132665880e705c6 0x1bde3ce82d10f5d 0x318a64ec25b1939)) (q (w 0x32c42648c9d0c62 0x1e7c16887b08993 0xf645d884649983 0x284c4e685ef1782) (w 0x318c06181e90bda 0x1c06180db00ce 0x18c401b82c50992 0x32c407380df1972))))) (q (q (q (q (w 0x122424b87848993 0x330e2d687ec939b 0x1d62662c5ad103d 0x17fc6404cc78b5a) (w 0x331c41f8c818c02 0x273416282330eb6 0x32c406f85e90bde 0xda664c0371972)) (q (w 0x1c242ca4ccb8bde 0x8c423781d10d7e 0x108465d801f014e 0x18041e383eb07f2) (w 0x152c4b04ccd800a 0x307c21281830b9e 0x24fc0268ccd083e 0x16b46658cbd0ffe))) (q (q (w 0x9542f480fb1022 0x33244098cc104b6 0xdc16282330bfe 0xb9c06f8cb90c62) (w 0xc65880e705c6 0x30e201bc4c9000a 0x4d44b244c98bd2 0x1ad635a8bcc92c3)) (q (w 0x297a60fc4d50f65 0xa540d14c39829e 0x1ebc16487d29963 0x32f616487489973) (w 0x330617782f10959 0x68249fc9cd127d 0x13d2664cc4b022e 0x332e2f685e909be)))) (q (q (q (w 0x6fc666c1bb01f5 0x15242f284dc999f 0x177c19b8a9899a3 0x2a642f14cd38bba) (w 0x334c2df840305e2 0x7f41b4888e99ab 0x17d42b7816d0252 0x5b630385710bee)) (q (w 0x8a21b4c2f30781 0xeb4262488f8326 0x68401e816299af 0x4d409880f51912) (w 0x336627f85709913 0x336e1788a170a29 0x134266ec5130afd 0xd0c2384cdf942e))) (q (q (w 0x1084002831499c3 0x15345794ce387d6 0xdb45ba4af38c0e 0xcdc2954b758976) (w 0x14d2672c5d90272 0x146c27a4ce7828e 0xafc07c82c099d3 0xb0612f8b84857f)) (q (w 0x29e418b83731565 0x182430587d499d7 0x1354430860299db 0x1e7e49e879e90c3) (w 0x24f63e684350ec5 0x33be3dc84350ec1 0x24ba678c01f0841 0x97c2f14cf38302)))))) (q (q (q (q (q (w 0x10b421a876c99eb 0x1ddc217881299ef 0x11043b44cf999ee 0x1fc0f94cfb8fe6) (w 0x67a2cfc2090b3e 0x33f619985270af6 0xf0a67fc2c70e91 0x29144ff43c385e2)) (q (w 0x37c0664a4596a2 0x340603e870d0082 0x340e67c8cfb0ff9 0x1ec1158d0584be) (w 0x67c20f8041019a 0x109406f80e701b2 0x2ab46814d019a02 0x8ac20f807b1262))) (q (q (w 0x1d6a498c42501ce 0x8ac2cf8441155a 0x1cfc07389310ea2 0x9ec2128d0105ce) (w 0x1f82498ccff059a 0x8a2680c767085e 0x97c3fe4d078412 0x24089822f0c62)) (q (w 0x110421780c50192 0x97c67c87689a13 0x24089822f0c62 0x1fca685c0c50192) (w 0x8bc318825f19f2 0x342c68488cd0226 0x33fc166893101ce 0x1c1638285f69263)))) (q (q (q (w 0xd4624f83510901 0x33542df851d1095 0x139a425caad19ea 0x10bc3b84ad795ae) (w 0x18c46824cf9901a 0x8ac02c8b888c63 0x2e2606d86f1083e 0x3ec2ce81811095)) (q (w 0x42c08a820905d2 0x8bc1158065032e 0x340c425caad01b6 0x39c49886311712) (w 0x18c621282cd19fe 0x672498ca3f0b05 0x42c07d4a3f807a 0x34161d284d09713))) (q (q (w 0x18c616786310e85 0x1f42684c0e31105 0x178c3ef842d08a6 0x941778339065e) (w 0x1094117810b0226 0x177c64287de865f 0x22c1ff8409083e 0x109406e832f014a)) (q (w 0xb1444287d50456 0xb1c13d8d0901c6 0x22e31880e50c62 0x682197c05d1835) (w 0x100c4d74453947e 0x18c62f189490bba 0x26be09b81330341 0xe8251fc8f701b5))))) (q (q (q (q (w 0x264a60dcc5119fa 0xd7c417499385de 0x147c4a44c8585de 0x81e02c82069a13) (w 0xbd2525c2fd1495 0xbcc23045bd8b7a 0x34362038b689a17 0x2d7267bccf719f5)) (q (w 0x181c4ed4b5d8c16 0xee61dc8c5c93b7 0x271233fc6050cfd 0x12d45e649c58c0e) (w 0x1b5e25b86d6979b 0x260a591c4b71645 0xb1c5f749838c0a 0xea616983a897df))) (q (q (w 0x2cf262ec61319ad 0x184c57a4b3d800a 0x1cee25b873a95eb 0xcba4c3c2c7130d) (w 0x181c4cb432f8006 0x335e07a8d08932f 0x28c2431c60d10c5 0xbbc5514a318c0a)) (q (w 0x22ae30288aa9547 0x2afa4abc60b12ad 0x12dc4864abf8c0e 0x5be257816e921b) (w 0x2faa453c60f114d 0xb2c4bc4beb8c16 0x33ee1638b2092f3 0x325a637c2c718dd)))) (q (q (q (w 0xb2c5634c978146 0x1cae302872a958f 0x11ea564c6111591 0x1844528447b859e) (w 0x1ae045806a94a3 0x1b42175c4af05d5 0x12d45e746d18c26 0x275622889d4979f)) (q (w 0x3172264c5ef0991 0x18345804c5d8966 0x261e30589869603 0x2cda4dac4b71369) (w 0x185c0b74b378c12 0x2abe25c8aae82df 0x33ea684c065128d 0x182c6374cfb8c16))) (q (q (w 0x2b1e30a8ac698df 0x1aa60dc9ab1835 0xa7c398406b815a 0x77401886669a1f) (w 0x11b4036809103f6 0x2f342cb859108de 0x77630084d5079a 0x11e6021847906bd)) (q (w 0x255a333c1131675 0x16b44394d11855a 0xf345f94873979e 0x344e02880da97e7) (w 0x18d260ac1c11829 0x13542734d1582e6 0x2b2e0018aca9a2f 0x300a68cc27705d1))))))) (q (q (q (q (q (q (w 0x198268dc01f09de 0xa9c330c6010bfe 0x347e04587411a3b 0x114690c17902c5) (w 0x1944f3819f0a86 0x348e02080da8a87 0xba4692c2050455 0x5e407d8d2784aa)) (q (w 0x34a6166819f135e 0xe0c39386db09d1 0x45455d85fb1016 0x6743ff893f01fa) (w 0x18042ff8bfb0bd6 0x152c3c382a7059a 0xe942c284fd0b06 0x1fcc01b8acc8707))) (q (q (w 0x13a426a82fd1022 0xf1c2404d2b89ce 0x9fc19e85971a5b 0x204426a85350a66) (w 0x17ec241893f0bce 0x1b74376870711ba 0x3f408a880b1a56 0x1e1c15382cd0bfe)) (q (w 0x9fc690819c84ff 0x1640048383101a 0x1f9469480d900be 0x152c1bf85431a3e) (w 0x37c2c2858309fa 0x9fe1d2827b01ce 0x34821c1c08b1a39 0xba236ec19d08a6)))) (q (q (q (w 0x9fc67f4d1d84aa 0x347e17e84e884ff 0x42c571cae301f5 0x2dec694ca2f045e) (w 0x160c2ad85850a3e 0x45468f87d696f7 0x78c36d823101fa 0x174457187d10e2a)) (q (w 0x34a411980370272 0x161427e808b0bfe 0x1f7c2c185430f9e 0xb3413d888316f6) (w 0x15042bf4543858e 0x54c10180fb0272 0x220c0ce822f0462 0x2bea571c2cd04f6))) (q (q (w 0x96427480fb09fa 0x21cc35b87df0dc2 0x22c30085ff0822 0x4543eb810b01fa) (w 0x8cc13d8883059a 0x1ade16380370fa2 0x1941d18547033d 0x1adc17b82fd0f9e)) (q (w 0x179449287d30fba 0x1f5c01b87d10bd6 0x9ec44182cd022a 0xdc41ad46b7858e) (w 0x17ac0cf8cd100ca 0x28bc07d855b02a6 0x2b8c08a810b0d6e 0xb34003827b1106))))) (q (q (q (q (w 0xbf446a435b8a86 0x1f3c35686d68a87 0x31442738d090dc6 0x1f5c20687d909fa) (w 0x1426a857f0fa6 0x68407e87d9000e 0x1f406d46b78fae 0x9e42bf85d50b52)) (q (w 0x1b5e56681ed058a 0x1adc439c8cd01b5 0x3e40bc86d70fba 0x454085816309b6) (w 0x9fc16381a1033e 0x1c002827b1106 0x15fa35bc35b059a 0x139407e84fd0dba))) (q (q (w 0xd6c3ec84d509d6 0x1441c786a90dbe 0x1943e782fd04fe 0xb1c13d88830d6e) (w 0x12fc3ea46d78c02 0x1f4c2dc85d517fe 0x322410785e704f2 0x2b340f685a9058a)) (q (w 0x10441e386d70fba 0x1aa448488d10d92 0x1f5c26d82fd071e 0xb3404586010bfe) (w 0x1f3c028835b04fe 0x9ec44186b700ca 0x137c58b44bf858e 0x1e5c118831303da)))) (q (q (q (w 0x1adc03284bf022a 0x9ec44182c7081a 0xd6e1ad82cd000a 0x45406d806513a5) (w 0x8ac117807f00f6 0x141ad87d1006e 0x9ec44182cd058e 0x44c691800886b7)) (q (w 0x289c166819f0342 0xd6e13d888306b6 0x5e44d48b33125d 0x68408a8933033e) (w 0x175651780fa897f 0x12fc4998009193a 0xb340d0811306b6 0x12fe06d819f0082))) (q (q (w 0x1ade3c18b370fe5 0x8ac004807f13a5 0x12fc1bf46d7806e 0x7cc002811c897f) (w 0x23561028797845e 0x2b8e1ad8d270599 0xf0436b8d0b1095 0x97c07180e701b2)) (q (w 0x15fc58181150a52 0x24c40bb8181033a 0x16402f8065059a 0xd6c57180fb097e) (w 0x54c2d184de9097 0x454118819d09f6 0x24c65818c130626 0x1e0257dc5291829)))))) (q (q (q (q (q (w 0x10441c1878905fa 0x17fc26386c90d62 0x202a1c1c08b0c02 0xf1c1c188c70a86) (w 0xbc4004808d0102 0x1b7408a822515f6 0x24c42a5855b0d6e 0x37c06c803704be)) (q (w 0x212c17480e301ce 0x9ec3008ae301f6 0x9fc166808b059e 0x17c032835b00a2) (w 0x8ba13fc4bf00b2 0x12fe12d83838216 0xdfc1ad82cd04fe 0xd6e18a842084ff))) (q (q (w 0x150e30085ff1621 0x37c3a18c710585 0x9ec1098749159e 0x1ade16682c7059e) (w 0x334a425c8dd1389 0x24c611788c7822a 0x1adc67f825f0e86 0x1ade166827f059e)) (q (w 0xb3435b8b3319fd 0x2b3e0f682308d6f 0x3424571cc85062d 0x2c460cf874295f7) (w 0x231c08a821319a9 0x97c599837f045e 0xb3413f86b719fe 0x44c483870c8d6f)))) (q (q (q (w 0xdc115822f00f6 0x244e3008912920f 0x14aa59bc54509bd 0x268a295c4f5162e) (w 0x32740a984df03da 0x8bc118825b0a56 0xb3467f86b704fe 0x268e0d08453033a)) (q (w 0x22c0738bc30ea1 0x174438f88a519fe 0x8cc04585ff09fe 0x1d5c35b875b0ea6) (w 0x6844d1827f00ca 0x1d5a38fc2cd045e 0x17fc52549a384fe 0x217e2ff885e9497))) (q (q (w 0x33fc58bc0e70ea1 0x314245874e96f7 0x1b8c45289010986 0xbdc02284e90012) (w 0x19438b89e7033e 0x1d6c3a5874109fe 0x17fc5bd8753075a 0x3f435b808b0c02)) (q (w 0xb3438f81150226 0x1d5c1d28cff01be 0x151c642427f84fe 0x241c30d80c5062e) (w 0x67c691800901b6 0x1c7c089811500ca 0x151c6844bc3859a 0x241c062861b1786))))) (q (q (q (q (w 0x67c691800901b6 0x1c7c08a811300ca 0x1c36b4bc3859a 0x10441e48698982b) (w 0x1ae41938811001a 0xd9c04d8acd0d5a 0x13a448982330dc6 0x1f943f982fd10be)) (q (w 0x204c41a880b0eda 0xb3404586010bfe 0x249c3a9400d80d2 0x17fc26386c90db6) (w 0xbf43a543c98c02 0x1d6c04583c90ea6 0x2f0c0898c15001a 0x33fc07380e31346))) (q (q (w 0x1c7c07e82cd022a 0x30543a6827f0d6e 0xb3438f81150226 0xfbc475400d9786) (w 0x186419384110b96 0x24404d86b90e2a 0x1b8c36d8367011e 0x9c493891310be)) (q (w 0x1db43f2800905fa 0x18042ff88351016 0xbec0948be68137 0x214c2ba856f0ba2) (w 0x1d4c2ff84ff124e 0x1b3436d893b1082 0x26c26386c90d9e 0x3f404586010bfe)))) (q (q (q (w 0x39c00689a304fe 0x45467f80e30d6e 0xb3438f81131786 0x36a04dc6b70eb6) (w 0x1d3402c82cd120e 0x44c00680090136 0x290a006c2cd0e3e 0x1d0a04dc2f105e6)) (q (w 0x143a006c2cf001a 0x1844af427f961a 0x8bc0898008859f 0x2b42458b7c85f7) (w 0x37c1aa87410e9e 0x18042ff85d505f6 0x6f40dc82cd0116 0xcf41bf800d0e96))) (q (q (w 0x33fc3a589e705ce 0xe941bf800d075a 0x84c2ee432796f6 0x1774104822a86cf) (w 0xfbe5fe86fa8793 0x104640c84ff104d 0x143e1bf88e70019 0x22c2ff83ef0ae9)) (q (w 0xfbe193800d034a 0x13ea35bc113044d 0x28b43a446fb990e 0xdfc00682cd058e) (w 0xbec58e8900858f 0x1ffc5e687f28e3f 0x2c4c463485f9022 0x6f4117822b0eb6)))))))) (q (q (q (q (q (q (q (w 0xb341638cff0372 0xb1e2b3837f001a 0x204441a85ad07dd 0x17c2163c2c70b86) (w 0x15cc2a583ef99a2 0xb1c26386cf1276 0x79406d80c90086 0x30b4117822b0326)) (q (w 0x9ec30085ff04aa 0x340d282cd0116 0xdfc02c80e7064e 0xdfc0de81b901f6) (w 0x28bc17d408b801a 0xb34045850f04aa 0xd0c239408b86fe 0x22e0458cfe858f))) (q (q (w 0x1fea166c5a90eb1 0x15ec4f343278b5a 0x14e2287c4f50df6 0xdc11548c78686) (w 0x33fc0e08756920f 0x36045837f001a 0x1742045c289044d 0xff420f4289909e)) (q (w 0x213e0a9819c86ff 0x1d1a223c4471559 0x70c1604913801a 0x257e0e289ac8583) (w 0x268e22084971901 0x153426a8ad70bed 0x1340c149ad8bfe 0x6e45c2404d8abe)))) (q (q (q (w 0x28b61fe85be8abf 0x2022521c5ad1045 0x15c256bc7910922 0x135427f859312b6) (w 0x33bc3d6495b8bfe 0x2dee2038b709627 0x2df629383331739 0xe825cec4ff0b99)) (q (w 0x2a6c2ef4bc3803e 0xad40f082969537 0x2fe05f8296856b 0x43c5f3cb770455) (w 0x30565cb869897fb 0x2cc24b9c5ff12e5 0x17fc5314b318c4e 0xcac4f24a638c02))) (q (q (w 0x8ba4f2c41f0846 0xcc42f14c718036 0x30415a4c858666 0xad608880fa8183) (w 0x26b62d684ff1359 0x2de61158b79045d 0x321e30287290cfd 0x227e261889f0cfd)) (q (w 0x147c64ecbe319e9 0x6f60de8c0499df 0x178a56dc85515b5 0x30162ee8be197c2) (w 0x6f228dc26d0a36 0x9b42ee4cff82b2 0x2604022850e9a17 0x1bec03289150342))))) (q (q (q (q (w 0x143e26f8b3d022a 0x32da382c7050b25 0xe4265bc5dd1a16 0x1d4a685c87d0d5a) (w 0x2ce2693c7450206 0x51c3aa4d298a26 0x34be26a88009a57 0x34c63f283430ffd)) (q (w 0x1302699c0650781 0x24c2178bcd11b6 0x34d6307885c8983 0x192a61fc00d187d) (w 0x40c40d4c3b9876 0x181c3014d378f72 0xac6154d39801a 0x29b2615c18f0316))) (q (q (w 0x100c2e04a6d801a 0x34f60d782de9a77 0x2d0269fc1d70445 0xd0c40a4b418b56) (w 0x35061c7838d05fa 0x350e4e088290fb5 0x221c3da81031029 0x1a5c3ec4d45831e)) (q (w 0x185430888249a8f 0x352e11e8ac49a93 0xbea135c26b04dd 0x27da137c207126a) (w 0x2f4c23849f781f2 0x3536249869497a7 0x2c9a55bc2a9156d 0x2e5c3884b27875e)))) (q (q (q (w 0x125424986988e23 0x80438885b69a9f 0x1c4655b85f68b6f 0x3532530c43d14c1) (w 0x45c5494d4d892a 0x9fe096827e9527 0x62c0c6800f0211 0x41e0098106801f)) (q (w 0x42627a89af0a55 0x8de11f82370c4d 0xf4a019c0330ca1 0x193c007465180e6) (w 0x269c29a400f8c42 0x354602e819e935f 0x1bea32ac6550b25 0x44c0d04d539896))) (q (q (w 0x28ca6abc0631aab 0x353c42a8727164a 0x260c16e8a610c4e 0x215434188550d92) (w 0x35665b38008964b 0x17726adc35314e9 0x11742ef4d5d8a26 0x33a60868ce888bb)) (q (w 0x25222abc6450aad 0x192a322ccdd02f2 0x22442734bd797ae 0x358605380da9abf) (w 0x14c62fd853108e1 0x3ca551c3b31545 0x9a42ef4d639a9a 0x6944514d658b76)))))) (q (q (q (q (q (w 0x81410189049acf 0xce419a85849ad3 0xce600d8c02866b 0x2fa26b5c00d10a9) (w 0x193c3104d6d8916 0x2cb62d58b2c8c9f 0x22425ffc51d17fd 0x12242fc4d6f8a9e)) (q (w 0x340a389b09ae3 0x35ce0d2818e9363 0x134209fc13f0315 0xeec2c24d75884a) (w 0x35e66a68bf09aef 0x35ee07d81f50e1d 0x160c2c2855d1691 0x35f60a382809693))) (q (q (w 0x1c3c07881fb0dea 0x17ec2fc836b07e6 0x1a14190867911ba 0x228c0b78b750d06) (w 0x12241508617001a 0xa0403881f681e3 0x67a038c00d050a 0x82466a41f78dfe)) (q (w 0x13542cb46f599a6 0x1c3e2298bf68dff 0x2a2a5fbc4831465 0xcf41ce4a8b8272) (w 0x299437685389aff 0x168c1184d8189aa 0x36160d78cfa9b07 0x15fa544c1751511)))) (q (q (q (w 0x16b43c746318c62 0x36261e6897c9b0f 0x1d3a6c5c4891011 0x21844104d8d8d8e) (w 0x6843a14d8f85fa 0x364e244874e9b23 0x18d26cac19d0e85 0x35a6cbc42b084e)) (q (w 0xab43c040398072 0x6040bd8cdc9b33 0x367615687409b37 0x1d6a6cfc0630345) (w 0x368e2618da1885a 0x368c6d2c4970e81 0x1d2c1d687569b4f 0x23c647887429b53))) (q (q (w 0x1cfa6d5c607101d 0x36be3a28dad8476 0x1d826d8c48915b5 0x1d9204ec985013a) (w 0x1d6a4e4c9851392 0x24c39f4db38ba2 0x36de217873e9b6b 0x1cc26dcc9150e85)) (q (w 0x21bc2ba4dbb835e 0x234e08188d290df 0x21826dec23d0eb5 0x18b26dfc10305fa) (w 0x122c3a04dc19b52 0x1d3c42d8da39b46 0x1d6c11e874490b7 0x206a6e2c2dd1b87))))) (q (q (q (q (w 0x1e826c7c8271b1e 0x1e743cc87a31646 0xeb42558c5c8f33 0x1e76156878c8957) (w 0x1862591c24b156d 0xe14238846d00e6 0x130a039c05500a6 0x2b43c043859b26)) (q (w 0x4441174dc78fc6 0x372e119822e9b93 0x37360c782e101fa 0x2b9a6e7c5130bc5) (w 0x2b9e2fa85f906d6 0x374616e88790f39 0x177a6e9c15501f5 0x14742f145bd8b7a))) (q (q (w 0x4cc1174dd585ea 0x263e4c788209baf 0x8aa5c8c3631721 0x376e12b8dd983ca) (w 0x377630881af1a95 0x29b26ddc6151b75 0x18743194ddf83b2 0x187c31c80b28c3b)) (q (w 0x187e1a1878a8167 0xbf427546338f02 0x1fa42a687ea8c73 0x1eac11e87ee9bc3) (w 0x37960a388c69bc7 0x26f26f3c6171a1d 0x6044a449bd874a 0x12244014de98afe)))) (q (q (q (w 0x2bc05886229bd7 0x37b6245877e8c47 0x1fba6f7c1810afd 0x40c68b4d8f9b1e) (w 0x76e0ed89709be3 0x205440e8b9d1041 0x1f245ce87cc92e3 0x51c4104b9d8f8a)) (q (w 0x34ac3a34df38f9a 0x1e4460488089beb 0x1d026fbc7cd1042 0x51c40e4df994ce) (w 0x51c33d4dfb8f92 0x37f626a8ce68cf7 0x130a6ffc4410f99 0x288c1414e01908a))) (q (q (w 0x24fc5194a238f7e 0x37fc3b14e038976 0x381624b87909bff 0x1e32703c4970f01) (w 0x12247004e09892e 0x24fc6818a329c17 0x383e217876e9c1b 0x3202583cb070455)) (q (w 0x17e2708c75b198e 0x1d62709c7fd064e 0x100c20f4e158bd2 0x108c00f89d28807) (w 0xeb442e4e17845e 0x386e6c98e009c33 0x13ca70ec5a50455 0x108a2e9c41d0ba6))))))) (q (q (q (q (q (q (w 0x17741178e1f89de 0x387670e822b0b3a 0x37be0e18def05d1 0xbd421084ef1129) (w 0x1bce37981c308ca 0x129a710cbc50841 0x12c06b4e2386f2 0x2ec42d088688097)) (q (w 0x2ec62f28a570616 0x1202712c2b91a39 0xf2464e4e27867a 0x51c61d4e2984be) (w 0x2e32715c7bf0fee 0x241aa88b90af6 0x31243264e2d8232 0x6947158e2d023a))) (q (q (w 0x61410281e31a3a 0x3182715c4df01fa 0x1202630c4df186a 0x16142f883938726) (w 0x70c63089d311de 0x119420082f301f6 0x1fc211841f0656 0x8c4002800700f6)) (q (w 0x28c44114c619676 0x38861858e209c5b 0x2cec6248bc30e35 0x2cec00f871a9787) (w 0x16b42fb4e2f928a 0x1d1c2a68dfc9c63 0x37f63aa87570eb2 0x2f9e12f82c117cd)))) (q (q (q (w 0x20926b9cd7305d1 0xcdc5ac4e2d9c5a 0x78464e852705e2 0x214a5acc25f0456) (w 0x1d6c3a98757198e 0x38d642a87151c67 0x33ba71bc25b1b91 0x2572677c25b01ee)) (q (w 0xcac232495d90aa 0x2572195c41f0846 0x111c1f5446589fe 0x1f02223c07f0b3e) (w 0x97c70e4c7598ea 0x38e628b89489c3b 0x2aca71dc0f5038a 0xc2c45c858306ea))) (q (q (w 0x33be6778be69c7b 0x1d543a381d11361 0x39062898e289c7f 0x107a67ac51319e9) (w 0x1d32721c22b0b4a 0x84c5994e45885a 0x33541174e4797ca 0x392e00f811c9c93)) (q (w 0x21543648da70e99 0xbb42aa86d09c9b 0x16d412886750c8e 0x1c54429895d0b66) (w 0x215437c84ff164e 0xbb627f886e84a3 0x316a2aac7970455 0x191e411881d1486))))) (q (q (q (q (w 0x315233ac54d1989 0x206440a87978b5a 0x10945fb486f902e 0x31562a6873497ef) (w 0x4de088813709e9 0x33162e18e451c69 0x38745c085b908c1 0x33d62f28cf51aba)) (q (w 0x387a706c4bb1c19 0x8ac1178def0b4a 0x37c7064e1d960e 0x179471d8e1d0bce) (w 0x33d648984bb19ea 0x70c59982991c7d 0x179411581e501f6 0x31c406680da8387))) (q (q (w 0xf7c08e8e1d8006 0x39345668e17045e 0x14a46f78b069c7f 0x6140e18e3f1766) (w 0x262a0e1ccf501be 0x244c0e1498b81ea 0x37c11581e51316 0x1d1c39287408387)) (q (w 0x380436a862f0e9e 0x8ac0e884bb127e 0x39042f58b0781be 0x1ba45854cf58386) (w 0xabc2fa86270aae 0x2374420824f048e 0x1b2c36689a30a86 0x1f346ff8a630b5a)))) (q (q (q (w 0x343b1877d0f96 0x37c49f8e4119ea 0x159c25d852d0bd6 0xe7a157c1c309c2) (w 0x37c7264b0b918a 0x35ca67ac1c31c82 0x7cc6b9c65f040a 0x19c70080070daa)) (q (w 0x7ca71fc051030a 0x38dc52b8e2b07c2 0x35cc3254e2b881a 0x38ac033800703e6) (w 0x3f446680db00a2 0x61467a822b045e 0x70c15785f1167a 0x28bc70e42af9226))) (q (q (w 0x26341178555023a 0x70c0c285eb01be 0x244c6fc4cf5855e 0x15541048aad084a) (w 0x61406f822b131a 0x387624b8a549ae7 0x21543648df91c02 0x16b432a8a629c57)) (q (w 0x1f2c3e684d5092e 0x1d8c3e387c50efa 0x7446b98e2b001a 0x33d40e180df0456) (w 0x276c62341c3855e 0x1d5a157c14708f6 0x6941748299138a 0x1d1c6d48da5055e)))))) (q (q (q (q (q (w 0x1b2c49d88dd0eaa 0x36a426386d50d9e 0x1dcc21787f8855f 0x19564e2880488f7) (w 0x18bc3a08c09054e 0x1b2c46e87550e8e 0x12ec49f83850daa 0x33d667c87f6988f)) (q (w 0x10942ef859d0455 0x70c2f285e7188e 0x2ec47064c4781be 0x390c6814bb18bce) (w 0x311c5d882af084a 0x37c2f281c30976 0x10bc3df4bb19226 0x244c7154c478ec6))) (q (q (w 0x10942ce85de99f3 0x2b6a157c22b055e 0x12f625e8741054e 0x2b6e3ae842f0f05) (w 0x16ac25e862d092e 0x37e42128c470bbe 0x27cc4c4811c897b 0x12f41178cd30b3e)) (q (w 0x8ac0f281c3055e 0x17945d8818501be 0x35b44588724855f 0x107c1e383df1506) (w 0x1d1c6fc842514aa 0x8ac0e882af1c9a 0x387a157c91301be 0x8ac1178e29088e)))) (q (q (q (w 0x288c217876a888f 0x18bc11581d10e4a 0x311c15385f90e5e 0x10942ef85ab15b6) (w 0x24fc15784471c06 0x17ac58380df0976 0x2f9410282e8888f 0x38d225ece490456)) (q (w 0x61422384bd108a 0x1772223c2af0386 0x1d32422cc9d1c8e 0x174c458c73f085e) (w 0x8bc2df84ef07fa 0x37e421285df1c8e 0x111c26f8185108a 0xabc0e180df1226))) (q (q (w 0x17c471f88728ba7 0x8bc21080fd0616 0x295468184970456 0x2cf42e98df9084a) (w 0x37c48984470976 0x269c6fe45d3855e 0x12f471a8603106e 0xabc48984470ba6)) (q (w 0x70e25d81850386 0x24157c119045d 0x12f62d68862888f 0x21aa0e1c0e30385) (w 0x97c67c45d380b6 0x70e0e1825d01be 0x217438a89bd1c09 0x268a439c8551466))))) (q (q (q (q (w 0x1f2c3e6877d0b5a 0x19a4c4c00d0ec6 0x279452b8481007e 0x3ea4d1c2f307aa) (w 0x233406d89a30de6 0x2cf42f584df18c2 0x268e6208b788de7 0x374c03349bd8386)) (q (w 0x326c11280db052e 0x36ca511c27b0df6 0xa5c0bc857f09fa 0x36a52ac1e90186) (w 0x240638b0780b6 0x36a511c4df1446 0x46462582310526 0x2ec452a8a229763))) (q (q (w 0x95417182e701f6 0x1b3442089bd0466 0x38c6778d030986 0x17a42f684df1c6e) (w 0x70c2f7893f030a 0x38aa4dec0df0976 0x26f44d18a23806e 0x17a40718cef01be)) (q (w 0xdcc23c49bd8386 0x29560c28d4288f3 0xa12141c00d0505 0x341404285801a) (w 0x1c9600687248503 0x317a443c00d110d 0x12dc6514c5f8972 0x334e2578d6c9947)))) (q (q (q (w 0x146a1e4c2590791 0x185443c451b81ee 0x2c9e3038b2690f3 0x3362259c4b314c1) (w 0x345ba4a618c1a 0x33661058d2496eb 0x2f4a04dc3f90135 0xbc45ff4bd3801a)) (q (w 0x234e16888d297ff 0xa1a67cc2d11bb9 0x183c4284287801a 0x350e0068d4490a3) (w 0x130225ac4b51a81 0xb246a544c18962 0x35163048db09a83 0x1ad25ebc00d17ad))) (q (q (w 0x12e46df46b5895e 0x327612f8c9c9a97 0x326a570c00d15c1 0x346874c9b801a) (w 0x342e25b8d0a9a1f 0x1ca258c4b11b4d 0x340ee4073896e 0x21e6165887883bb)) (q (w 0x35c2259c60f0965 0x12dc6704d6d8c12 0x35c60068d7c99c3 0x12aa198c33116c1) (w 0x18446a044ab8c26 0x29ce3038a728c23 0x352a257c4af1a89 0xbc41b44b6185a2)))))))))) (q (q (q (q (q (q (w 0x31c40e2811c86d3 0xa4c14580db05d2 0x38426a0c22f0456 0x350411984bb1a06) (w 0x340c2f7893f1466 0x70c2f48cef137a 0x38c06f81850976 0x35145118d409a8b)) (q (w 0x33bc4de80df01c6 0x26f60c281c30bd2 0x191e4128647102d 0x130c36688411c65) (w 0xf343ac4a239a06 0x12ec49f8a2299df 0x21146eb8b589447 0x17a407180df1446))) (q (q (w 0x70c2f78185137a 0xac415a822e9447 0xe3c6f042b58566 0x15cc27e84f305ee) (w 0x36a43ab8b598aea 0x36c0288d45918a 0x4dc2958119126a 0x24ec15a82e9034a)) (q (w 0x130c36486cf1212 0x17a426f80e31a06 0x37c2f7893f0bda 0x15343aa41378976) (w 0x24ec6a242b58ae2 0x130c36486cf1212 0xf145594d4580a2 0x12ac2df8d0105e6)))) (q (q (q (w 0x3514212847b155a 0x7a42778b85034a 0x8bc5d88b7903c2 0x211427e80db0456) (w 0x17b426f80e3026e 0x24fc0c289bd0bd2 0x12ec06f81c30bde 0xa4c11541379446)) (q (w 0x214209bc1c3026e 0x2c043aa43c5998e 0x280a255c7590eb6 0x1dcc41287f91486) (w 0x1b3446e88410956 0x17bc49f83850d96 0x8cc12f8d030bda 0x37c07185e9026e))) (q (q (w 0x4de4de81c30976 0xe3c08e8b590fd5 0xba417b81a5025e 0x242449d828b0992) (w 0x14426f86c90d9e 0x31c4004805b1b52 0x36c117822b03d2 0xe142f78e1a870b)) (q (w 0x329c51f438581c6 0xe12255c0d90196 0x8ac0f484ab0bda 0x13bc2644385845e) (w 0x7a41c2884519aa 0xe16115822f03c2 0xe1401b825f1c55 0x70c0c280df01c6))))) (q (q (q (q (w 0x306209bc137137a 0x4da1c2caff003a 0x77209bc1c30bd2 0x1b2435888ad0e66) (w 0x1d8c3e08c7514c6 0x1efc3e287cb0f9a 0x12ec681800d0f8e 0x77607e82268387)) (q (w 0x375a0bac17502c1 0x1e2a366c8ef04b6 0x15344064845815a 0x1ffc6988aae937b) (w 0x1c1c56e4a238fca 0x4dc58b4a638d7a 0x2b7617e87bc955b 0x1ffa5acc4831a09))) (q (q (w 0x24f43df4b8595c2 0x2ec60068ac0927b 0x1df260cc93b14c1 0x2fa2653c7c10922) (w 0x2b5c3e683cd1762 0x321a56bc7911012 0x2ec64098811127e 0x105c5e682fd1001)) (q (w 0x34162a68a6099ab 0x351640689b10f85 0x51c142889303bd 0x265a0efc54d1362) (w 0x10d43b84893815a 0x2b44004d4b8fee 0xe0c3a14d738f12 0x1c126bec25b155a)))) (q (q (q (w 0x153426a80fd12f6 0x214a382c9ad0b5a 0x36a423ca61108e 0x64c0ca8227051e) (w 0x26b60898a3e92f7 0x25ec49a8a270346 0x70c3e1497b85ce 0x854006897b0387)) (q (w 0x340c71a80e301be 0x2dcc14b497b81c6 0x67c02c80d900be 0x340e14da7829e) (w 0x347407d8da71c6a 0x1d0c6be821512f6 0x38c68180df155a 0x15342d688468387))) (q (q (w 0x25ee2f78746908f 0x1be46824d1d801a 0x2154407880d1016 0x70c4bd800d198a) (w 0x25ee3ad82e9034a 0x38d2682cda701f5 0x25ec12e8d031a3a 0x45429541c38386)) (q (w 0x35f426f81c312f7 0x202a0e1caad0e86 0x369e408880f097a 0x36c66818913198a) (w 0x36ce3df842d0f85 0x1ffc3e18c7b0f0d 0x31ee66287f31022 0x17ac4898db101d2)))))) (q (q (w 0x20426d8c5ed0eb6 0x36c40e14dbf9462 0x6741738c2c9b63 0x45429585458a8a) (w 0x2ab43a181c31b62 0x433241c39afa 0x257451884108003 0x1fd421a876e8ccb)) (q (w 0x1f1421a88469b63 0x1d8c3df87cb0f92 0xa9c43748478f8e 0x70e07381c29ba7) (w 0x1df4216854d0cc1 0x1f1c3df87c90f86 0xdd7801a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,516155),(7,50180425800181033961131493015947657256),(25,22669499174299319677575208),(27,14429921343),(28,66497856824778177679360139),(37,66497856833785376934101131),(38,4868357722476940028562449382998154),(53,7160007531152248088733600763568157),(56,6368958884011645846577117779017768),(57,963221926042033300959301853199),(58,916177787583101432530488442964),(65,47189460052425859839010432891090083866),(69,6973711534159880872102),(77,1080987619922960590),(78,1116992773347090489),(89,2139948428184489377798),(95,6936818042713054355603),(96,6899906541816393212043),(104,9150404799261513031734),(106,68010121106633110146613403),(120,2434171436620659544999567877865519),(121,222104838832168),(127,31131758528153741401669642),(128,13208413748962376736809),(131,10847144907794660253719),(132,74962256293718159898493070),(147,891425031574052344718489616454),(155,7121267441558950232111),(159,91276187042908412123127846),(165,17531121683048928624328710),(166,32038452901873012317683722),(182,7708226808319567020413126003294265),(183,3579078221850571399216),(186,1053939631262097546),(214,13577348635934796931113),(218,2361417455556568121384),(219,4132304886632685076520),(222,1040437628540108969),(225,5030636817228073641831362123006046),(229,131954281685166),(230,8634112159971199967296),(233,1666395090622799925),(237,2332742040212997880927001661210630),(238,101167352135719),(239,284378441956145499050819400810568529462521270972547112),(247,837771247731761298),(248,56826413423925238221193362),(251,6641620596288398672011),(255,14020102016151365050397),(259,102816149790859),(283,1842038771873669164),(296,1427412408148984384114495694619371959092576280),(309,136901614207129),(311,842274297670402223),(313,1116998273120780440),(315,1116994424628682904),(319,36271648864101102483046444),(320,1414163272303001642),(321,1414163272303001626),(322,1414163272302936090),(323,4722789853673566847002),(324,316949223900460361085373579320),(343,127005942538375),(346,13577857550939363016752),(351,105565801365660),(352,9187564022332975931565),(354,12416393279),(355,104576031423285595711594522),(358,1099002567986659442),(359,132505044328583),(373,21269980672137193424543189720009203790),(374,316949224232528776009104212016),(381,828762948495360138),(384,6937391252185562137352696987500616),(403,1089988765688963158),(405,9150593985088197378200),(407,7933036814229268979851),(408,136905439715529),(410,132504641470601),(412,1049465169229701263),(415,27506161805062804009533446),(419,32039633624114613744893962),(420,55497418992198156086805039802011418694),(424,8302021236950171861131),(429,8486475169637231820934),(435,1121523863249158325),(436,123159598211278),(438,1835103),(447,134704671678677),(449,101167352111273),(450,8929206034601488801927),(457,66499000698579723998519450),(460,113813078204570),(468,67707852753721205614714937),(476,1121528814205788361),(481,131955691233486),(482,73144476635651749588893752),(484,136904768413877),(488,14429134919),(489,34457559077345613054541842),(499,8043753310219270668434),(503,73148719985835630598242474),(506,118211393142926),(513,134704604553426),(520,9150675058121249792105),(547,1040432681274458250),(548,118211795427475),(553,96768768655499),(558,1121530462734844057),(559,136903761952921),(562,316949224232528776009641082936),(572,128657693171867),(573,8855401009271242760281),(593,299616552525276953219219030072),(594,9187568538578664890567),(596,123160135155868),(597,8929192508410853286034),(599,522470889196339260),(600,12987624806369609916503),(601,1585333595798102089),(602,827014676888993628745944915982),(606,36574249303442874782384190),(607,106115154436265),(608,284755528881373902947058376729),(612,118210789073042),(632,133056142303399),(645,14430118089),(646,7627077366491404415415201427030088),(647,599235825428872510129172832431),(650,1085496168560591049),(653,1121529363625943209),(661,9150666051479267508390),(664,63145347830451359732031829871780257818),(673,4280081522647210885149),(674,71032915320544748394373286),(682,599232499111769452597506064552),(683,33853944816841031007174696),(687,869297544769167533),(690,131957301846188),(719,134704335896755),(731,297140974715081595626671513649),(734,9187451438390478045365),(736,136355885252793),(745,127008023109771),(746,828762948294213779),(752,1121523865061097589),(769,233105055793214),(776,544987236320862256),(780,213856219643910),(781,8486466158039661658246),(782,148985033605126),(783,8633778838071021232156),(784,213308745809960),(785,1824007880823758854),(786,224851335921670),(787,224853617901608),(788,3449143),(789,316946806048744554688426737712),(790,4722803383716721328190),(791,3547451),(792,9187564043773251289260),(793,8634004053787322966044),(794,3099395317540793450536),(795,3186971),(796,13208332681419566997542),(797,3318043),(798,3416349),(799,3514653),(800,3547421),(801,38689611161288901929926716),(802,75264524655624065786445995),(803,916150591401302634678472015922),(804,216059672625224),(805,237503102304318),(806,118211392684167),(807,162181455118376),(808,34457559077345613054541851),(809,8486511180284925698087),(810,114856808282388700995469372),(811,11843088944889862635558),(813,74961665925842512922607768),(814,38689094494803009225408526),(815,3547439),(816,3984933617467858059293),(817,11437526296992653131814),(818,41210976781947583926384232969246588984),(819,8929061901823173083271),(820,207996898847108949220239237138),(821,284754923422195782868470538262),(822,41376927422658410936198717563786805270),(823,14056995480657270898744),(824,3547447),(825,36269877760486248263516184),(826,8929278040516533821549),(827,3350841),(828,3383611),(829,264937908971150434294726705166),(831,1711434386572542012),(832,136355079839911),(838,3547457),(839,3187043),(840,3099395317538511470598),(841,3187015),(842,222656742391880),(843,1441187618846343216),(844,224306009833544),(845,11585037195888474431514),(846,1121515068766748853),(847,111228887008355488753393767),(848,9187564044322335940742),(849,118761685901447),(850,227808473316528056540720521230),(853,3481935),(854,3514703),(855,3187027),(856,3383639),(858,316947410253454002462005059606),(859,828762948696924295),(860,3514711),(861,1630365194696540234),(862,3416411),(865,3514715),(867,53332421574718),(870,9150634525731382108343),(872,13577312604388663763017),(873,1824024375511933004),(875,69521167655635010467184703),(877,3383655),(878,8744810635517526139046),(879,3449191),(880,3481959),(885,3383659),(886,3416427),(888,11745312903),(889,185597739801547613401270213800770380128317821525754008),(890,75264561576132708304052391),(891,981884786002575423),(893,8523413693231168536710),(894,284754923422195783419971215386),(895,13651108587333000773682),(898,30575955900959757638835940182018482236),(899,3416435),(900,3449203),(902,792729753094414482),(903,8633913992795529773222),(904,123626685157616383599058984),(905,74962293200719307437859016),(907,114363102445743),(908,15532735037343984713784),(909,73148498426729119146459270),(911,932346290217803914),(913,74962293200719307437867208),(914,1414180314733232157),(916,209465555796030),(917,299616552525281457370682630206),(920,4722789856972907184176),(921,3383667),(922,4722888959806357078078),(923,230906032537662),(924,100617260490887),(925,316947410474810426097557692478),(926,96718788228421268221132829),(969,819733752497750062),(971,114852675774871425656905788),(972,6937183316949163745137512682283054),(974,1080949679992610877),(975,9150593984535890436142),(1044,105564794134577),(1045,100949475365906288218857546),(1046,14832836817),(1047,113813011112078),(1048,118761685925959),(1049,1085489020191482032),(1050,9150621011627119288416),(1051,9150621011629736509529),(1052,69518842983037269615321177),(1053,423374103261872157),(1054,9150666047626010296409),(1055,83571004678233),(1056,3449209),(1057,3088705),(1058,8633778846318163615771),(1059,40214015230224041072471937393508171824),(1060,3383599),(1061,1878063174201868348),(1062,1085494518957400233),(1063,1058442681200779430),(1064,36574286124868479958515768),(1065,13872496542763753201752),(1066,227057741840446),(1067,38690090862203211029659704),(1068,986404880519880904),(1069,614084151698678278722293522494),(1070,4722803383716452892734),(1071,846824135148410040490903928854),(1072,316947410622438425180156444710),(1073,36574286196931022201487422),(1074,38690090862208708990451768),(1075,12282380345),(1076,9150666051479267770566),(1077,127008023109774),(1078,936862535503962251),(1079,7707914884910832174155544377737276),(1080,1053962173196869770),(1081,41210956365848918770812401175008624696),(1082,1058448728514674830),(1083,91277699689437103546294314),(1084,1441214007528063023),(1085,8855419025868775497821),(1086,235304079048766),(1087,114363101986887),(1088,8486322025257252274310),(1089,105565599940671),(1090,105565600006207),(1091,11142315338119512449038),(1092,75264635363109005894025431),(1093,911162559004888571988586995760),(1094,8356652372349728772538716756885552),(1095,6789226075725338370219),(1096,36573880323514957748928556),(1097,34156102421726245486452765),(1098,132506722082992),(1099,8892366588004559020166),(1100,2629947),(1101,1044962122311065775),(1102,1121523864993988761),(1103,316949224306288730706983714876),(1104,121510465020114),(1105,11806492703664571375664),(1106,3514721),(1107,299610809426589934044477620249),(1108,103916399558813),(1109,36574249204342790111494173),(1110,3383643),(1111,2892123),(1112,117657945514073),(1113,3416379),(1114,3121499),(1115,86322065850502),(1116,1040449725382910154),(1117,1094495120471548102),(1118,981863339888590894),(1119,119861130412127),(1120,3481903),(1121,8264798949191549976654),(1122,113809252540550),(1123,13355924648408021327914),(1124,123709286916303),(1125,120406926311558),(1126,14698111110),(1127,36574286084320138648584248),(1128,3449175),(1129,38689426680315922522431502),(1130,4908912633630383511871285630451880),(1131,127005875388591),(1132,9150593984536427307062),(1133,2892119),(1134,3416445),(1135,1121530462063755417),(1136,9187573042176412975271),(1137,9150593972441799458873),(1138,1013431426891743432),(1139,106114953126063),(1140,113811266068650),(1141,213310893555784),(1142,240188780772721979184090939440),(1143,1117020816129319080),(1144,842267148361449518),(1145,120411020517523),(1146,102814740201606),(1147,12550627462),(1148,11745312907),(1149,12550791307),(1150,864771402401169472),(1151,8043645160598039691326),(1152,13892968602),(1153,98416693690502),(1154,1085473625686343855),(1155,118209782366271),(1156,3383631),(1157,2892111),(1158,284757342233196325944452268058),(1159,16644833409),(1160,1085494517078286505),(1161,1523775),(1162,1040432130981970062),(1163,8929260079443331440723),(1164,8486340029205837258813),(1165,8929206021953145167936),(1166,864793938631483456),(1167,783712101432008750),(1168,1053928081825734717),(1169,8892344067255361183910),(1170,1058451471387484224),(1171,13208413754460270542886),(1172,8634085096041432768608),(1173,72846340956976084891861126),(1174,118761685950611),(1175,9150670557827942449320),(1176,9187577558970179969199),(1177,869295345141883022),(1178,102816686727315),(1179,132505715417264),(1180,8855446081008020537486),(1181,3481969),(1182,9150548933144977547322),(1183,123159933321309),(1184,36574249303445074409619530),(1185,127007553347719),(1186,1035943925054292115),(1187,70730204160225930346872970),(1188,1085496168627437740),(1189,8892384587557446713513),(1190,176480206962750),(1191,74962293200719305290121384),(1192,864792845160399020),(1193,1878064824006098994),(1194,113809252540554),(1195,4280058992004623204408),(1196,8486484158686758821927),(1197,20106926480521241346459497879342301232),(1198,38690090808160015501213752),(1199,1085473625686335657),(1200,101716906614955),(1201,38690090862210908685041720),(1202,98967926169768),(1203,316932297389292601654840262682),(1204,1035925232752582790),(1205,101716906614956),(1206,1117012568180719711),(1207,1918659564040838266886),(1208,7626800101776696917023053826572344),(1209,299616552599050415966396022834),(1210,91277847263391892178780174),(1211,1612380482732572742),(1212,38688024574640084908064782),(1213,74962256293718160435437736),(1214,1666398390298755122),(1215,69521315265629591570571398),(1216,8633913992245169733770),(1217,1441218405574623285),(1218,1116976274834137143),(1219,292766414593671194),(1220,614091406360526741946252124216),(1221,72844901912764557504618652),(1222,8892199940523017183388),(1223,9150639005139001606187),(1224,132505379938511),(1225,1085496166949920910),(1226,13208332681418425950255),(1227,34156102421708652494954522),(1228,1117015859333111863),(1229,1058466322848465038),(1230,96718788480624496822640688),(1231,113643491664804369251631160),(1232,1121528813870399654),(1233,8892371081157349408951),(1234,1089990964712218714),(1235,3481963),(1236,103915594293390),(1237,96218677321870),(1238,842273747377643662),(1239,1914089222441812010),(1240,38689574254271261716135983),(1241,132506722107501),(1242,38689574245281106435366974),(1243,13892706350),(1244,1843224),(1245,1085491220020134095),(1246,1053965465691201632),(1247,14630510679),(1248,131945757810735),(1249,131953072807985),(1250,1711429987989159996),(1251,12349530163),(1252,1116998270905163831),(1253,13892796551),(1254,119857237205085),(1255,1013428127752904908),(1256,1035946125889749135),(1257,1035946125889749126),(1258,136903627759817),(1259,123709488226505),(1260,1013428127551553739),(1261,1657386792460615728),(1262,1040449725315760270),(1263,1013431426891849928),(1264,864776894657568827),(1265,118211594215559),(1266,121510464995532),(1267,114363102478511),(1268,936862535503896711),(1269,1080969475833340072),(1270,9150670557827942711496),(1271,134704738697416),(1272,123709622509772),(1273,118211594543239),(1274,136904298930380),(1275,1116998273120706712),(1276,7084387452663326171179),(1277,123709488201926),(1278,121510196502728),(1279,1121529363693240532),(1280,123709890977992),(1281,113643749955257344492765209),(1282,9187577558973267247304),(1283,75264487681049131083939979),(1284,129204361674891),(1285,1914089222441615402),(1286,113813011087535),(1287,1085491219147604166),(1288,8486326530506415726726),(1289,1035928531555958918),(1290,14631419999),(1291,132506252378321),(1292,981897978665754648),(1293,133603213631654),(1294,14362984543),(1295,1053959974374162527),(1296,1080981572138434655),(1297,37222805957337297256416767353769615374),(1298,114852122309487822994112541),(1299,11745247375),(1300,1058466322915647686),(1301,9187577545776375971992),(1302,134706416476340),(1303,101167352160403),(1304,4464630031477811691576),(1305,4722803383716721393726),(1306,38689094629935189986885658),(1307,1008927826593300680),(1308,436899197137535038),(1309,127007620407462),(1310,136904298914002),(1311,12550520966),(1312,1441187619047669789),(1313,1090003059340124272),(1314,75264561576133810567446734),(1315,130307833176236),(1316,1121528813870252208),(1317,255044967790932805512935759894),(1318,132505110650929),(1319,931003754997659810073753878577),(1320,7626978365443625745080110658600985),(1321,1085496168627806416),(1322,131954280636463),(1323,127008023134415),(1324,1558298803491651610),(1325,114363102093451),(1326,38689205310399632647012378),(1327,136902151184556),(1328,13577348635934797389872),(1329,8458081752435895626034420575330386),(1330,228707009282110),(1331,4722803383716452745245),(1332,4722803383716654284862),(1333,1855553423006335036),(1334,4722789854223926706202),(1335,38689094494807957900247062),(1336,114363102478471),(1337,4169446097500903030832),(1338,1085491219147604103),(1339,118211594469465),(1340,8486466158589753508040),(1341,75264635363109005894017224),(1342,1121520017039089872),(1343,29319808793404828972982298),(1344,130307229155533),(1345,9150566928848098377817),(1346,13208413754460270772294),(1347,100617193595046),(1348,833264349233897640),(1349,1040455771153162409),(1350,1121523315976364201),(1351,1121515066015031413),(1352,8560329705974331457736),(1353,1040455772629491847),(1354,1121530463808970968),(1355,936862535235461255),(1356,1080992019110232231),(1357,114857140314817162126262332),(1358,316941969902780279295553617942),(1359,1121530461929537689),(1360,1085473625149415592),(1361,8486515704233438339277),(1362,1121528814205984976),(1363,1612380482799722594),(1364,36574286084320138648584217),(1365,100953275899619967203147855),(1366,869295341987151919),(1367,284757342233196325944452268046),(1368,70730683825120790760251596),(1369,8634058125577939419334),(1370,1085496168627699916),(1371,224854490456104),(1372,102814740267142),(1373,38689611147776452572176413),(1374,9187573055923462799573),(1375,4169432579004432867376),(1376,190773858123838),(1377,1053937981860438159),(1378,4722789856972907151408),(1379,36574175471422335386845231),(1380,596758433233301074223645048888),(1381,981886983818403975),(1382,133603012305043),(1383,133602945056915),(1384,12281389107),(1385,133605092802707),(1386,127008023134343),(1387,5030577379783549263696759060414551),(1388,38689906295681632461873181),(1389,7895909108658951888924),(1390,7600896284529714061370),(1391,4746653365566915466453483746058440),(1392,7708172398800219968447085843800093),(1393,4746653365566915461945481910894726),(1394,1666466560019808338),(1395,7707632597100673135379230344486984),(1396,33853797224871843798024232),(1397,106115557032093),(1398,4169455099202062680104),(1399,36574286084320138648576025),(1400,990912328639266950),(1401,4169446102999400841278),(1402,13577312603838975057999),(1403,75264524642109967228846280),(1404,14497275987),(1405,4746653365566915461932287771361414),(1406,14430126151),(1407,118211594018951),(1408,14020070494803673833564),(1409,132506990485680),(1410,12322848430735546228806),(1411,13892796555),(1412,1630361895557636173),(1413,936862535503724678),(1414,198465338834984),(1415,14056995498251604688984),(1416,96768432914478),(1417,9150548930945954291766),(1418,927837191085834374),(1419,1581152),(1420,127008090284167),(1421,15200693613227263066160),(1422,101167351947411),(1423,11806461204855794393129),(1424,4722789856972907175984),(1425,1842038772410589241),(1426,21270102344309476111585259408702406696),(1427,1657386792259428429),(1428,1843264),(1429,127008090284233),(1430,1666466566462398514),(1431,1666447872617250931),(1432,29319882598394422070968360),(1433,1121502422705299632),(1434,106115557187752),(1435,16242204843),(1436,8560329705972183711912),(1437,1089973376687325330),(1438,1089998115900416135),(1439,136904701567177),(1440,136901546647641),(1441,136905572950073),(1442,11806749443478283337776),(1443,136905574121529),(1444,9187564032779745624237),(1445,136903762043084),(1446,1121523315976560841),(1447,8560329705974532849870),(1448,1121529363693281496),(1449,9187568552323835470040),(1450,1121529364297220297),(1451,8892389116998885998797),(1452,123709554401361),(1453,11806492703664705593400),(1454,175926223003696),(1455,100616454479923),(1456,316947410622438421332469669935),(1457,38689906390261073732845630),(1458,316947713149059253364725530686),(1459,102816619479187),(1460,134706416484541),(1461,1121523865061089449),(1462,864788446912536744),(1463,1121520016703463627),(1464,75264561576132710451806408),(1465,842273747645841542),(1466,3579078226248617910320),(1467,842273747646120104),(1468,1040434330609311916),(1469,616568195199875894981376540872),(1470,8855486620551492485288),(1471,316941969976585272188461531210),(1472,1085496168560664777),(1473,1121530462130856089),(1474,517286693199875440651236909881136198934557),(1475,133603213639863),(1476,824257699600760999),(1477,1053963823470960778),(1478,1044962122311327951),(1479,8486479672687237652682),(1480,32039633637626512138633243),(1481,1121523865060548665),(1482,936862535503929483),(1483,1842034374364004401),(1484,1612398074985767010),(1485,819750800968704143),(1486,7626800101776549144912080545464376),(1487,1058460275534053515),(1488,133605160050835),(1489,1085496168627699915),(1490,9187564043225576104141),(1491,1058460275534569670),(1492,9187564044874642219212),(1493,8671005660219488985293),(1494,1085495067505270953),(1495,1085495067505197165),(1496,5030636812392517770641665379778620),(1497,133606837706953),(1498,66499000721098271890817167),(1499,2596433175123781686979756030353430),(1500,8117553796213210931354),(1501,1040455772629557383),(1502,1044962121035997319),(1503,1089990971155439762),(1504,127008090284239),(1505,599232499923529776281624625298),(1506,9150666051479267909830),(1507,134702590951592),(1508,1121530463137489065),(1509,2596448044912654372142095438168120),(1510,12618090910408166268950),(1511,12618090910408166268998),(1512,36574249190831991229481016),(1513,232760536037143348928926007322),(1514,134705007132872),(1515,4722789854223926640666),(1516,8892375600151817486536),(1517,1121528813870399686),(1518,1121523865061171369),(1519,106115220611121),(1520,9187582063672540201140),(1521,9187568547375093317812),(1522,131953543487662),(1523,9187564022332975931560),(1524,104575551798932480008347677),(1525,14020966698481915248693),(1526,1747432393037717551),(1527,11806492703664504217625),(1528,1819489987075645487),(1529,284755528844466903999616098330),(1530,1085463729074946190),(1531,8154438232074015719486),(1532,9187564045425740357849),(1533,1085496716772638891),(1534,6899911046515666509959),(1535,1121528813467541680),(1536,100617260753031),(1537,1049465169229701254),(1538,1121529363692978356),(1539,74962293182699961126068424),(1540,11585037213481465929757),(1541,1040448076048335047),(1542,1896072624640639014),(1543,13688060625574446301264),(1544,1085481323207401670),(1545,9150670557827942441133),(1546,34155253799430815851380785),(1547,1008921229322182856),(1548,15680277460337686274096),(1549,576949579437753854169768378502),(1550,8523413684433464967302),(1551,8486321992267675230262),(1552,130304208887976),(1553,1008925626429022364),(1554,73148646153818941439819930),(1555,14020102020550418202669),(1556,8486488680436113498246),(1557,50179614501320403205255507223513284614),(1558,127005942538415),(1559,9150666050929376960608),(1560,118211795869831),(1561,1630427866859126826),(1562,1040455773166624934),(1563,69823804979453883109982342),(1564,9187347846252192981163),(1565,38689094494803559316799526),(1566,13651113095330943262802),(1567,11437499272096421175334),(1568,1085473625619234989),(1569,8486339975326613233703),(1570,15638126793),(1571,7896044216647773003834),(1572,73148498426729119146459279),(1573,127008760782983),(1574,13872528070710058090552),(1575,12482781245),(1576,1049465171377447046),(1577,11142617080943813640206),(1578,38689906381258822280511550),(1579,1035947225669755014),(1580,299615645461923308781659619353),(1581,13651113095330943262770),(1582,1585329197751697487),(1583,12322888959833724805134),(1584,22655974096869103612010752069389633118514609176728),(1585,12215238719),(1586,1008892084880941117),(1587,11677458487),(1588,12987084341976450662429),(1589,837769048171569290),(1590,1657386792527921232),(1591,423374103060561962),(1592,101167351849095),(1593,8892118868581959295122),(1594,8265123232005697019962),(1595,851283145722814630),(1596,12550561934),(1597,2698716878314298179424837593439613262607663166),(1598,1085463729074913426),(1599,118211594363033),(1600,36574286124867380446748728),(1601,1035941725024346255),(1602,136903225057464),(1603,4464630031478080127036),(1604,1053944579802652841),(1605,833266547921584281),(1606,11745312914),(1607,6862977020473640075402),(1608,12886392895),(1609,11677474879),(1610,102815948431406),(1611,65592158678838173196681372),(1612,968389382633021583),(1613,10402971711),(1614,9187568547373482696884),(1615,1008891537675518010),(1616,56221692228169096970223754),(1617,12322906976431257542726),(1618,8966153565948462915718),(1619,981886983817895994),(1620,9187519004480523329721),(1621,56524034363530048353452170),(1622,968389932053233811),(1623,12886327359),(1624,842269348727054478),(1625,12885418031),(1626,109411206029450),(1627,1121530463204679852),(1628,981890284097585215),(1629,13355925639),(1630,12885418039),(1631,128648968003659),(1632,121510666248348),(1633,1089984367642452046),(1634,4908937404823691635959190891774014),(1635,16241336437),(1636,1040455770549117063),(1637,127558852501670),(1638,1085466478122492072),(1639,132503232192687),(1640,1062978720112394410),(1641,12765583798204147130397),(1642,6937153602757642903437406078885910),(1643,1121528814071316649),(1644,12685074613),(1645,1085496168560730313),(1646,1121528814205984944),(1647,1085491220020134100),(1648,12765628834750780792858),(1649,4908912642396202648349303235002568),(1650,131957033476281),(1651,13355929156955920621615),(1652,1121523315976298665),(1653,4746653366473757432139193024839814),(1654,15033958529),(1655,133047014580307),(1656,118761685573767),(1657,74962293182682366792278184),(1658,8634085150470546735193),(1659,1008923974476701785),(1660,4464621024277013389359),(1661,51681409065008),(1662,70428415436174596618125454),(1663,8671010152272834715817),(1664,7896134288640320413774),(1665,1117015867252736089),(1666,56826413428428838251389096),(1667,1103483076057931942),(1668,8634058125027579388042),(1669,38688983890914605919617038),(1670,134706416558269),(1671,4722789856972705759261),(1672,4280058992004623171613),(1673,1261583),(1674,32946327979816186408239144),(1675,13208386729564038815782),(1676,74960522106096258035064984),(1677,128106460790951),(1678,1794111),(1679,13208337187767973437478),(1680,1067481767030907018),(1681,11476779147),(1682,103916198355125),(1683,126456051392551),(1684,75264524642109965081100456),(1685,128646820257835),(1686,990912328102002771),(1687,8486484121854260568154),(1688,8265123242997524987979),(1689,8265082709507608797327),(1690,4464548966684519170110),(1691,9150620988537844391975),(1692,233104049160251),(1693,136355885293753),(1694,96718788444595699803717679),(1695,93694038682141518159069203),(1696,72846267003352858939023534),(1697,747786514375139103323181146126),(1698,4746638500611864140527183178645551),(1699,96722699510146236577939504),(1700,136355549028417),(1701,8634040080387332194393),(1702,222657614946376),(1703,224306882388040),(1704,932341891634380939),(1705,8523413693231168536719),(1706,824255500577259655),(1707,932345739992227975),(1708,842273746773426310),(1709,8892389113150192607367),(1710,1121530463808970936),(1711,7261402250730260869058943500255270),(1712,1163291),(1713,3579087224650907090984),(1714,1121529912375124149),(1715,11806713414681264357435),(1716,1085473625216540847),(1717,227057741840443),(1718,1711431636585504828),(1719,299614436683722691535803154476),(1720,11585037196439035723823),(1721,8486484144393913065499),(1722,123709823778905),(1723,1085495068646301872),(1724,29319882544347378251866159),(1725,425902152826340190515131678792),(1726,869295344738893918),(1727,936862535235256395),(1728,316947410622438425180424880170),(1729,133605897986214),(1730,508958439301931055),(1731,1089956879851757596),(1732,13651135613328006242354),(1733,1117012562409168989),(1734,119853277708350),(1735,337600321879096811397787721985908256784422),(1736,96768164479022),(1737,14630527069),(1738,96768433111086),(1739,29319735037954830299922472),(1740,927827290380312637),(1741,1121528813870096557),(1742,10469515325),(1743,932341341542989959),(1744,136345952133207),(1745,871584746813684485620121690199),(1746,10469777501),(1747,4908937404824060539301723594489918),(1748,131955220553809),(1749,131956428775520),(1750,83567246254135),(1751,100065759207481),(1752,8486466127797655748697),(1753,8265105217604838694970),(1754,83568722632727),(1755,83569393999959),(1756,1040432130646196270),(1757,4169387534761620635695),(1758,136343804387383),(1759,599230683324566935369851322424),(1760,72543149811950203743993918),(1761,136351656190009),(1762,96723215973956399202287676),(1763,8043708243427744768027),(1764,127005942538409),(1765,12282282041),(1766,6491118844265341811969377731731470),(1767,1121528813870317752),(1768,792354166447780901173894512687),(1769,63143238737189537170682219542423756829),(1770,9187564034979037544632),(1771,4868357728522528402354075288985660),(1772,133603012305077),(1773,133602945179801),(1775,38689869402176441069002778),(1776,1080992567254687822),(1777,9150512902143969075257),(1778,109411734719758510718410799),(1779,29319919406308679481688093),(1780,1085496168627544240),(1781,1053962166686457949),(1782,7084252339178893434944),(1783,1085495066498629805),(1784,108203104088588605979025455),(1785,9150639005135377129515),(1786,128655343083563),(1787,777501306706093033125370069039),(1788,5755960665082306428990),(1789,8855491099955487432747),(1791,9150422813660022513722),(1792,106394622395765445926568028),(1794,1116978477548707933),(1795,927827291655610446),(1796,1080949679992873053),(1797,106394622395765445926568027),(1799,8486186877131357364311),(1801,940909392186893088302765359164),(1802,1532018),(1803,8486470663288825249975),(1804,38689795628729638756933694),(1805,106394622693016217552953438),(1806,9150287705671201431641),(1808,9150666051479267893455),(1809,1008927827197329617),(1810,869295345544593565),(1811,990912328638873675),(1812,1121529363693052087),(1814,614091408352576911636838203448),(1815,73148498539327906729353390),(1816,14020102023299734536252),(1817,13873068569194185670744),(1818,614091408353108355084968460350),(1819,127006546518185),(1820,8892384612846214152361),(1821,1085496168560468137),(1822,596757829619378413292138127536),(1825,1094493471136743607),(1826,117655865139289),(1828,75264561576132708304085172),(1829,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527455,get4 s2527455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c6eec16d0b99 0x321c2d6854d0932 0x203c3c3880d106a 0x1c9c4378cc51022) (w 0x375c42a86f90e2a 0x1d6c14c8b3515d6 0x10b42d68542998b 0x1efc3e587c30efa)) (q (w 0x150e14c800d166a 0x2bac2a185eb18f5 0x209c2f58ad68a87 0x17b42a18aeb0ffa) (w 0x2ab43a18c2d198a 0x70e0e182e31afa 0x70a2a1cc2d0e85 0x36414b41c381ce))) (q (q (w 0x5e40ce819f044a 0x70412a892f01f6 0x1d0c3dfc95f120a 0x1d0a56bc1c3155a) (w 0x31ee12e8aeb920a 0x262600689890f85 0x1ff2439c8731b7d 0x320c4c488731b1e)) (q (w 0x67c07e8d0301be 0x3ec0bc855b033a 0x7041198255125e 0x257c56b8743120a) (w 0x21ce55681c318f6 0x160c27d83970df5 0x3ec0bc8b371896 0x70412a819d0342)))) (q (q (q (w 0x21cc3a18905022a 0x21ce0e18aad12be 0x2cd4085808b0339 0x2ab43a182e505c6) (w 0x19843be408b90e6 0x2042330c00d0f86 0x21546fc87271c62 0x3814321495f8a96)) (q (w 0x19842a5895f1026 0xb9414c892f0a96 0xb8c045898d1a06 0x30b406f81c310e6) (w 0x21cc1718aad0e86 0x70e19a80248117 0x22e07380e30115 0x1d42172c6651c59))) (q (q (w 0x244c2f3893f1466 0x37c04585e91a06 0x2712045c0e301ce 0xad219acaf316b2) (w 0x33cc4a742b589fe 0x704482898d0c87 0x1996099870e8cc3 0x31f2439c949129e)) (q (w 0xa243e1495f959e 0xaec43942898f9a 0x1d0c0e089050cc2 0x8a215dc5e50bd2) (w 0x1be40e886db154e 0x203c3cb880c8cc3 0x2ab43a147979022 0x16b441a88649313))))) (q (q (q (q (w 0x20d6408880f1026 0xbec0898059147d 0xdc0f48865845e 0x7845c44aa7920e) (w 0x2ab62af822b045e 0x96c17382e31a09 0xb8e4c48aad04aa 0x15344ad866114c1)) (q (w 0x1f142d684d509fe 0x343e587c90f8e 0x1be415a875285cf 0x374c3c442b590aa) (w 0xad43ab46618f8a 0x1d6c17181a505ce 0x1f1c38287c4856b 0xb9e00687cb0f92))) (q (q (w 0x3f403f8afd09d1 0x8ac102822f03e6 0xb9c39b86df09fe 0x3f46af47058532) (w 0x7545b1822907da 0x153c2a884d503a2 0x191c3e48c870bee 0x1c144118a43103a)) (q (w 0x1c9c38386df10de 0xb9c42a8a650e6e 0x140431a42e78532 0x8bc07e84e70a06) (w 0x16c42d78b090286 0x269c2fb85fb0a6a 0x153426a87270dc2 0x1f344108d6b1a72)))) (q (q (q (w 0xb9c41388251036 0x22c17182e90532 0xd8c34a42b5856a 0x110c0a380f30a6e) (w 0x207c3e581ad0ade 0x16b42da86750eea 0xb9e27f85cd07e6 0x10ec0ea8d6f19cd)) (q (w 0x191c3e485cd09aa 0x208c521881d0ee6 0x59c076866105ce 0x1c9c376870701f6) (w 0xb9441a86f90e2a 0x4dc01b885514ca 0x8cc171808b0e86 0xad412d825d04aa))) (q (q (w 0x2984091803285cf 0x24ec27385330a6a 0x1c740fc86db0dd6 0x59c5ce89730e2a) (w 0x13fc2a684d50946 0x1f1c3e280fb0b5a 0xce00687cb0f92 0x3b419a82a71b0d)) (q (w 0x207c3e58441106a 0x109439385ad0eea 0x215438a85cd05ca 0x614019825d09fe) (w 0xb8c12a825b05ce 0x19820fcc2b50466 0x2154393883701da 0x153c24d873487e7)))))) (q (q (q (q (q (w 0x75407688910f1a 0x1f2441e85cd0876 0x290c40e87730c8e 0x59c1f981f91046) (w 0xb9438a870701f6 0x614019885514ca 0x95411982e305ce 0xce15a825b04ba)) (q (w 0x2c241fb85b10c69 0x7e615381ff0bee 0x1f0a019c0330eb5 0x343a1813701ce) (w 0xb9e1718912856b 0xba414c81df0e8d 0x29840d681a50352 0x8543aa85890a9a))) (q (q (w 0x1c9c37c864b0c5e 0x4a40da41a990aa 0x59c19a842508ca 0x271427f82c3127e) (w 0x153414c85f70b6a 0x3b46c98750835b 0xa644e282d3035a 0x69417485e71bb2)) (q (w 0x6a43aa854d14c2 0xb9c42a86f90e4e 0x1d5c3a9803305c6 0x6a617187468067) (w 0x1d020d6c83f0ea1 0x6b419a80ed054e 0x11943938425001a 0x8cc0d4800d10aa)))) (q (q (q (w 0x6b627f803304ba 0x119422080e71019 0x6b43e38771001a 0xcc12e823305c6) (w 0xa12019c7570ea6 0x1d6a0d6c19f027a 0x6541cf40338066 0x12bc3a741b599a2)) (q (w 0x343a082a7198e 0x20445c2878683bf 0x18bc01985eb03be 0x1af442a87270c96) (w 0x39c0d4800d14ca 0x38ca0d4c0330bca 0x77e42a8715107e 0x110c21d8aed02d9))) (q (q (w 0x369c2d6824f048e 0x77c41a88110eda 0x215449d84ff0e4e 0x1d1c0068d390ea6) (w 0xb8c0d480ed01d2 0x3b43a841a98eae 0xcc2f281a883bf 0x96c61640338eb6)) (q (w 0x137c4c4897b0353 0x1e5a123c0330bda 0x1e1c3e182a70e52 0x2ec2127c13701ce) (w 0xb0e3c387c3054e 0xad412785eb01ce 0x91e1238743026e 0x4544bd854509bd))))) (q (q (q (q (w 0x91e0198e37048e 0x30b412d8d8312f5 0xcc1238989022a 0x91e59582f48067) (w 0xce3ad80df0065 0x2d8c127c42515f1 0x3504119803710ae 0x204440685ad09aa)) (q (w 0xcc2f681371016 0xad607387430116 0x14e405383c71c4d 0x13540a3869b16c6) (w 0x2994376864b0c5e 0x17ac40642e3801a 0xb0c643848305c6 0x1e1c00685ad054e))) (q (q (w 0x37c3e1880b1022 0xad43a1813701ce 0xdc4d142b58eb6 0x109457c8a628587) (w 0x8cc2d6885714ca 0x204440687ff127e 0xb0c09b80e71346 0xcc15a85ed0bde)) (q (w 0x1d0c09b81df0116 0x9544e38d448587 0xad471b86f30bd6 0x1d0c09b808b0066) (w 0x1e1c00682a71762 0x4dc07380e30f86 0x4dc0ef82c30e86 0x39c40942b58e86)))) (q (q (q (w 0xad615a87a5026e 0x127424f8cdb05e9 0x179c3ff42c38bd6 0xa9c0a38bd7015a) (w 0x4dc3e18787101a 0x96c4c542e38e86 0x39c17142e781ee 0x77c15a85e90bca)) (q (w 0x1efa0efc743026e 0x704137825b166a 0x3482137c03303be 0x1940cf80410a82) (w 0x225428583c11202 0x70407386cd0b0a 0x77c0e082e7125e 0xad6137808b0066))) (q (q (w 0xbd41e083d51931 0x67c36685850a16 0x21cc60981790aba 0x3ea171c1c10be2) (w 0x3b4171855b1c4a 0x9bc25f892f056a 0xcc0ef81c10116 0xf5c20185a884df)) (q (w 0x23bc2c2850b05ea 0x304c2ae86dd044a 0xaec26d887304b6 0x22c13785e50bd2) (w 0xcc0ef81c1030a 0x257c0738c6084df 0x97407d814f02a6 0x6740d48c2d04aa))))))) (q (q (q (q (q (q (w 0x77c0e0826f022a 0xa1a019c08b0066 0x44c466408b828e 0x1fe4216880e8353) (w 0x36cc3e641df904a 0x9be245880884bb 0x122c62e88af19c1 0x12f43e542b5815a)) (q (w 0x114a15dc7c90f8a 0x13fc62642e38216 0x20dc41e87150eea 0xcd617288550882) (w 0x38d21f9c24d158d 0x1f72201c4bb1a06 0x32bc2014443897a 0xcc65744038066))) (q (q (w 0x1f5c22187da8937 0x1dbc25e87748887 0x128e221824d0ee6 0x100c25ec8fb0011) (w 0x24046d483c4897f 0x12fc49a80c30466 0xf1620184bb1a06 0x1dbc3ba85ad10a5)) (q (w 0x244a201c7150ee6 0x93420143c5878a 0x12ec681833510aa 0x12ec68183c50886) (w 0x284450d43c58066 0x17a41e2440383d6 0x15162f387c0897f 0x93427f82890912)))) (q (q (q (w 0x1eec3e487c50ec6 0xa2601984bb001a 0xa2451985e71b25 0x340c1e284bf0a9f) (w 0x2a9c24d43c58976 0x128c19a43c5878a 0x7a4509449b8976 0x1dc42a6816c8947)) (q (w 0x171c2208437107a 0x126c37c87270b92 0x5b625d8855066a 0x17a401983c50bda) (w 0xe7c0bf8564866b 0xd5c02e819f19a2 0x16b425743c582b6 0x2a0c3ba87650542))) (q (q (w 0x17ac24d84411bfe 0x5b6019891302da 0xa260068dff0511 0x126e19a854f02d9) (w 0x1a6467d8983172d 0x215449d8683164e 0x20f441c87651a72 0x110421b843d1bfe)) (q (w 0xcd40b682890936 0x12f20b6c4bb0066 0x5b465782c5126a 0xcd671a82898066) (w 0x353455b8bf10e61 0xa5a24dca331a9e 0x21405244bd8532 0x107c5978a12810b))))) (q (q (q (q (w 0x12fe3ee87d10b5a 0x17241258d150ae1 0x223443c81fd075e 0x109425f454f9b76) (w 0x15346ee44bf885a 0x1f743ec84ff0b5a 0x3054530456f8fae 0x16b433a8b271032)) (q (w 0x16be21e84370b8a 0x13fc2dac54d0e55 0x207a2e4c7f50fee 0x2c02208c4110b6a) (w 0xb844b88b971a9e 0x16540e8822b0466 0x172420f83c70822 0x10b421289830b5e))) (q (q (w 0x1c5437c8683087a 0x299438388550e4e 0x10dc01985ed0ade 0x215439387150df2) (w 0x20741e38b648823 0x208c0ef85ed083e 0x109420888171486 0x17a425d8289066a)) (q (w 0x173407e8b5e83bf 0x13fc49385ad0b2a 0x153a144c7d70fba 0x10dc42a86f90d06) (w 0x17da19ac1af087a 0xa8467d85ad0ad6 0xa7439844119032 0x1a5434c80f3172e)))) (q (q (q (w 0xec4208886307ee 0x1c9c1258245075e 0x21541728d351466 0x77c48984430576) (w 0x5c439844118066 0x124c2e585f71122 0x1c543938245092a 0x205c42a82e5190e)) (q (w 0x110c15088231486 0x2c3c6b641718066 0x10440b842458912 0x5c60ef89130576) (w 0x16b416e82a10f95 0x2b442ca42bb8b8e 0x17e2172c7cb173a 0x2c7c15081b11662))) (q (q (w 0x260c15d82e519f6 0x107c1e3843d086e 0x1a0c216874d084a 0x1c1c42a87270e2a) (w 0x1fc59d42bb94ca 0xaec14442e58462 0x1cdc38a87070dbe 0xbdc1e3885514ca)) (q (w 0x1d34212841f0842 0x5c44898033085a 0x12bc402428983be 0xa84430881d0bd6) (w 0x205c3e48a431046 0xb9407e82890fb6 0x1d3420f842105ee 0x244c0b88425085a)))))) (q (q (q (q (q (w 0x30620b8c1df0066 0x119469c854d0252 0x1f5c3dd87d904a2 0xa26363854484a3) (w 0x6cc0d889830c69 0x1a0c24a84930762 0x21545198d3519f6 0x8542f282510512)) (q (w 0x77c0b889130132 0x2663ab803302da 0x1862128c2c51c85 0x11bc4758105015e) (w 0x1b843618b27124e 0x9c244887d1276 0x243e984ff1a72 0x1d0c19a87d70f76))) (q (q (w 0xf1c5d0843d086e 0x107c1ef842105ee 0x1094216874d04a2 0x5b40ef81710132) (w 0xe9443640278066 0x26d4579833d0f9e 0x1f6427f84891472 0x2d12057c7d70fa6)) (q (w 0x3f434c822f172e 0x260c27f8927164e 0xa8424489c4820b 0x4143e28801102a) (w 0x1a0c37c87270dbe 0x10f421b88550e6e 0x1d34212842105ee 0x16941184105885a)))) (q (q (q (w 0x2408280ae8513 0xf1c5d080270bca 0x1d34128841f07be 0x5c404c8425085a) (w 0x9e019816d03be 0x17142fd852f09c9 0x1cdc25787270dbe 0x179440e8a3910aa)) (q (w 0x1f2440282a10912 0x94401387db102e 0x10841e383df05ee 0x1094216874d083e) (w 0x5b40ef81710132 0x93439f40278066 0x2be32b82de8133 0x10b43a68ba10011))) (q (q (w 0x107c3a64105884a 0x1f4a0b6c425085a 0xb1c3e741719bda 0x6b20efc7d90fa6) (w 0x9c3ad41ad8c5e 0x28cc127846e804f 0x9e2127c87d0d86 0x204085820d013e)) (q (w 0xf8c5668ba10462 0x34ec2d4409f83da 0x130c46d879884a3 0xaee25d879f0f36) (w 0xaec1658e451465 0x16c43f42bb960e 0x1ae41d28781179e 0x10b443e8d350e76))))) (q (q (q (q (w 0x1e243c1878f0596 0xaec3a7848b0ef2 0x29a215dc8fb0bd2 0x26ac66642c79926) (w 0x55c02c82070182 0xaec06e8d03058e 0x12ec01380330e92 0x81e17e87ec8183)) (q (w 0xd6a060c0c10e9d 0xaee1f582f107f2 0x23e402d840313a2 0x306060800701b6) (w 0x164c1e7836b0cd1 0xc9c1548a630e6a 0x1cdc3848a651c26 0xb1e3fd88550e4e))) (q (q (w 0x22022c0451729 0xb1c31643278946 0x1fec3fb848909aa 0xf3437f42c78fea) (w 0xc9e0608326866b 0xd6e2448ae70c59 0x82c14b8193129d 0x42c16289f701f6)) (q (w 0x245b381e9126a 0x9c19380c10066 0x10f416387d08763 0x9ec363842d086e) (w 0xcc2f683b1042a 0x1f7443087d8858f 0x69449544038fae 0xbdc201894d05c2)))) (q (q (q (w 0x109420f842107b2 0x8cc5b380fd0d8e 0x2d9c08588ef126a 0x17b41d882c70012) (w 0x3040138033064e 0x2062060c74f0bd2 0x81e5e68417040e 0x274a163c0070e35)) (q (w 0x30416342bb8576 0x322c05242c791f2 0x960cf80250376 0xb1c0b685a51425) (w 0xcc06088830d8e 0xc9e44186c6858f 0xb1a1d8c00d0d8d 0x6fc17142c791f2))) (q (q (w 0x1046034800885c7 0xc9e0608033064d 0x1d342108e2f02d9 0x3041938425085a) (w 0x25141288ba08887 0x124e0048acd03da 0x110c1638105064d 0xb5616a8c80820b)) (q (w 0x1f2c2d68489048a 0x1b1c122c00d0f76 0xbbc1ba89ec864f 0x912221cab30736) (w 0x10b43634245885a 0xcc060874d048a 0xc9e0198326848b 0xc9a297c9010dad)))))))) (q (q (q (q (q (q (q (w 0x156c2c043278182 0x95c3e380fb0376 0x37fc297889710c2 0x14be17b87c50f96) (w 0x1a0c0068b5b0805 0x2154393835a8807 0x10f421b84e90b8a 0xd6e00687370dbe)) (q (w 0x14b41ad8b5b0fad 0x3442a86830806 0x108417b85670066 0x14bc0138233084a) (w 0x8ac07e810b0d02 0x10841ec807f05ca 0x24193842502da 0x41416380c1048a))) (q (q (w 0x9345014245804e 0x3041d88746864f 0x27e04f80088183 0x27c3a6842d0181) (w 0xcc1638105048a 0x6fc085819c813f 0x27e04f874e8183 0xb143708977045d)) (q (w 0x13542c88b630e16 0x330a082c7d70fb2 0x13f45d74245964a 0x22163c5cb0bee) (w 0x27a1adc8f311f2 0x26cc29a43b18bde 0x13540a383a509fa 0x12fc3ec885d0b96)))) (q (q (q (w 0x1c5438486ed0bd6 0x35ac2d6873714ca 0x1d0c3eb87bb0fba 0x251438d44039106) (w 0x28cc2418481097f 0x92c18c849a8a5f 0x2e8c27e895d0e26 0x21741d2852f1306)) (q (w 0x215434180270806 0x220c3a1809f0bd6 0x1c6a201c0330762 0x1094216874d11e6) (w 0x100e1d8809f0806 0xf1c27e8ba30901 0x120c1d28b630b96 0x28cc42e84d50e2a))) (q (q (w 0x1f5c2f587d910aa 0x126e2d687bb001a 0xf1c17b85eb0209 0x1d343b2816d0842) (w 0x126c212842d0882 0x227a082c7dd0b5a 0x2b7216ac5ad05aa 0x13f462884e50e2e)) (q (w 0x12044838ba30e9a 0x16442c983c703a2 0x1c541d286db0e66 0x1d8c12685cf10a2) (w 0x120c24b877d01ba 0x1f1c2d682d509aa 0x41400687c50f96 0x152c38842d58bd6))))) (q (q (q (q (w 0x13f4191857d1a9e 0x16b451885cb0496 0x215438a83a50e4e 0x1a041cd82448937) (w 0x161416381670dba 0x69412588730b06 0x1f2c1508cfb05ba 0x28cc39386830936)) (q (w 0x215438a885d074a 0x14dc0a18626848b 0xc643e5881f1a9e 0x1c4c12585f30b5a) (w 0x2e8c27e895d0b96 0xe944c18245067a 0x217434187150dda 0x91642a8a651466))) (q (q (w 0x412163c07f0455 0x100c16a85eb048a 0xcc013809f0762 0x10b41ad874c820b) (w 0x27c2018105084a 0x23d404fc09f0bce 0x1dfa082c09f018e 0x23cc0044245892e)) (q (w 0x1d346d1874e85ab 0xd6c52d82ba86b7 0x215442e86c9074a 0x41404f80cd1936) (w 0x3ba1adc09f116e 0x42c41783ff004a 0xec02080b907d6 0x2cec15d871b0086)))) (q (q (q (w 0x109425d800902da 0x27c1ad842d0e9a 0x960198105004e 0x1f2c3e08bf30ef9) (w 0xd6e3a6885b001a 0x1ec1158c23083d 0x2dc1ad80b700fa 0x1f40b680a70976)) (q (w 0xcc082809f004a 0x94465809e804b 0x96012809f018a 0x2e463a808b0f15) (w 0x326c534408b83a2 0x27c3a7874d085a 0x124c0458a1286b7 0x122c3a184db014e))) (q (q (w 0xd6c04f80a7049e 0x1d3c01988830976 0x241a045c105004a 0x93a1d8c0fb03ca) (w 0x33ec3e0424f8912 0xec4019824f0fa6 0xb8c0cf8c73034a 0x29c004803b0082)) (q (w 0x94045835b013e 0x8aa01dc105004e 0x1f45d0808b84a2 0x27c1ad803b00f6) (w 0x942f384db004a 0x1d6c012c0250bca 0x27e11981dc8077 0x19f416e8ad10505)))))) (q (q (q (q (q (w 0x38406641058d16 0x93e23f83a283bb 0x93a026c2bf0099 0x93e0028b3b003e) (w 0x94630085fd12cd 0xdb21adc9bf0e99 0xec6002800303ba 0x35c21ffc2930461)) (q (w 0x1a0c118867903a2 0x17f405782df01fa 0x27d2057c1470c02 0x316440e44038696) (w 0x124e41088150ee2 0x1e443c68c590eb9 0x126e0578919053e 0x1f243e28c590ec5))) (q (q (w 0x93a24dc49b0f9a 0x18406d80cb0bce 0x4d40e7424f943a 0x44c03189808a5f) (w 0x2cec06580da8a8b 0x153e002811300be 0x15be4f1847d01b5 0x153c0028b3b1892)) (q (w 0x153e2f385ef049e 0x1df22c0c2ad17a1 0x2f442d7c2a1055a 0x2f422dac6010eb2) (w 0x13ea2e3c7a3123e 0xc441ef85c989be 0x93c2a7811915aa 0x9461508250849f)))) (q (q (q (w 0xd6c127c5eb049d 0x6c1448afe8a9f 0x93c1d880da8513 0x200425b87e68763) (w 0x30c41f589f28c8f 0x12ac1ff4657800a 0xe16002838487ff 0x198640284b70fd5)) (q (w 0x153c14485e90761 0x330c25b89a48513 0x36c1ff83b08cd3 0x93c0028289070a) (w 0x3394116424f8a9e 0x8b661a85a709f2 0x2c1a144c2a11ae1 0x239c0fb40c98192))) (q (q (w 0x22604480d683ef 0xecc46483d7139d 0x113422285c0870b 0xf8c5d08acd0b52) (w 0x296a1d8c36d03da 0x2402d80db070a 0xdb42f284db0762 0xffe2f3835b049e)) (q (w 0x2222222c5af05b9 0x73c07c89f7192e 0x39405c8041033e 0x16447c8c8901ce) (w 0x16942cd8a130456 0xf8c00485e90bca 0x179c1ad83ff13a6 0x37721ffc24f06da))))) (q (q (q (q (w 0x1bac42086f90e4e 0x250435d843b0dde 0x13542a684ff0bfa 0x275c65689ce8877) (w 0xbdc1e38a768a9f 0x21045428c3d0b96 0x1c9c39686db0e66 0x2c0427f84d50bfa)) (q (w 0x67c4e145a78b5a 0x303c61e45af834a 0x25e233ac5fd0a9a 0x25043d1467d828e) (w 0x126c21287a10f4a 0xcf41ca849309a2 0x1d3424087571386 0x39407089450e92))) (q (q (w 0x31448080db01ce 0x17bc1ff85eb06da 0x2402d897e8d17 0x1a2e127868b0d37) (w 0x211c2e382a10cf9 0x18042fe8435049a 0x270c249849b0f4a 0x3943a4874d0e7e)) (q (w 0x186c028806501ce 0x1a2c25085ef08ee 0xffc127836d0bd6 0x23cc2658bb48927) (w 0x240406d8009128a 0x124c24dc8cd0192 0x2874249c24f06da 0x23e42f7871a8943)))) (q (q (q (w 0x274c1f0867d8012 0x93c24984a1119a 0x93c34d449387fe 0x2a8c02680fa8943) (w 0x72c0f18e4904c6 0x284c07380e102ca 0x1c06289010946 0x17ac1ff824f0942)) (q (w 0xb52026c36d0926 0xdb4026844d0192 0x2874026c493049e 0xf54252831482cb) (w 0x59422689d30842 0x93c1b68493009a 0x5961ad804d87fe 0x1dd20e5c0e706d9))) (q (q (w 0xb563ae876b1156 0xb5412683f30b8d 0x1e44056825087e7 0x2f42128c8090f9a) (w 0x1c62249c8191232 0xb841f986871486 0x94416a824d0926 0x270c0e8841f084a)) (q (w 0x284c4a280e501c2 0x18042fe89010946 0x1341ff824f06da 0x9460b281cb0e92) (w 0x67c1cf854702c5 0x42c4fb81cf099e 0x284c118844f00ca 0x1f403d8b1d083e))))))) (q (q (q (q (q (q (w 0x72c1b682510186 0x9460b2824f0012 0x107c50283fd16e1 0x5944eb8251089a) (w 0xfba0b2c36d07fe 0x26ac38681cf02fe 0x39c02180410e36 0x1c02d80db147e)) (q (w 0xffc127836d02ca 0x17f42224165809a 0xf444cf42518c02 0x1a0c36d84ff09d2) (w 0x2dc216ac6871082 0xdb42268a45188a 0x82c14b825087df 0xfbc4b6827905aa))) (q (q (w 0x66407280e10e92 0x36c07380fd0216 0xb1c03e82310466 0xaec1ec807f128a) (w 0x22fc323866113a6 0xdb41ff804d02ca 0xdf4391404d849e 0x596221830313da)) (q (w 0xd4c38983371745 0x26ec4fa82d5971e 0x2ad4628839b08ee 0xeec1278aa30bd6) (w 0xcde1ad804d06da 0xcdc1b6824f0935 0x128c1d885f086a7 0x279c1cf805b0012)))) (q (q (q (w 0x27b42ac837509b6 0xd4c127844d13e2 0xcdc1b689d70776 0x25144624353809a) (w 0x107c4fe89e7073e 0xcdc4eb83531376 0xdb4026824f0776 0x233a1a9ca1d066f)) (q (w 0x291c2c143b1855a 0xfce196831487df 0x233461483df0cf9 0xcdc1a9824f13a6) (w 0x1ef424881fe87ff 0x261a222c7e30f02 0x200c3e086350286 0x14142d98445096e))) (q (q (w 0x21042e785d10a0e 0xb84342868711ba 0x29c07d81a503ea 0x284c47c82e310e6) (w 0x17c41f185a50012 0x93c4e986010bfa 0xd8407084250c8e 0x25b42278a19049a)) (q (w 0x15642a580e70e92 0x29f44f889ed0aba 0xd4c02684d10896 0x124e19b83ff06da) (w 0x7a446781990979 0x36433484a316ce 0x124c51f85e90992 0x39c50c8749049a))))) (q (q (q (q (w 0x25b4212844f0836 0xdb43008a7d09a2 0xffc1a9824f13a6 0x330418a4493866e) (w 0x126e1b6842101c2 0x11342258c0713e1 0x93c1ff84930936 0xd4c19b836d009a)) (q (w 0xef418a89fa87ff 0xcdc1a983ff077e 0x136127836d009a 0xfa423180a3058d) (w 0x296c240433787f2 0x3145dc435386aa 0xc1419b83530012 0x314a1decbc506ab))) (q (q (w 0x3f417086831092 0xfa416382e50466 0x270c02880d90902 0x17f420189e7073e) (w 0x115c2f787490c02 0xdb426880e7077a 0x17ac2f384df049e 0xa8433d43bd809a)) (q (w 0x7443aa86010e8e 0x14407e80090102 0x10143a1835308fe 0xcdc50783a109f6) (w 0x26ec127835508c6 0x179c26f85ef0a1e 0x39402685eb0a2a 0xdb41de80e70e92)))) (q (q (q (w 0x16140bf81c6866f 0x213419b8aa50a26 0x17ac28784df01ce 0xdb41de85ef0bce) (w 0x302c1cd4337809a 0x127424f804d08ee 0xcde1ad833706da 0x28721a9c05b173d)) (q (w 0x2b4c0044337866e 0x27dc163435589be 0x240738423038e 0x30d442681151c7a) (w 0xd2c5d3835510d2 0x1134227844b13e2 0xc2c1d0803f1782 0x134127836d1172))) (q (q (w 0x32244bd4355866e 0x120401f8067185a 0x17ac26f8bc50836 0xdb426885e70bde) (w 0xd5419b88cd01b6 0x91a01fc24f009a 0xfc24f849d0996 0xfe19b804d06da)) (q (w 0xc2428c88bb16a1 0x29f424f849d05ea 0x1341b6803f089a 0xfe1aa8a15066e) (w 0x91e3c084b70f09 0x1d0c08a8d831135 0x200c2c281a5015e 0x174425b8ca709fa)))))) (q (q (q (q (q (w 0x21042f484450bf6 0x1a14343866911ba 0x91c1568a41119e 0x934564854b0ab2) (w 0x18042fe896d1432 0x3940708a7d06aa 0x1d2426889f1084a 0xfc026833701ce)) (q (w 0x29043a040af86da 0x17f42e887210d1a 0xab433d43098c02 0x1d8c3b8875f03a2) (w 0x8cc126822b0eba 0x13f43ad86010612 0x2cec20d80fd09e6 0x29f4003835100b2))) (q (q (w 0x27c421280e501c2 0x17bc073874909a2 0x1342f585e709be 0x233406d805106da) (w 0xc2619b824f015e 0x30b41188203192d 0x21341848067022a 0x23342f584df01b6)) (q (w 0x38407380af0bce 0xcdc1aa824f09a2 0x2be01f836d009a 0x25b4334824d12ad) (w 0x1cfc3a48b53055a 0x39407384cb048e 0x120c1b6860101c2 0xdb405782c306aa)))) (q (q (q (w 0x8c2123c04d007e 0x107c21085a509de 0x179452984cb0613 0xdb419b80af048e) (w 0x2bba01fc03f009a 0x337c1b640af8c02 0x2d740c78794848f 0xcde300868d0cbe)) (q (w 0xcdc38189db0ea9 0x3f412387571386 0x23e42f785eb1676 0x23cc20f800907aa) (w 0x14426784cd0e92 0xdb446680db01ce 0x285401f83a5049e 0xecc18589fa848f))) (q (q (w 0xfc026836d048e 0x3722123ca1d009b 0x32412343379516 0x2322127c24f0012) (w 0x36c1ca848107b6 0xfc1b6824f018a 0xecc1db88e5048e 0xd6c1b6803f048e)) (q (w 0x91e2f3804d809a 0xe143a6424f942a 0x13401f836d049e 0x2eda01fc247137e) (w 0x17da026c6010bfa 0x91e30085fd0cde 0x27c2127c34b13e1 0x15644f8434b869a))))) (q (q (q (q (w 0x22e41b98ab086a3 0x17f44b1416582ca 0xe565bd8a0486ab 0x17b42a4804502b9) (w 0xbd407c837306fa 0x6720aec4070b7e 0xfc3a243bd97f6 0x20642c08788877f)) (q (w 0x331c1d8874087d3 0x39c3a480e10c02 0x233a1d8c75b06da 0x3843008a430f3a) (w 0xffe1b680e70e92 0x39c3a480e10b69 0x1d144e4875b06da 0x113c212803f0bde))) (q (q (w 0x942203c36d01ce 0x3841ff899f1086 0x9461b680e70e92 0x208c3c686fd0f91) (w 0xdb4073874901c2 0x28542f3840687ff 0x180466388ce880f 0x18041a88ac8888b)) (q (w 0xfa21a8c42506da 0x2bc3be449384a2 0x124a057cd870eba 0x384212860106a2) (w 0xd461b680e70e92 0x207a222c2ad0889 0x1abc2a684d700ea 0x13fc47582470d1e)))) (q (q (q (w 0x331c2e640758b8a 0x13441b644938bfa 0x101e1b68a01080e 0x91a24dca0109a1) (w 0x101c50a4247998e 0x10d43b34407943a 0x350c621818e8943 0x17a41cf8051077e)) (q (w 0x2124252c03f0c02 0x1d0c4e182e10d06 0xdcc0b288b913ce 0x27420386010bfa) (w 0x12de01f836d01ca 0x12dc25683fb083d 0x12de1b680e10996 0x12dc25ec1cb0e91))) (q (q (w 0x39404e8a40896f 0x135e01f836d0c02 0x271439785078d1a 0x293c252450f855a) (w 0x1a0c34388491082 0x135c3a044a58bfa 0x22e44f38743094a 0x10943008ac906ea)) (q (w 0x39c3a4809d01c2 0x13444f8803f089e 0x12961b68407096e 0xc2c5e285a114ad) (w 0x200451288148a2b 0x23744208757133e 0xab426b86850d0e 0x1d041b680e70e92))))))))) (q (q (q (q (q (q (q (q (w 0x27407084250a2a 0xfc22780e70e92 0x134420384a506da 0x12963ad836d096e) (w 0x1e242a684ff06a9 0x255c156879d0f16 0x5947108601198e 0x27407084df0906)) (q (w 0xdb407280e70e92 0x12941d84165807e 0x3940738749013a 0x1344212803f06da) (w 0x1294203836d02ca 0x34443a041658eb6 0x22021aac601198e 0xfc03289e70a8e))) (q (q (w 0x3842418354894b 0xfc0e58749013a 0x17941b684d101ca 0xd4225bc75b02ca) (w 0xd2c45c85e50bda 0xdb4227809d080e 0xdb4594875b007e 0xdb20b2c165096e)) (q (w 0x126c1b643518a9e 0x106c578444f82ca 0x93c4ef839b14e2 0x113c0b2840706da) (w 0x2804127c35b02cb 0xd7a20dc36d09a2 0x179c127444f8006 0x17442838720896f)))) (q (q (q (w 0x10942fe8ba309fa 0x27420d824f0bd6 0xdb407280e70e92 0xe644344507807e) (w 0x17bc23f80af0a0e 0x137c073874901c2 0xfe44a18af10bd6 0x39425b816508c6)) (q (w 0xdb412784071402 0x942057c41b084a 0x2bc16a83e90bde 0x59407084250c02) (w 0x39c3a4809d0836 0x101c25b803f01ca 0x1f32057c36d049e 0x1e44049866b0bde))) (q (q (w 0x1ff43dc88270eee 0x39c3a484b7015e 0xfc1b680e101ca 0xa12057c24f02ca) (w 0x275c50a41659b8e 0x26fc3a680af06da 0x179c1aa875a849f 0x72c3a4809d01c2)) (q (w 0x13440728483007e 0x2bc127836d0896 0xb56070835484a3 0xd563c184b90f01) (w 0x1a12128c2511439 0x1fb21ccca211096 0x93a1f4c7fb0972 0xab44e244078bce))))) (q (q (q (q (w 0xcb423b839a8837 0x93c12880af14a6 0x1d2404e82d4815f 0xfc1b680e501ce) (w 0x2084287882484a3 0x17ac05782510f22 0x1d24070824f0906 0x2be203836d01ce)) (q (w 0x2bc26884250761 0x39c3a4809d080e 0x2be01f836d01ca 0x176c11985ab12ad) (w 0x12e43d5424f8bc6 0x1da2128c03f0f5a 0x285216ac7670972 0x7bc2d4432d8bce))) (q (q (w 0x7be2dc83d70bbe 0x7bc2568b6f1615 0x136c5d080e1007e 0x2bc19686a31782) (w 0x220f7c36d0996 0x1a8c2f481ef06a6 0xdb42658ba1065a 0x1d320f7c9bf0e9a)) (q (w 0xdb44df81ef14fa 0x107a0f7c5e7015e 0xdb42658a1508ea 0x2d541cc82dc865b) (w 0x287c50082ad0476 0x17f4196835504a2 0x120c3a480e10c02 0x39c50a873f0996)))) (q (q (q (w 0x1d12196c36d01ca 0x17ac19643998476 0xcb60f780af142a 0x1ef21d8c513169d) (w 0x1d3425c80930cd6 0xb541f485ef04a2 0xcb453e88bf06aa 0x1d2407280e1015e)) (q (w 0x9460f7836d01ce 0x279c1978b6f06bd 0xb56057803f06da 0x152c07c89510b05) (w 0x23742ef85fb04e2 0x29044ab86850b56 0xfc30085fd055a 0x39c3a480e5015e))) (q (q (w 0x1d041b684cb0906 0x2bc5a8851f01c2 0xe641b684cb03de 0x94439f874905aa) (w 0xdb401f80e501ce 0x17b4635854885ab 0x12b42ef8a8104e2 0x12944fe83fb02ba)) (q (w 0x137416a8353083e 0x1a8c0708b530a3e 0x39c12889d516a2 0x7bc057803f01ca) (w 0xe520aec36d0996 0x7bc4ea815d1782 0x2bc1b684cb04a2 0x2df20aec9bf0e9a)))))) (q (q (q (q (q (w 0x280428c852108ee 0x2ea426581ef16a2 0x57424f849d0bd6 0x576057825106da) (w 0x2bc0ae8a7d06b5 0x4bc66b42d586da 0x34a428984f5065b 0x1ac46da8414865f)) (q (w 0x8ec150876286ab 0xd5434182e105be 0x12041e3832f1386 0x1d3417b80d9077e) (w 0x17bc53c839b073e 0x18042fe840313ce 0x39c3a480e5007e 0x116c2128a7d04a2))) (q (q (w 0xdb4057815d09a2 0x7be16a81ef09be 0x29f40f785eb06b5 0x2be1b680af02ba) (w 0x28f20aec0e506d9 0xeec3ab41ef87ae 0x946057836d142a 0x28541b68385015d)) (q (w 0x169c235843a85ab 0x1d3c3ac8cc70ea6 0x137c710875b0eaa 0xdb450a83bb05aa) (w 0x19d21aac251015e 0x13fc2d685a708d2 0x1dbc3b587710eea 0x137c71083a50eee)))) (q (q (q (w 0xd54057836d0776 0x9440728a1505aa 0x9464df874d06da 0xdb42268bc11429) (w 0x55c44042d584a2 0xb541bf8a0486ab 0x113446483bb076e 0x2bc50a825106da)) (q (w 0xb561af83a284a3 0x179c128c25106b5 0x285c1ea841e86b7 0x94405784cf0eae) (w 0x126403a437f86da 0x91c33f85090aa6 0x9442338493088a 0xdb40708741055a))) (q (q (w 0x1a0c39987590eb6 0x1a1c420868511ba 0xfc04e874109ae 0x10341b680e501c2) (w 0x1d625e835b06fe 0x132123ca3d06d9 0x1cfc3a3823b0542 0x289c4148abe809b)) (q (w 0x1d2405783a50e8e 0x72c23e80db0bde 0xf544ff84fd07c2 0x113412885e7048e) (w 0x1d61bf836d00ea 0x1d3439f80930099 0xfc3ac874500ea 0xdb459482510bce))))) (q (q (q (q (w 0x1342f78250809b 0x17ac026c36d01ca 0x17940264075942a 0x15cc1ff87b68397) (w 0x152c17086891276 0x27744408cd11386 0x33406c804106ae 0xe9430085fd014e)) (q (w 0x1d3405783bb009a 0x1d24070803f137e 0x1d2123c36d01ce 0x1d41238009160e) (w 0x39c3a4809d0396 0x1a8c1a8803f06da 0x2bc03a83b3099e 0xfe4df874d06da))) (q (q (w 0x277453d83fd139d 0x2324004805b06ae 0xfc22686a306a2 0xecc02689bf0e9a) (w 0xdb403a83b70776 0xfe02685eb015e 0x57401f85ed0099 0x1f344c78986807f)) (q (w 0x346c0d281a30c22 0xfc10a8a530b06 0x35242d78ac4809b 0xfc4e482c9009a) (w 0x294c1848744809b 0x11bc3a740758bca 0xb84057c683115a 0x16bc11589070466)))) (q (q (q (w 0x13403a8d490e8a 0x10842f485e50906 0xfc20f85a5078e 0x3430289b4809b) (w 0x1f4c3ec87cf0fbe 0x1794241804d0f76 0x13620f83c70bd2 0xb6203ac03f015d)) (q (w 0x1d603a88790f3a 0x1dfc3ec89970fb5 0x1d0c52a80750f76 0xdc1848d1b140e) (w 0x2a542ef85db0466 0x1045408315009a 0x166c06684ad0006 0x10841e383e307f6))) (q (q (w 0x39c06c8cc1083e 0x179424180e101ca 0x1ed2026c0a70bd2 0xfc42a40758c22) (w 0x5764e487a8815f 0x32d2026c4cd0099 0x107c21080db07c6 0xdcc1ac41cb809a)) (q (w 0x2b45608ce0848f 0x1dfc3ec87cf0c0a 0x22143ef87bb0fa6 0x1d46fb4251807e) (w 0x1a0c4248679110e 0x1d601f82a105b2 0x1d43d386110f99 0x160c4e04075807e))))))) (q (q (q (q (q (q (w 0x94404e8075034a 0x1f4c5f4877e80eb 0x1af434182e10f76 0x63c30286591092) (w 0x8cc07e875b14aa 0xc24115823114a6 0x220c2568a8100ea 0x169418a80510e86)) (q (w 0x36c47c83c707f6 0x1794241841f0842 0x133466080030bd2 0x1d601f80e701ca) (w 0x1df2128c03f19f5 0x160c0d282511076 0x13340f784ad1502 0x221402681cb00ea))) (q (q (w 0x7be01f80e70bd2 0x67c4d5817d039d 0x182c16e417d808e 0xa1433c86830593) (w 0xd4632a880285b3 0xd4423680ad0c3d 0x1a0c34288ad11ba 0x107430583c705ba)) (q (w 0x176c16c84ef1b8e 0x4c4138811f0b76 0x5f409e815111c2 0xfc1508003140e) (w 0x12602480d282fb 0x4f40a380470f16 0x1e32069c2a105b2 0xd44056878b138a)))) (q (q (q (w 0x1a1431e88dd01a6 0x5f43a189c30d2e 0x36b444287470542 0x17a424181ef0e8a) (w 0x39c07285e5048e 0x34e02681cb00ea 0x4f43208049008d 0xd0c6708bd30d8a)) (q (w 0x1f643e780ad054e 0x34c3dd87d30efe 0x179412385e90906 0xfc07381cb009a) (w 0x182c6958978808f 0x1f6a024c7470542 0x1f4c3bf87d91126 0x2a5452a80490f76))) (q (q (w 0x10843a1859b062a 0x11c0288059083e 0xc2f485e50906 0x72c03a80e71982) (w 0xc242ed4047809a 0x107c210859b062a 0xc0268075008e 0x11e0708cc10396)) (q (w 0x35ea024c01d0841 0x1d0c21f84390376 0x255c0d280f116ea 0xde41be82330b06) (w 0x166c25385df06c2 0x93c28f841f07f6 0x1d9c15088a70fde 0x120c3f287e30f9e))))) (q (q (q (q (w 0x159c00680470b12 0x344da404d807e 0x1084024831480eb 0x1d43aa404981b6) (w 0x1d459087d280eb 0x129c1be8583034a 0x120c20f83c707f6 0x134676800d0bca)) (q (w 0x11c25480df01ba 0xda4711404d807e 0x2d6a026c047009a 0x18246e04075801a) (w 0x120c01f800d0ea2 0x17a43a38047009a 0x1363a884cb008f 0x2f4a069c03f1581))) (q (q (w 0xd0c01f80ad054e 0x18240068bf681e3 0x1d1c0268047007e 0x6ec3a140478bd2) (w 0xfc081865c809b 0x72e1198a9a82fb 0x1d420f7c3791065 0x147c5b542478c12)) (q (w 0xb66132822a849f 0x1d0a184c03f1ad5 0x26f440743579802 0x1f8c1d6880486b3) (w 0xdb61a186ba86b7 0xfc3ff8a831465 0x56e0ad874286e7 0x34f21bcc03f0e61)))) (q (q (q (w 0x182c3a4437d8596 0xe1607a8e3886ff 0x22821cac3fb13c9 0x18246d5439987f6) (w 0xefe01f87368737 0x28d21eac0af0d91 0x147c2be43e1807e 0x107c1cc8ce287d3)) (q (w 0x330c3f74047808e 0xfee01f84c68733 0x11c21fec03f0985 0xfc23743ff807e) (w 0x103601f846c880f 0x105a20ac03f0989 0xfc20c4417807e 0x104e01f84128833))) (q (q (w 0xe3220ec03f08e5 0xfc1c7438d807e 0xe2e01f838a871f 0x20ea1c8c03f0721) (w 0xfc519443b807e 0x112e01f88ec888b 0x29ba231c03f1461 0xfc56c4469807e)) (q (w 0x11b601f885688d7 0x192a237c03f0e55 0xfc5324471807e 0x11d601f887c88e7) (w 0xa1a23ec03f0c05 0xfc5704287807e 0x126601f8aba8927 0x2aaa252c03f1609)))))) (q (q (q (q (q (w 0xfc1a444a9807e 0x1ae01f806a8693 0x2172180c03f0601 0xfc63744ad807e) (w 0x12e601f8be8896f 0x218225ec03f15e5 0xfc5b144c3807e 0x131e01f8d0e898b)) (q (w 0x1cd2265c03f0c59 0xfc64344d7807e 0x142601f8a6c8a0f 0x34d2287c03f0c21) (w 0xfc2984515807e 0x14c601f89b08a43 0x36122a9c03f14e5 0xfc6c04581807e))) (q (q (w 0x168601f8c3a8b37 0x2f5a2d2c03f11a5 0xfc70045a7807e 0x16ce01f8e0a8b5f) (w 0x33e22dac03f1bcd 0xfc6dd45bf807e 0x17f601f8dde8b8f 0x119209bc03f026d)) (q (w 0xfc62a4465807e 0x180e01f8bb08c03 0x31a2308c03f19a9 0xfc70d461f807e) (w 0x18d601f895c8c5b 0xca31ec03f14cd 0xfc44f4033807e 0x9601f80248c83)))) (q (q (q (w 0x81a0efc03f03bd 0xfc0134207807e 0x191e01f8e18804f 0xbb2325c03f1795) (w 0xfc5bf42ed807e 0xee01f803a8cab 0xfe6ae851317c1 0x160c53c837515bd)) (q (w 0x280402346598776 0x197628f8bdc808f 0x1972330c2690d39 0x3dc28f826d17c6) (w 0x197635c841684db 0x11341dd8403171d 0x19ae070877e8cd3 0x8ba337c1c10e85))) (q (q (w 0xa9c6b84675803e 0x19e63ec877f0f76 0x33ac53c80031715 0x2f9c46a822a8cf7) (w 0x1a1600d811e8cfb 0xce60ce8339033d 0x12d61a184b50fed 0x1a1e4008c5f0fe1)) (q (w 0x2a546e7820f1459 0x10e421f8698841f 0x17b41968cca8d13 0x8cc2a1432d8a26) (w 0x1722345c37d05ba 0x172608c830f0bda 0x2d2c2de468f967a 0x10541b785728b7b))))) (q (q (q (q (w 0xebe1d786c90df2 0x2fa34dcc450a4d 0x341c6ae40bf83d2 0x4940c5469d84b2) (w 0x2a940bf8a488d5f 0x144a289d28d63 0x1b5e2ad8cdc8d9b 0x3732007c6af001d)) (q (w 0x2fd2357c68d0cbe 0x237423946db80b2 0x1bce09e82968ddf 0xa1a2e3c2cb0b8d) (w 0x242c1c746fd828e 0xdf237fc3ad07f6 0x24d4432437d855a 0x284a382c2c50e07))) (q (q (w 0x943ef470b8e72 0x2fe15b80be8e1b 0x13ea388c2630455 0x32c406d4719822a) (w 0x32c400f89468e3b 0xeec35847218bda 0xf9404680808e47 0x1cae2d68a028e53)) (q (w 0x30c5c384ab045d 0x1cc61e683e08957 0x1d0a399c3cd0839 0x2fe454a4735837e) (w 0xbec3a147378a26 0x3ec0a98bf48e73 0x1da605384068ebf 0x2eaa3bcc0930831)))) (q (q (q (w 0xee44c882f5154a 0x1e5e0d187428f2b 0xa0c4018d711089 0x113c5c747999ae2) (w 0x113e5598b4b18ae 0x1ea23cdc6c319c1 0x5723cec7650126 0x1446b0415d813a)) (q (w 0x1d0a3cfcaaf121a 0x21d43a147a19136 0x1e9666787428f47 0x2c6a3d6cce307c9) (w 0xf3420347bf815e 0x1f761e68418880f 0x1f543e1873d0f0d 0x2bc34147f986fe))) (q (q (w 0xc4a342dd85ba 0x7c00182d48ff7 0x1459d42d58d42 0x2a4419484f28ffb) (w 0x208e49d847c903f 0x222a413cde30f9d 0x20be23e87bf1276 0x1efa419c6b90831)) (q (w 0x12d41c64835835e 0x20e64a98472896b 0xff241dca0b08f9 0x18c390483f8912) (w 0x211628b85848e43 0xc4a1b3c20b06cd 0x9a41744847803a 0x181c0578a6a84d3)))))))) (q (q (q (q (q (q (w 0x1a140ce48498a9a 0xeb41fd4685833e 0x214624583fe9097 0x2ba2429c0f713d5) (w 0xca442348558256 0x43442281a109ee 0x1ab423a43298a2e 0x20ee1a1883a89ef)) (q (w 0x77a133c2671209 0xd0c20e41df9236 0x1ebc3d587b5079a 0x1bbe37785fa908b) (w 0x1f5a423cdf50321 0x367c3a14857950a 0x109c215869890b7 0x1a0c38a8a5090bb))) (q (q (w 0xfec46d8bcc90c3 0x125c2654863885e 0x2b442848658c12 0x11ae2d6846a90a3) (w 0x1bba32ec65d08e9 0x16b426b46ef8542 0x29f4226804690db 0x5c0508022808f)) (q (w 0xcec27c83a10262 0x116c28c83050bc6 0x8e1a1879e802f 0x155a050c4910f15) (w 0x1a143a1413186de 0xa1e0ec8286860b 0x33f20c5c1af0315 0x36c0328a5b0082)))) (q (q (q (w 0x3dc03282590e3e 0x116e2ac87948677 0x5640cf812f10e9 0x13e660683be82b3) (w 0x67228ccda90ea1 0x155e0f080c1199a 0x1f822a9c3ad0aa5 0x1fb43f487e7066a)) (q (w 0x24a440547958fc6 0x1fb60d789da8f3f 0x15d23eec2fd0fb9 0x21f63ab886f9046) (w 0x200a0c1c55d0305 0x11d2403c80718b6 0x203a43fc37f1966 0xf34403488388f6))) (q (q (w 0x18443f145958b2a 0x221624584ca900f 0x3012444cc650fa9 0x1bd2445c2630a3e) (w 0x98c445822f16f2 0x222e0f081eb01f6 0x220e44183ad1a01 0x3762446c32304fd)) (q (w 0x23dc480489384b2 0x53c52f82e89137 0x220cfc19f166a 0x32c390c0c30e42) (w 0x244c03280db11f6 0x1f0a44fcc670e96 0x3411580e70526 0x22862ff803304be))))) (q (q (q (q (w 0x31c43e181e91185 0x228406d80e70456 0x17fc006803304be 0x1d1465985ff026e) (w 0x1d12450c89f0e86 0x241c62b489f913e 0x260403d89bb022a 0x340668acb0f92)) (q (w 0x1c9c20d872100ca 0x296c23c83ff115a 0x33c2338901014e 0x279c19e87170e92) (w 0xa3c11844798a5a 0x240447b81131b3e 0x26040d487c08e43 0x344808a5b0e42))) (q (q (w 0x14b423c81a980ca 0x1c864d6887488f3 0x3423c87550e8e 0x4541e2447980ca) (w 0x240c46b43c59412 0x1072347c9010d1e 0xf3419e85f9116a 0x102c3a6861b0b56)) (q (w 0x1ec03e8077120e 0x17ac3e080cd1596 0x23243e583c50d1e 0x29c26784cd0bca) (w 0x17fc00689010e42 0x2bea03bc3bb00ca 0x24062807b120e 0x1ada066c0651202)))) (q (q (q (w 0x53c14781cf026a 0x44c6cf81a11302 0x235a1e2c0651202 0xf1400480cd00f6) (w 0x23ec3a340cd9202 0xeec03b80cd078b 0x228444f800d08f2 0x1de3a482ad019e)) (q (w 0xf16450800d0789 0xf1406683bb0351 0x329a066c8a1113e 0x124406687210bd6) (w 0x19444f800d00ee 0x32aa03bc0cf1142 0x3843be88fb0186 0x19400680771202))) (q (q (w 0x1de450889f01ce 0x1ada066c9f50bc5 0x44c6cf82c5051e 0x30c05d800901de) (w 0x227c480891311f6 0xcea03bc0771142 0x1c7c0fb83c9185a 0x1dc499803304be)) (q (w 0x2284032889f0bfe 0x4543a140778e96 0x30b42ce86f48353 0x97c117822b1262) (w 0x42c38741f78066 0x5dc47442c581f6 0xe8c1b883a082ef 0x1d0c09b8b1686e3)))))) (q (q (q (q (w 0x184c58b41f783ee 0x2df20fbc1f70eae 0x91a1d1ca9910e2 0x97c11743c581ce) (w 0x2f0a1e2c3c50066 0x8241e48d5d0af6 0x8ac12f81e303ca 0x349459941e384be)) (q (w 0xb520f1c25f03c6 0x31c42f285e7076a 0x604350867d0b06 0x2ccc07d8def1b36) (w 0x78e0f18aa104be 0x102e01980e7121d 0x78e0fb83c503c6 0xf1608e8e4b152d))) (q (q (w 0x335a23cc90f0065 0x3b423c826d0bca 0x7dc0f182e7038a 0x24dc4dd41c58e96) (w 0x283c294844308ee 0x160c34081150ab6 0x97c1dd8d771246 0x70412a825b01f6)) (q (w 0xce12f8033121e 0x30b4482833b06cd 0x3ea0f1c4790066 0xcc48281e302ee) (w 0x5de01983830382 0x78e07d8d690455 0x3b42c1818105ce 0xcc48281770776)))) (q (q (q (w 0x7dc0e281c10e96 0x8a40998c9c8067 0xacc14582b101f6 0x3b62f4847904be) (w 0x38a427e88230ae1 0x17a40768b33034a 0x4dc40785ed06b2 0x11e41cd80770e86)) (q (w 0x11e412f8aad0066 0x8aa076c0e70066 0x5de12f82c11116 0x39c23c80ed0066) (w 0x3b61858ad28067 0x16120e2c42d07f9 0x98c11742298a3e 0x44c3a14255821e))) (q (q (w 0xb060d78dfa84b7 0xdfa173c2f316ad 0xedc00b433b81ce 0xd9e304861e802f) (w 0x30a21cdc0050945 0x182c03a4477800a 0x11e60a886da80eb 0x20fa251c2d110ed)) (w 0x184c42544cd8c12 0x167635280768af7 0x3c2012c60f0049 0xf18922)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,516155),(7,50180425800181940729301195231133532202),(11,1121523315909451977),(17,34760565381073157921366095),(18,9150620989088540336225),(19,74962256289190918019350625),(25,12953509966),(27,14429921343),(28,66497856824778177679360139),(29,9150620989088540393569),(31,9187568552323835166900),(34,114363102224523),(35,75264118786712700137881800),(36,8486475169637231820954),(37,66497856833785376934101131),(38,132503030833198),(53,874024356756316928273650507805),(56,6368958884011645846577117779017768),(57,963221926042033300959301853199),(58,175926223003704),(59,639039),(65,47189460052425859839010432891090083866),(66,7969822201690033643656),(68,4462655056206179551408873255616652),(69,74962366951659658565574834),(76,83571004416057),(77,1080987619922960590),(78,1116992773347090489),(79,100617259786279),(80,1053928081825964123),(87,27717009470),(89,2139948428184489377798),(95,6899906537418346700947),(96,1085468127255675049),(100,14698537099),(102,1121523865665241272),(104,9150404799261513031734),(105,23287824446),(106,68010121106633110146613403),(118,1094501717474140307),(120,3948013102774603825181),(121,222104838832168),(127,31131758528153741401669642),(128,13208413748962376736809),(130,1059731986707192135532704915482),(131,10847144907794660253719),(132,74962256293718159898493070),(147,891425031574052344718489616454),(152,33853944816850376856010792),(155,869295341987176495),(159,91276187042908412123127846),(165,17531121683048928624328710),(166,32038452901873012317683722),(172,1058448728514699406),(173,129204093018158),(174,1116998272919207993),(178,777492238729148972721857060906),(182,115456841883737),(183,3579078221850571399216),(184,8043645193034236928064),(186,1053939631262097546),(187,1121528811319943351),(190,38689426536200734379425806),(193,72845344643625127272333452),(197,91278068637833224842985510),(207,75262753556493017099337870),(212,127005875298350),(214,130872714015405558066536474),(218,584378731421040985658298343599),(219,4132304886632685076520),(222,1040437628540108969),(225,1085464278494945414),(226,12987084355170791555159),(229,114857140314786373384503353),(230,8634112159971199967296),(233,1666395090622799925),(237,2332742040212997880927001661210630),(238,8302016720153049448586),(239,7018312956572696246457826399485978),(241,72844901903756808158544040),(247,132505983885488),(248,56826413423925238221193362),(251,16107708599),(252,4237634337858100592877346213997377552313024541),(255,14020102016151365050397),(259,846824135369716858559388114966),(263,9187568552323835429075),(276,1121528812326486185),(278,40380168722265586348964992461672210598),(283,1842038771873669164),(290,864776896872423488),(291,1835137),(295,1121528812863414441),(296,4362559536),(298,136901479964807),(301,100616522227758),(302,9150593984536695742522),(307,8892199941622327533721),(308,1121502422705283248),(309,136901614207129),(310,1121529364297031849),(311,9150566911255912357917),(313,1116998273120780440),(315,1116994424628682904),(319,36271648864101102483046444),(320,1414163272303001642),(321,1414163272303001626),(322,1414163272302936090),(323,4722884429266077171738),(324,11585037199187814793263),(343,127005942538375),(346,34156102444244244965580829),(349,73148498570861901555843206),(351,105565801365660),(352,72544183090809514660061227),(353,1085494518890602715),(354,70729023460508926341406892),(355,116010826260627),(356,1441187619047702584),(358,1099002567986659442),(359,132505044328583),(362,41377110008946352954966460263096967310),(364,136901480038553),(366,576496490592567352),(369,1085468127255666827),(370,1089987120784138406),(371,1085496718383653069),(373,21269980672137193424543189720009203790),(374,38690090848697359413002288),(381,828762948495360138),(384,846849518089030855946956030024),(386,8486322025807008301102),(388,27717009467),(403,113643749955257344492838937),(404,596756922740528242234702028969),(405,9150593985088197378200),(406,1121528813870080169),(407,75264524655623515695136942),(408,136905439715529),(410,111829881547431942942285874),(411,127008761110697),(412,8597218666330316988586),(413,1843329),(415,27506161805062804009533446),(419,32039633624114613744893962),(420,6774587278111916776881606179225670),(421,8670983143871089336523),(424,114856808354507317928738876),(425,129206576603275),(426,69520134529876093897367686),(427,100617260425262),(428,1080992568462647392),(429,8855419053355559501905),(435,193520556769309),(436,123159598211278),(438,13355951674954057736271),(440,113813212414094),(441,614085967374912069239392911422),(444,576496490592567344),(446,11806492730053185888285),(447,1572993),(449,101167352111273),(450,1085496168560328873),(453,1504246261309063238),(454,1504246261309063182),(455,1504246261309030414),(456,1504245711217672206),(457,66499000698579723998519450),(458,121510465020108),(460,1117025762320228430),(461,1035930730914758803),(465,4868357731243201936440578415059082),(468,67707852753721205614714937),(471,15200693639617891115056),(472,75264524642109967430238414),(476,1121528814205788361),(478,8892389103801457828006),(479,28186771518),(481,131955691233486),(482,8486439136440018600103),(484,136904768413877),(488,14429134919),(489,34457559077345613054541842),(490,23690477630),(496,4722780864068645797914),(499,8043753310219270668434),(500,1121528814205796521),(503,8892384607350803529900),(505,1049465170840576134),(506,118211393142926),(509,1585337444088873040),(510,1585337444088905816),(511,1558296054712582170),(513,9187491979034602627275),(515,12765664863547799822362),(517,16644579511),(518,1558296054712647754),(520,9262120979),(521,1540279456911474710),(522,1585337444088905808),(523,1540279456911376406),(524,1540278906820018198),(525,14020034461607198728221),(526,1558295504352788506),(541,35738289045533),(545,614091105900292572028834799814),(546,576514084792107070),(547,1040432681274458250),(548,118211795427475),(549,29319845722916825541869616),(551,616564870211051010642616639692),(553,96768768655499),(557,75264524660117768534352077),(558,1121530462734844057),(559,136903761952921),(561,544998782736515128),(562,38690090848697359949873208),(564,4722645736836559159318),(565,38690090857697961732169757),(566,4722911482202137542712),(567,36574286196933771651457086),(568,28992077886),(569,27918336062),(570,28723642430),(571,1035948325248549011),(572,132502896615563),(573,8855401009271242760281),(574,28455206974),(585,940939013525417476616874319901),(588,4722852921662146830365),(589,1013430327178821832),(592,7600743172038122463310),(593,11142297321521979711530),(594,1504253408134668358),(596,12323397936965327913039),(597,968376736571383963),(598,576514084523606078),(599,522470889196339260),(600,12987624806369609916503),(601,1585333595798102089),(602,827014676889547573699134742542),(603,35738087735338),(604,12765561280206010277917),(606,508965588744929342),(607,73148498539320759702372486),(608,284755528881373902947058376729),(609,38689869460746876463071270),(610,4722888963654916128830),(611,576496490391142429),(612,118210789073042),(613,576514084792041534),(614,193520556793944),(619,576524531226345534),(632,133056142303399),(635,22482518078),(636,4722834913862317752358),(643,544998783004950588),(644,576493741612089370),(645,14430118089),(646,7627077366491404415415201427030088),(647,66524816007216),(650,544988887132012606),(652,131956429406289),(653,1121529363625943209),(656,7708172342584394489531290641326106),(661,9150666051479267508390),(663,1080969476101775532),(664,4722848401019082522671),(673,127005942538286),(674,70729798237272470224715911),(679,1013428127551553683),(681,4169446099150103363632),(682,599232499111769452597506064552),(683,72844680538322124993282214),(687,869297544769167533),(690,131957301846188),(695,986406527102468231),(701,1585329197751664719),(704,62126769528879),(714,7505090787060335931266263843266610),(717,38689869460746876731506730),(718,27808651527893742229381134),(719,134704335896755),(720,4722645732437975711782),(722,4722830383871055749134),(723,576493741612023834),(727,12987624804170586660956),(729,12987624804170586660955),(730,3578961118364252373021),(731,297140974715081595626671513649),(734,9187446934790850674869),(735,544997681681326127),(736,136355885252793),(739,62126769537071),(740,8929264577001349898375),(745,127008023109771),(746,828762948294213779),(752,1121523865061097589),(766,4722884429816101527578),(768,4722888962556008562750),(769,614091407762758516924031156284),(776,846820508149126327687409426454),(780,213856219643910),(781,8486466158039661658246),(782,148985033605126),(784,213308745809960),(785,1824007880823758854),(786,224851335921670),(787,224853617901608),(788,3449143),(789,316946806048744554688426737712),(790,12987624840456081244257),(791,3547451),(792,9187564043773251289260),(793,8634004053787322966044),(794,4722911475605067776056),(795,3186971),(796,13208332681419566997542),(797,3318043),(798,576514084523458589),(799,3514653),(800,38690090857701260938379324),(801,74962293200719306162569384),(802,75264524655624065786445995),(803,4722875442959758254142),(804,216059672625224),(805,316949224232501751111798472760),(806,118211392684167),(807,162181455118376),(808,34457559077345613054541851),(809,8486511180284925698087),(810,38689205310399632647012426),(811,1089990971021189255),(812,4888640139939974774716667598012592),(813,74961665925842512922607768),(814,4722762847470307754006),(815,3547439),(816,1121515068766822581),(817,11437526296992653131814),(818,70730757467960454830981289),(819,8929061901823173083271),(820,75264524637605818181296335),(821,123707943551004),(822,41376927422658410936198717563786805270),(823,132504104607790),(824,3547447),(825,36269877760486248263516184),(826,109413756493959),(827,3350841),(828,777497073916053748044731400239),(829,579425459774628592790428836040),(831,1711434386572542012),(834,8486322025807343861928),(835,827013467521006100751174983694),(836,1837521980254421017),(837,792351447360810974627047653436),(838,3547457),(840,3099395317538511470598),(841,3187015),(842,222656742391880),(843,1441187618846343216),(844,224306009833544),(845,1080992019110355112),(846,9187564043223428407462),(847,111228887008355488753393767),(848,9187564044322335940742),(849,118761685901447),(853,3481935),(854,3514703),(855,1072111387100045938280890753038),(856,1121528813870252205),(858,316947410253454002462005059606),(860,3514711),(861,1630365194696540234),(862,3416411),(865,3514715),(867,53332421574718),(870,8486470661088258408595),(872,13577312604388663763017),(873,1824024375511933004),(875,9187564045425672847533),(878,8744810635517526139046),(879,3449191),(880,3481959),(885,3383659),(886,3416427),(887,4722852922211298689083),(888,11745312903),(889,846779546229489707),(890,75264561576132708304052391),(891,981884786002575423),(893,8523413693231168536710),(894,4722848400468722704410),(895,38689795628726339617996814),(897,102816686727343),(898,842273747377528895),(899,3416435),(900,3449203),(901,1035928531555958927),(902,614087779804550414239657631808),(904,136901480038569),(905,74962293200719307437859016),(907,114363102445743),(908,1040455772025577647),(909,73148498426729119146459270),(910,102816082608270),(911,932346290217803914),(913,9187564043226247192749),(914,1414180314733232157),(916,40213568967689717743704510118698877075),(917,113643749955256794736951321),(920,38689869393186286123597850),(921,12765664862997775466522),(922,132503030800430),(923,9187577559523358728417),(924,828762946549137454),(925,316947410474810426097557692478),(926,96718788228421268221132829),(943,8892389088408227872910),(948,1558330689396105298),(956,12617964804669589348377),(969,819733752497750062),(970,7505090787060779112545627602010162),(971,93469629595694),(972,777497074875149279111913291823),(973,15827788350986566361114),(974,7084369463005371957271),(975,8634112177563386011744),(976,1044962122311065646),(977,1058448727910498350),(978,132503232192558),(982,599232500292505204447992463560),(991,576496490592534576),(1006,103367400792108542871592982),(1014,13577312603837364183087),(1020,792349332072929274772731707448),(1021,70730204160225930346872967),(1022,1089973376687325319),(1027,6937153602761000305435512970862614),(1039,8560329705974331482318),(1043,9150512907648506642489),(1044,105564794134577),(1045,100949475365906288218857546),(1046,14832836817),(1047,316949224232465717916732997680),(1048,118761685925959),(1049,1932092074401251350),(1050,4722875425365827190831),(1051,9150621011629736509529),(1052,4722888963653842223154),(1053,38689611206323248063561770),(1054,9150666047626010296409),(1056,3449209),(1057,3088705),(1058,7018293144695921571928420030791706),(1059,91282533294834617466273806),(1060,522479686363103292),(1062,1085494518957400233),(1063,1058442681200779430),(1064,12765583798203610259485),(1065,131954281717937),(1066,33853797224871843798065196),(1067,886434588447054839993682411584),(1068,986404880519880904),(1069,932338592495231022),(1070,1837521980254511180),(1071,846824135148410040490903928854),(1072,1020135437826175646525613916185),(1073,316947410253449496662817054742),(1074,53331683164189),(1075,12282380345),(1076,9150666051479267770566),(1077,127008023109774),(1078,4722911481653724151870),(1079,4722875446807511941168),(1081,614091105900292554434501009580),(1082,1058448728514674830),(1084,1441214007528063023),(1085,8855419025868775497821),(1086,8855013673312862060592),(1087,28724166703),(1088,8486322025257252274310),(1089,594278926599015239825683587153),(1090,4722803382066648432669),(1091,11142315338119512449038),(1092,1008911880117026877),(1094,36271648864106050285371436),(1095,6789226075725338370219),(1096,36573880323514957748928556),(1097,136905506611381),(1098,132506722082992),(1099,8892366588004559020166),(1100,2629947),(1101,113812004266118),(1102,1121523864993988761),(1105,11806492703664571375664),(1106,3514721),(1108,103916399558813),(1110,3383643),(1112,117657945514073),(1113,3416379),(1116,1040449725382910154),(1118,981863339888590894),(1120,3481903),(1121,8264798949191549976654),(1122,113809252540550),(1123,13355924648408021327914),(1126,14698111110),(1128,3449175),(1131,127005875388591),(1132,9150593984536427307062),(1134,3416445),(1135,1121530462063755417),(1137,9150593972441799458873),(1140,113811266068650),(1141,213310893555784),(1144,842267148361449518),(1145,120411020517523),(1147,12550627462),(1148,11745312907),(1149,12550791307),(1150,864771402401169472),(1151,8043645160598039691326),(1152,13892968602),(1154,1085473625686343855),(1155,118209782366271),(1156,3383631),(1159,16644833409),(1160,1085494517078286505),(1161,1523775),(1162,1040432130981970062),(1163,8929260079443331440723),(1166,864793938631483456),(1168,1053928081825734717),(1170,1058451471387484224),(1171,13208413754460270542886),(1174,118761685950611),(1178,102816686727315),(1180,8855446081008020537486),(1181,3481969),(1182,9150548933144977547322),(1183,123159933321309),(1185,127007553347719),(1187,70730204160225930346872970),(1188,1085496168627437740),(1189,8892384587557446713513),(1191,74962293200719305290121384),(1192,864792845160399020),(1194,113809252540554),(1196,8486484158686758821927),(1200,101716906614955),(1202,98967926169768),(1204,1035925232752582790),(1205,101716906614956),(1207,1918659564040838266886),(1210,91277847263391892178780174),(1214,1666398390298755122),(1217,1441218405574623285),(1218,1116976274834137143),(1222,8892199940523017183388),(1224,132505379938511),(1225,1085496166949920910),(1226,13208332681418425950255),(1228,1117015859333111863),(1229,1058466322848465038),(1230,96718788480624496822640688),(1232,1121528813870399654),(1235,3481963),(1236,103915594293390),(1239,1914089222441812010),(1242,38689574245281106435366974),(1243,13892706350),(1244,1843224),(1245,1085491220020134095),(1249,131953072807985),(1250,1711429987989159996),(1251,12349530163),(1253,13892796551),(1254,119857237205085),(1256,1035946125889749135),(1257,1035946125889749126),(1258,136903627759817),(1260,1013428127551553739),(1261,1657386792460615728),(1264,864776894657568827),(1267,114363102478511),(1268,936862535503896711),(1271,134704738697416),(1273,118211594543239),(1274,136904298930380),(1275,1116998273120706712),(1276,7084387452663326171179),(1279,1121529363693240532),(1280,123709890977992),(1282,9187577558973267247304),(1284,129204361674891),(1286,113813011087535),(1289,1035928531555958918),(1291,132506252378321),(1293,133603213631654),(1297,37222805957337297256416767353769615374),(1299,11745247375),(1300,1058466322915647686),(1301,9187577545776375971992),(1302,134706416476340),(1303,101167352160403),(1307,1008927826593300680),(1308,436899197137535038),(1309,127007620407462),(1310,136904298914002),(1311,12550520966),(1312,1441187619047669789),(1315,130307833176236),(1316,1121528813870252208),(1317,255044967790932805512935759894),(1318,132505110650929),(1322,131954280636463),(1323,127008023134415),(1324,1558298803491651610),(1325,114363102093451),(1326,38689205310399632647012378),(1327,136902151184556),(1336,114363102478471),(1338,1085491219147604103),(1340,8486466158589753508040),(1342,1121520017039089872),(1343,29319808793404828972982298),(1344,130307229155533),(1345,9150566928848098377817),(1346,13208413754460270772294),(1347,100617193595046),(1348,833264349233897640),(1350,1121523315976364201),(1351,1121515066015031413),(1352,8560329705974331457736),(1353,1040455772629491847),(1354,1121530463808970968),(1358,316941969902780279295553617942),(1359,1121530461929537689),(1362,1121528814205984976),(1363,968376736504209471),(1364,36574286084320138648584217),(1369,8634058125577939419334),(1371,224854490456104),(1372,102814740267142),(1374,9187573055923462799573),(1377,1053937981860438159),(1381,981886983818403975),(1382,133603012305043),(1383,133602945056915),(1384,12281389107),(1389,7895909108658951888924),(1393,4746653365566915461945481910894726),(1394,1666466560019808338),(1395,7707632597100673135379230344486984),(1397,1085473625686343726),(1402,13577312603838975057999),(1403,75264524642109967228846280),(1404,14497275987),(1405,4746653365566915461932287771361414),(1409,132506990485680),(1411,13892796555),(1414,198465338834984),(1416,96768432914478),(1417,9150548930945954291766),(1418,927837191085834374),(1420,127008090284167),(1422,101167351947411),(1425,1842038772410589241),(1430,1666466566462398514),(1434,106115557187752),(1436,8560329705972183711912),(1437,1089973376687325330),(1438,1089998115900416135),(1439,136904701567177),(1440,136901546647641),(1441,136905572950073),(1443,136905574121529),(1444,9187564032779745624237),(1445,136903762043084),(1446,1121523315976560841),(1449,9187568552323835470040),(1450,1121529364297220297),(1454,175926223003696),(1455,100616454479923),(1456,316947410622438421332469669935),(1459,102816619479187),(1460,134706416484541),(1462,864788446912536744),(1464,75264561576132710451806408),(1465,842273747645841542),(1467,842273747646120104),(1472,1085496168560664777),(1473,1121530462130856089),(1478,1044962122311327951),(1480,32039633637626512138633243),(1481,1121523865060548665),(1483,1842034374364004401),(1484,1612398074985767010),(1485,819750800968704143),(1488,133605160050835),(1489,1085496168627699915),(1490,9187564043225576104141),(1491,1058460275534569670),(1492,9187564044874642219212),(1494,1085495067505270953),(1497,133606837706953),(1501,1040455772629557383),(1502,1044962121035997319),(1503,1089990971155439762),(1504,127008090284239),(1507,134702590951592),(1508,1121530463137489065),(1510,12618090910408166268950),(1511,12618090910408166268998),(1512,36574249190831991229481016),(1514,134705007132872),(1516,8892375600151817486536),(1517,1121528813870399686),(1518,1121523865061171369),(1519,106115220611121),(1522,131953543487662),(1525,14020966698481915248693),(1526,1747432393037717551),(1527,11806492703664504217625),(1528,1819489987075645487),(1530,1085463729074946190),(1532,9187564045425740357849),(1534,6899911046515666509959),(1535,1121528813467541680),(1536,100617260753031),(1537,1049465169229701254),(1538,1121529363692978356),(1540,11585037213481465929757),(1544,1085481323207401670),(1547,1008921229322182856),(1549,576949579437753854169768378502),(1550,8523413684433464967302),(1551,8486321992267675230262),(1552,130304208887976),(1554,73148646153818941439819930),(1555,14020102020550418202669),(1557,50179614501320403205255507223513284614),(1558,127005942538415),(1559,9150666050929376960608),(1560,118211795869831),(1561,1630427866859126826),(1562,1040455773166624934),(1563,69823804979453883109982342),(1564,9187347846252192981163),(1567,11437499272096421175334),(1568,1085473625619234989),(1571,7896044216647773003834),(1572,73148498426729119146459279),(1573,127008760782983),(1575,12482781245),(1577,11142617080943813640206),(1579,1035947225669755014),(1582,1585329197751697487),(1585,12215238719),(1590,1657386792527921232),(1592,101167351849095),(1594,8265123232005697019962),(1595,851283145722814630),(1596,12550561934),(1599,118211594363033),(1602,136903225057464),(1604,1053944579802652841),(1606,11745312914),(1607,6862977020473640075402),(1608,12886392895),(1610,102815948431406),(1613,10402971711),(1615,1008891537675518010),(1616,56221692228169096970223754),(1617,12322906976431257542726),(1618,8966153565948462915718),(1620,9187519004480523329721),(1623,12886327359),(1624,842269348727054478),(1625,12885418031),(1627,1121530463204679852),(1628,981890284097585215),(1629,13355925639),(1630,12885418039),(1631,128648968003659),(1636,1040455770549117063),(1640,1062978720112394410),(1641,12765583798204147130397),(1643,1121528814071316649),(1644,12685074613),(1645,1085496168560730313),(1646,1121528814205984944),(1648,12765628834750780792858),(1651,13355929156955920621615),(1652,1121523315976298665),(1653,4746653366473757432139193024839814),(1655,133047014580307),(1656,118761685573767),(1658,8634085150470546735193),(1659,1008923974476701785),(1663,8671010152272834715817),(1664,7896134288640320413774),(1665,1117015867252736089),(1668,8634058125027579388042),(1669,38688983890914605919617038),(1670,134706416558269),(1673,1261583),(1675,13208386729564038815782),(1676,74960522106096258035064984),(1677,128106460790951),(1678,1794111),(1679,13208337187767973437478),(1681,11476779147),(1683,126456051392551),(1686,990912328102002771),(1687,8486484121854260568154),(1688,8265123242997524987979),(1689,8265082709507608797327),(1691,9150620988537844391975),(1695,93694038682141518159069203),(1699,96722699510146236577939504),(1701,8634040080387332194393),(1703,224306882388040),(1704,932341891634380939),(1705,8523413693231168536719),(1706,824255500577259655),(1707,932345739992227975),(1708,842273746773426310),(1709,8892389113150192607367),(1710,1121530463808970936),(1713,3579087224650907090984),(1714,1121529912375124149),(1715,11806713414681264357435),(1716,1085473625216540847),(1721,8486484144393913065499),(1722,123709823778905),(1723,1085495068646301872),(1724,29319882544347378251866159),(1727,936862535235256395),(1732,13651135613328006242354),(1733,1117012562409168989),(1734,119853277708350),(1736,96768164479022),(1737,14630527069),(1738,96768433111086),(1739,29319735037954830299922472),(1740,927827290380312637),(1741,1121528813870096557),(1742,10469515325),(1743,932341341542989959),(1744,136345952133207),(1746,10469777501),(1748,131955220553809),(1751,100065759207481),(1752,8486466127797655748697),(1754,83568722632727),(1755,83569393999959),(1756,1040432130646196270),(1758,136343804387383),(1761,136351656190009),(1762,96723215973956399202287676),(1764,127005942538409),(1765,12282282041),(1767,1121528813870317752),(1768,792354166447780901173894512687),(1770,9187564034979037544632),(1773,133602945179801),(1776,1080992567254687822),(1778,109411734719758510718410799),(1780,1085496168627544240),(1781,1053962166686457949),(1784,108203104088588605979025455),(1785,9150639005135377129515),(1789,8855491099955487432747),(1791,9150422813660022513722),(1795,927827291655610446),(1796,1080949679992873053),(1799,8486186877131357364311),(1802,1532018),(1803,8486470663288825249975),(1806,9150287705671201431641),(1808,9150666051479267893455),(1821,1085496168560468137),(1822,596757829619378413292138127536),(1829,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa1bec61506f9 0x184c1d7460f8c0a 0x187e006873c875f 0x11aa0c5c2cb0315) (w 0x292c03b446b8c0a 0x16d600685b48cfb 0x107a340c37f0e19 0x34377468f80fe)) (q (w 0x1ade0328afa8d4b 0x18f2300c6070c01 0x181432046078c12 0x18ae30a862a8c7b) (w 0x1a2a176c60d05d9 0xb2c6e246158c2a 0xca60df83288c83 0x192a345c2cb1ba1))) (q (q (w 0x8b452b46178c2e 0x4160068104845b 0xb7a165c2cb0d5d 0x9216fc2d306fe) (w 0x183423240258b86 0x5f6168817c88cb 0x1bfa01fc0f9007d 0x1814436460d8c26)) (q (w 0x182e30586a48c0b 0x8b2309c6130c8d 0x144c318422d8616 0x192e6d087508c8f) (w 0x1a960d288e90e85 0x1d0a357c1a710a9 0xa9461346db9222 0x1bbe0568786854b)))) (q (q (q (w 0x1a1a37fccbf0839 0x42c3a144b5896a 0x1a1e47c87428217 0x5de0fb81770815) (w 0x4da323cd9b0c8d 0x152209bc7510c12 0x156c0a98583182e 0xe0460280fb0a3a)) (q (w 0x179426e826d0066 0x1d0c0fb81c1185a 0x1376205825f026e 0x2416381ed1849) (w 0x24144d481e28ab7 0x4dc3a180df131a 0x7dc205825f02ee 0xf040f7855a83c7))) (q (q (w 0x6042c18b03182e 0x8ac6b480fb09ba 0x78c63880d900b2 0x70448280df131a) (w 0xe040bb81370e86 0x102c0fb825f0066 0x1e7c27c403381ce 0x111209bc80b1022)) (q (w 0x12b43a841779b4a 0x1c1c2ca89168303 0xd0c3a741e39072 0x10bc244876a83df) (w 0x16ca0fbc3fb082a 0x9343e6425f87aa 0x4bc1c243d58ec6 0x904236411b8236))))) (q (q (q (q (w 0x1d240b7874e8817 0x3ea236cda90e8e 0x4bc54344dd84aa 0x11b6236875089f3) (w 0x1fbc40986131049 0x165611e80748ab7 0xd1a386c4890fc5 0x2dc077434786c6)) (q (w 0x1c8617b84e88e1f 0x2fe400b8bd509a1 0x144c1dd82e70e6e 0x10044168bd8802f) (w 0x1f6c1d687ce85cf 0x1cde1d687c88e57 0xfa2114c1bf0451 0xd941a443e98ab2))) (q (q (w 0xfec1d58d4e8693 0xbc0a6436587fa 0x20a0a6c2830502 0x2544b740838642) (w 0x126a39ec23f012e 0x175c2d4449b8cd2 0x22c5d081ed159a 0x7b41f180ed09b6)) (q (w 0xb9c5a9408b9742 0xdfc43e40ed8a26 0x267441042e789fa 0x1d321f1c7d90f6a) (w 0x34c67045a98842 0x1f2e1a1838c8baf 0x208e17e84d51509 0x1f3a416c54d18d9)))) (q (q (q (w 0x77a41fc781053e 0x21820efc37f01a6 0x51c2d3484b886a 0x1dac11d87d290c3) (w 0x2024193876a90db 0xc9e1bf87f10fa6 0x9343bd80330efd 0xa7c2d348718482)) (q (w 0x146524877815a 0x222e4e6844490fb 0x2922438c8710eb9 0x23ac3ad80730cde) (w 0xeac21c84410d86 0x111423a83a5074e 0x52a039c73f0996 0x2ac05481690312))) (q (q (w 0x338429b89db0022 0x22b4375893b1946 0x317436486cf1212 0xe043ab85190a9a) (w 0x52e1a18751092e 0x2a409384d507a5 0x1b843248ce10dca 0x10e421784410d86)) (q (w 0x11f41d383ab070e 0x132c2228a3908ea 0x52c2b380730ea6 0x1d4424b860904f6) (w 0x2d52039c73f0686 0x20c41c841698b12 0x109421786ad0e9a 0x1d1c039844508ea)))))) (q (q (q (q (q (w 0x18242068851078e 0x1cfc1a18751092e 0x1ce3a8860901a6 0x1b240a589090f95) (w 0x1d5c28c8c5d056a 0x34e3a884970702 0x15a039c0e300e5 0xe3465180110c3a)) (q (w 0x2ac05486c91212 0x461a18a7f082a 0x17d402bc58b1c29 0x1bac46e840d0a66) (w 0xd0c36486cb115a 0x1d3401b89048153 0xff4114842f166a 0x160c2a580a90b66))) (q (q (w 0x38c39f8011074a 0xb4463187470382 0xcc3a28073001a 0x34c3a884970c12) (w 0x15e02b86ba8023 0x1882008c0e70021 0x8d411c8bed027e 0x514029817c80e7)) (q (w 0x25604a8d3e8153 0x2ae1b1836b0a65 0x34e66e837b1491 0x1a5a09fc2f308b5) (w 0x14c42d08683042e 0x52e1508147015e 0x1f120c4c60909ad 0x1ed215ac7c709aa)))) (q (q (q (w 0x10b42564363983e 0x220400f87fa86d7 0x128a1c3c0650346 0x6543a1438d828e) (w 0xeae52d8b06832b 0x231c01782ff0d21 0x2ac18d83cf0796 0x26d426a8ce10722)) (q (w 0x269c35583430f96 0x2ae23a86c308fa 0x2ea217fc4ff1be1 0xf2e24f849d0bd6) (w 0x1d221e7c265045d 0x13f45cc43d38066 0x127606589ca88b7 0x203c406879f0d75))) (q (q (w 0x135e4f4822e893f 0x172229bc2ad0f11 0xccc559458b8bd2 0x149e29382ef060e) (w 0xeec28e867b1375 0x12742ec85ed0a4e 0xd7a28ec58b0272 0x29d417785b38bda)) (q (w 0xc28e85250a52 0x147609c858b093a 0xbbc18385b31821 0x6943df45258006) (w 0x160c2ae835e8b67 0x1d321afc00314e2 0x11d4452875103ee 0x15761d2838100ee))))) (q (q (q (q (w 0x17b407d85b306be 0x1494294826504b2 0xf4c019837f00ee 0x4e41198381093a) (w 0x149a28ec51d0b16 0x4e424e851d0bda 0x17b41d141398b16 0xe8e0018255045e)) (q (w 0xc1c19985ed1565 0xc1e1d1852305de 0x44c00f837105a9 0xb5611785ed18e2) (w 0x60fd806f0001 0x1be3a78d890eb5 0x7ee23987070eb2 0x4ec01043338e9a))) (q (q (w 0x18416785290266 0x4e42c5830705aa 0x10ec3c24021893a 0x1dc0fd413b8e66) (w 0x89c0e8874d0702 0xc1c16a8021003e 0x162c24e803306fe 0x1efa010c1390bd2)) (q (w 0xcc1bf807714aa 0x4e6119838107a6 0x367c0d0814f0a5d 0x4e43a180630226) (w 0x78c23941398066 0x1d4c19a875483c7 0x11cc383874d0e9e 0x162c019837f00ee)))) (q (q (q (w 0x17a43ac8381093a 0x4e62f68139138e 0x4e41dd83a50301 0xe04019837f00ee) (w 0x1d3409c83bb0c96 0x3014132855c83f7 0xdfc1dd81fb0792 0x8424e85e90066)) (q (w 0xdfc19941fb8272 0x7442f480770066 0x71c12a812f044e 0x16142be817f12a2) (w 0x1274019838103f6 0x89a010c1390042 0xdfc3df823316ee 0xe041e980770066))) (q (q (w 0x6fc0d28d9f029e 0x8403181130342 0x270c3df40218272 0x89a0fdc2330273) (w 0x9564b28b7704ae 0x44c00180211941 0x4d417d425780c6 0x684001800504ae)) (q (w 0xbea09ac0630226 0xc09a8259000a 0x177c20482f4826b 0xdc422f80a5190a) (w 0x6c09a8265078a 0x6400f810f0232 0x16044074019879e 0xdfc09c40a58f86))))))) (q (q (q (q (q (q (w 0x1d1a087c2330066 0xa8414142578042 0x272c11580a703a2 0xdfc238862f07a6) (w 0x95c1c080770066 0x1dc09a83d3021e 0x144c5de410f8702 0xb5635c841284af)) (q (w 0xb9a183c2570ead 0x1d0c52a8a29074a 0x95c1c0807700c6 0x2ef4187899b0066) (w 0xb9e5dd85e709be 0x46458c822d0cad 0xabc119862a845b 0xf4c0d78bbd09fa))) (q (q (w 0xb9c11681350e86 0x8b61c0807704ae 0xc1c11683a51285 0x95e0028666845b) (w 0x272a157c44d0d45 0x776002800303ba 0x100c4f381fb09ad 0xcc1bf838100ee)) (q (w 0x8b433484cf07a6 0x8b6157802103ba 0xb9e0d28d551385 0x1dc1738c4f06f1) (w 0xf4c019837f0702 0xb9e157802100c2 0x8b417383cb1375 0x8b6157802103ba)))) (q (q (q (w 0xb9e538847f1395 0x179407d85b306bd 0x1ff4119825904c6 0x1841d0801f0cea) (w 0x841e9803306fe 0xb9e173838100ee 0xb9c183c0610c99 0xed45a586a285cf)) (q (w 0x22c43a8430f85ce 0xe9418780190302 0xdfc1c0807705ce 0x111200cc22d0066) (w 0xe0403b83df1b26 0x10944f9803306fe 0x60600c810f0d46 0x135c0c088590cad))) (q (q (w 0x1a8c2288c31074a 0x1dc2568019021e 0x1094019837f0702 0x7ec00c810f0d46) (w 0xcc1bf838100ee 0x24e2087c019030a 0x18c09a86a3061a 0x11c200cc019045a)) (q (w 0xcc1bf838100ee 0x8b4087875080c7 0x661e980190e86 0x1d0a087c0030a89) (w 0x33dc55441359aae 0xc02e83548303 0x53c0dd819c80bb 0x15ac305419d8226))))) (q (q (q (q (w 0x14520fdc2510996 0x6bc1698cb3105e 0x21c4307875c845b 0xe9453e851885a7) (w 0x30dc5cd864c85cf 0x2eb42f1430d986a 0x383c405430f8a3e 0x7438e8b3c8667)) (q (w 0xd5608a87190df6 0xe041aa80371859 0x17b42f484df00ee 0xd14059435f9226) (w 0x195452e808f0122 0x32ba047c3cd0d6a 0x2a22048cc9106be 0x2ce17d823109f2))) (q (q (w 0x3ea17dc0bb11f1 0x1c4412c8199017e 0x7a449a8b671a06 0x20343f988111446) (w 0x2fe02f80510012 0x1cfc047c42f011d 0x1dc2ff800d0eb2 0x2a9c067874d0912)) (q (w 0x2fc48985e901ba 0x17a406d80e10bda 0xbec55380770702 0x244c05d80dd08ce) (w 0x23c2f48818817f 0x17fc006880b0912 0x38404887f500ee 0x2a9c05f80dd0ede)))) (q (q (q (w 0x24406789131922 0x2460488752811f 0x33bc05fcd130b39 0xbf424885e90686) (w 0x17b43aa80770122 0xbee553874c819f 0x1dc41e68343017d 0x1d721a2c0770eea)) (q (w 0x49a1a2c3450922 0x1b9c37686df06da 0xe4434a86a70d52 0x8c0288433086a) (w 0x123424784d501b6 0xd0c17e83cd017e 0x33c3c5878f00ee 0x23c03b82fd068a))) (q (q (w 0x39404885ed0bd2 0x1c14077402385f6 0x23da011c08f0046 0x8c149808f9802) (w 0x2ca011c9131922 0x8c65740918326 0x2ce0198c628047 0x1d5205fc5ed1225)) (q (w 0x8c05f80770022 0x4601180df0e82 0xcc45ed83970781 0x1a145fa85e909be) (w 0x9da011c0f5029e 0xdec2af802301c6 0xcc2bf85851292 0x2fe008825e8047)))))) (q (q (q (q (q (w 0x17342d685e91021 0x204c4cc83bf1082 0x4448780bf0f62 0x38c01184fd0066) (w 0x1a1461c8904817f 0x2fc66b8513166a 0x1f92011c0230066 0x132a05fc80d0bae)) (q (w 0x20a067c6090912 0x181c43282dd0c7e 0x8a093c49708ea 0x64c4a440238382) (w 0xa4e126807484bf 0x199217dc3ad10c9 0x103c1c7434581ea 0x207a1afc613075a))) (q (q (w 0x235a1b8c6b10a26 0x80416e437f8406 0x8065cb8ab71092 0x15921d1c5130c89) (w 0x13c42a4817f0af2 0x13ca0bfca0d13ce 0xf165248513072e 0x144c5248d77103d)) (q (w 0xaf66cd82bc8797 0x221a1efc0ad0efd 0x65c3a1440394aa 0x103e008876a8813) (w 0x1b142c1868d1acd 0x126405683ff0a96 0x2122219c2a10922 0x34644a444678b5a)))) (q (q (q (w 0x11fe01981c11bd2 0x328a247c1a51aed 0x72c03a449d89ee 0x13541b641cb8542) (w 0x121424388ea86db 0x30fc0c38280890b 0x21ec260448783b2 0x2022260c7b7100a)) (q (w 0x10641e6876b086a 0x27341fe4417882e 0x1db4049885e899f 0x13c64e880da89af) (w 0x35fa123c33b048d 0x167c20f433b85ee 0x13e61dd839e89ef 0xbd228ac5e70eb1))) (q (q (w 0x14766b2866116aa 0x10942268bcd0e99 0x26d42f984c48a47 0x4423e89a70a66) (w 0x1d62292c2470686 0x119c3ed452790fa 0x8a43a144678fb2 0x14be123886e8a53)) (q (w 0x532299c8570fb5 0x151609481d9046a 0x7222a4c1bb109d 0x16240f941c9830a) (w 0x7960f2875883e7 0x1d622aec5bb0eb1 0x162426f455f8bca 0x15962d1875889bf))))) (q (q (q (q (w 0xb822b5c5990eb1 0x91c16d42e1848e 0xfae2c483ea85b7 0xff21fdc24707f5) (w 0x91c2e743fd848e 0x162e12385d08af3 0x17322ccc2470b95 0xf5c3ac459d848e)) (q (w 0xf761ee875887af 0x15ca1f2c58907c9 0x91c2fd4573848e 0x15c612385708b3f) (w 0x10522d1c2470bed 0x91c2fc4415848e 0x17262c485f08b77 0x1d620f5c1eb0eb1))) (q (q (w 0x7b43ac45b98b72 0x15d6123857483db 0x27fa2e5c2471145 0x91c22245cd8b12) (w 0x11a61238468888b 0x2a722e7ca1b0eb1 0x2af43ac45d1848e 0x2be12380ae8baf)) (q (w 0x11c2286c2470a19 0x91c1df4471848e 0x11ce1238472877f 0x11f223ac24708e9) (w 0x91c4da447d848e 0x179e56687588bcb 0x1262249c2470925 0x162459e4499848e)))) (q (q (q (w 0xcc62c483308bd3 0x1aa2f8c2470e75 0x91c184406b848e 0x17ce1238bee8613) (w 0xbaa2facbb30eb1 0x162438d42eb848e 0x17e62c48b3a8bef 0x2dc2256c2470959)) (q (w 0x16245b445fb8b12 0x18262c48c488bff 0x130a30ec5891a19 0x91c26244c3848e) (w 0x131e12384c6898b 0x146a265c2470995 0x91c284451b8b12 0x18ae1238d0a8a13))) (q (q (w 0x14c2290c2470a41 0x91c1bc4531848e 0x19162c486f486f3 0x16822cdc2470b35) (w 0x376c3ac45a1848e 0x169612385a48c93 0x169a325c24715cd 0x91c25845a7848e)) (q (w 0x19561238b608963 0x17f22d7c2470b5d 0x91c0fc45fd848e 0x15562c4855483f3) (w 0x18b2301c5890c05 0x91c31a462d848e 0x7fe12381fe8c6b 0x9a103c589040d)))))))) (q (q (q (q (q (q (q (w 0x91c0824027848e 0x12fe2c484be820b 0x195a172c58905c9 0x162415d46578b12) (w 0xee123803a8577 0xdca0bec24702f9 0x91c1f04373848e 0xe662c4839887c3)) (q (w 0x83a136c58904d9 0x162401f420f8b12 0x19961238730807f 0xb2a333c2470f7d) (w 0x16243d642cb848e 0x19ee2c487288ceb 0xa1a353c5891459 0x91c30f4287848e))) (q (q (w 0x190612386408c3f 0x20ea354c24710c5 0x91c0e246b5848e 0x1976123865c838b) (w 0x30120fbc24703ed 0x16243ca46c58b12 0x1b9e2c48bbe8dcb 0x4de1238589026d)) (q (w 0x20e20bbc24702ed 0x91c34546eb848e 0xa9612382a48d17 0x222a37ac8930eb1) (w 0x16240ef4705848e 0x1c1e123887683bf 0x1bf216ec24705b9 0x91c20546fd848e)))) (q (q (q (w 0xd9612383648817 0xf8a045c08b0eb1 0x91c05443e3848e 0x16ce12385b28153) (w 0x2182076c58901d9 0x91c05f4711848e 0x1c661238834817f 0x2aa09cc2470271)) (q (w 0x91c0fd40ab848e 0x8b6123822c83f7 0x78e2c4824703c5 0xd5212bc58904ad) (w 0x91c0a543558b12 0x49e12381268297 0x221238dcacf0eb1 0x91c1004729848e))) (q (q (w 0x5fe2c4817e8403 0x10ca1b5c24706d5 0x91c24e4433848e 0x72e12381ca893b) (w 0x135a123c247099d 0x20a462944cf8b12 0x16266e1874889af 0x201440181470315)) (q (w 0x115427b47318f82 0xb6613288df05b2 0x13de0e086471209 0x11f43e189a700ad) (w 0x34c424c86010bca 0x203c3f2880d06b2 0x132202bc7ff0022 0x1266002871d003e))))) (q (q (q (q (w 0xfaa264c0111971 0x443ff409b8136 0x126602f849887d7 0x3382137c26f1025) (w 0xfac301460182e2 0x37a40998c768c07 0x191e2f681c1166a 0x34ca39dc0f51295)) (q (w 0x11fc1bd819f0662 0x38c07385850afe 0x70432389050e76 0x53c19c419f8bda) (w 0x704019851314be 0x24fc01183728aff 0x38540cf857f0bde 0x38c3238905006e))) (q (q (w 0x8e2f680df01ce 0x127a0cfc0110f5d 0x15c3c343739a62 0x276a02bc93f0996) (w 0x44402835117be 0x2374367893b006e 0x15c1f584150d96 0x37c2f7893f0bda)) (q (w 0xd4601180e70a32 0xd44323c0111005 0x37c2f685ef00ae 0x8e01180e70a32) (w 0x8a02bc0af0e4d 0x1e6c23a40239202 0x2ae21a8c0110922 0x8c365c0c30932)))) (q (q (q (w 0x1b3e24c80088047 0x16723acc5ed0ea9 0x1f2c402476f8b5a 0x1dd628c84bd0fd6) (w 0x1f4c402841b0f09 0xe4417383430906 0xbdc06d80510952 0x8ec16e42e78842)) (q (w 0x32f43e78d990837 0x384226873f05ce 0x36c028877501ca 0x1ab405787270bde) (w 0x1492173ccbd08ea 0x363429687ff0f3e 0x1084212844d0e96 0x144c27883f3078e))) (q (q (w 0x38542f78cbd05ce 0x1c543b742e789fa 0x1d6c11e83f3815e 0x32f424c84fd05ce) (w 0x1b2c3a48e151202 0x24043a542e78046 0xd0c40244f18d96 0xe942b683910b0a)) (q (w 0x14421084a905ee 0x118a254c1a501b6 0x143c35684a9084a 0x32f427883f308ea) (w 0x1b2c3a48e150bde 0x1ffa1f9c2e70046 0x225428c87cb095a 0x1ab4212844d1696)))))) (q (q (q (q (q (w 0x1732254ccbd08ea 0x1d2a278c41f07b2 0x13c433381a50952 0x240465e83f30eb6) (w 0x38542f780db00a2 0xb9c01186cb0e92 0x21b4363876c87e7 0x13c444e8425089a)) (q (w 0x8cc11e823b0eb6 0x38543a482e707e6 0x1d640118cbd0bde 0xa6416e40238d9e) (w 0x2d9c1198199052e 0x24d41e98aa703d2 0x8c00480db0e8a 0x8e47d86cb0932))) (q (q (w 0x124415385210509 0x2e447c42e7815a 0x6940d686d487e7 0x199a0d6c44b07fa) (w 0x10401c409d813a 0x112e5a58a948073 0x126623e84d5135d 0x12a603b87e70fd2)) (q (w 0x269c35a8d2f0a69 0x10447c44f188fa 0x1504020c16302be 0x4437b452182f2) (w 0x232008c023120e 0x37c0718905041a 0x8c400484c90102 0x2b0c01e819900be)))) (q (q (q (w 0xbcc00883e501b6 0xa3414885630ac2 0x152c2788521052a 0x460bc8541027a) (w 0x7042298c031291 0x102046c0030066 0x5e42a080110bde 0x152c09e85410952)) (q (w 0x109433a841e8023 0x106023880d0d8e 0x9342ce40479006 0x203407588910e7e) (w 0x28424682ab0552 0x16b430285a30912 0xcc3ec80471042 0x210440188150a96))) (q (q (w 0x191c0578727077e 0x109420540478bde 0x2034075873f09a2 0x16b430284890142) (w 0xa462f788030c8e 0x1ed414880411041 0x191c523854b008e 0xbbc00885ef1006)) (q (w 0x158c1bd836105e6 0x2082020c54102f2 0x37ac2168189151e 0x10945408cf5101a) (w 0x200c02087f70be2 0x5e42f785630c8e 0x20542a5813d0952 0x4629085410022))))) (q (q (q (q (w 0xe8a020c08701ad 0x13d2023c9a10326 0x15dc27a408784be 0x1ad43e041898dba) (w 0x1ad43d541938f7a 0xa4601e8d2284bf 0x31e4154c1990df5 0x15dc66480090046)) (q (w 0x4426f8161010e 0x150414881630ac2 0x1ad4404401182f2 0x12360c987c68523) (w 0x1f643e780f10efd 0x12a635a878081e3 0xb22278c4910142 0x13c42cf872f0d1a))) (q (q (w 0xe424680f1189e 0x30841058a47041a 0x58c0af89131912 0x4470a851502f2) (w 0x3c62a5813d0a82 0x12e625c86330819 0x1c9c0ff84a90f15 0xb341e384b9115a)) (q (w 0x11fc278845309da 0x3c404681c104ce 0x158409e854b091a 0xbcc2e085151226) (w 0x83401c82030ac6 0x30841058163148e 0x15040bc815f1912 0x253a078c0111c2a)))) (q (q (q (w 0xcc46b87d30b66 0x3c410189130ac2 0x5e40af8c891842 0x4428a8e150a82) (w 0x394073827284cf 0x2bc393859f127e 0x1f043c282a704ce 0x82c106803901e2)) (q (w 0x57c2a58c891842 0x5e42a08163148e 0x4470a85151226 0x253c0f2888e8073) (w 0x58c1718c2d1842 0x15042b08e1502be 0x69443940f182f2 0x2343e98697041b))) (q (q (w 0x10942d442678f82 0x346c36c858b0da6 0x21c0c484d909fa 0x14d4269826709c2) (w 0x11f43418715134e 0x4f42a58803015e 0xd842b0815f02c6 0x244c2a081790ac6)) (q (w 0xe40788e150a2a 0x97c3da40878022 0x7441f382cc8313 0x16ac2128189043a) (w 0x11c42ce858b0ce2 0x1c70a85151226 0x114c07e8d1b09da 0x4f42a584fd0aee))))))) (q (q (q (q (q (q (w 0x38540b1856102be 0x15040bc856305e6 0x21c008803901e2 0x1a5c3e740398e2a) (w 0x244c2468d470d6a 0x25240d281c104bf 0x4f42a586830072 0x158470a815f0a2a)) (q (w 0x21c00881790a82 0x4470a8913015e 0x1a34106825e8073 0x21c01c808d08e2) (w 0x57c0b1813d0a96 0x244c0bc85410ac2 0xe60088e150a2a 0x21e41386b50fb1))) (q (q (w 0x5960c986b502c9 0x5943e380a10971 0x84c15c82cd078e 0x300c61084ed1ad2) (w 0x152c2298949068a 0xc2b0815f027a 0xa640bc854102c6 0x11d436184710c5e)) (q (w 0x4470a85151226 0x8f404389050382 0x57c09e854b0312 0x244c2a081790ac2) (w 0xe411980f11c2a 0x38c3b540878022 0x1ebc11e82410fa6 0xe411980f1010e)))) (q (q (q (w 0x208201cc0110a2a 0x152c01c87ef0522 0x14544898541027a 0x1a0a01cc0111c2a) (w 0x694119825f015e 0x144c1d18d5d196e 0x57c1148c210aba 0x158401c856306f6)) (q (w 0x385428a891302f2 0x152c09e85410022 0x15dc5a3825e810f 0x11c436e868d034a) (w 0x152c043808d023e 0x244c0b18003027a 0x8a461086f50aba 0x158c1bd8e1502be))) (q (q (w 0x14540bc85610072 0xb6a043c5410022 0xa840d28577168e 0x23408f87d30dba) (w 0x269c29a84d3008e 0x1f04238847d0d1a 0x157437a80871006 0x244c01c82291842)) (q (w 0x158c2b0800306f6 0x385428a816302be 0x150409e854b0022 0x1940b0401182f2) (w 0xed41ba8045073e 0x440bc85410ac6 0x1e2c26187888023 0x1f1c26187c48073))))) (q (q (q (q (w 0x5e40088560810f 0x334c3c840118a82 0x13fc68b408d9026 0x1f4c398874281e3) (w 0x57e07e8033022a 0x58e2b9888d0ae1 0x11120b2cdf10f51 0x1f620bcc7c318ea)) (q (w 0x1d0a0b2c7d702ca 0x64e004818980be 0x83607380e502b9 0x97e5e688d1077d) (w 0x1baa133c0e304e9 0x10543a84273879a 0x2344044275874a 0xdac13787908523))) (q (q (w 0xa7c16e426f8996 0xae63e787810f7a 0x1a120a8c1511aa1 0x33720a7c0f5029e) (w 0xf7c3e94345834a 0xdee37787fe86c3 0xe8e3c880ad1011 0x41e10f81070439)) (q (w 0xc021efc8a508e9 0x13f44164301879a 0xf961fc83e487cf 0x118a168c2d1033d) (w 0x24c12f88090482 0x118c10c86ea88a7 0x1ddc1e6825f0b5a 0x1d1210cc7610ed6)))) (q (q (q (w 0x245210cc21908a6 0x137a229c8d7051e 0x45c0d1448d90ea 0x36dc3a844a980be) (w 0x373c5e38a948973 0x133a0dfc1bf0376 0x136635c88a507fa 0x1bea276cd8b1025)) (q (w 0xb22084c10900ca 0x20cc23a44f1847a 0x137c549889a89eb 0x45c38e45218bda) (w 0x45c51f4541947e 0xa5a2b0c1a1022f 0xe1407d8d690552 0x148406c85ed09be))) (q (q (w 0x38ea154c1c100be 0xaa61548b3519fe 0x33fc08684df0211 0xaa407d805f0a36) (w 0x137a084c5410562 0x80c17442a98bda 0x65c07d80d9052e 0xaa437d810d0332)) (q (w 0x14842a0810900be 0x148415486fa81b3 0x79c513410980be 0x66402f88f7052e) (w 0xf940408008832f 0x17bc10888f70bbe 0x80e1058213040a 0x1f4c3bf84910a0d)))))) (q (q (q (q (q (w 0x124407282d2840b 0xefc4208507127e 0x24fc07283268417 0x21042d685070416) (w 0x1d6c264874d077e 0xa6445485ef0406 0x43408a80fb032e 0x36402f80590212)) (q (w 0x65e23387de8213 0x1a340cb8dbd05b5 0xca40d2874508e2 0x56408684df0342) (w 0x43607d8c910a42 0x5661bc81a50ac1 0x10b43b280e50fa9 0x1cf2101c4630c1e))) (q (q (w 0x19741c7838b005a 0x14342cc82f90646 0x8dc07986e90da6 0x21042b38203047e) (w 0x16b423e86ab077e 0x168c1b7855108ce 0x1f7c3ec85ad0a0e 0x23740ac87cf0f52)) (q (w 0x7d464884e108e6 0x17b43a68521021a 0x36641a18808805b 0x21141f1850f0276) (w 0x29c06580bb03be 0x1a3423986bd01b6 0x17b4648874d08e2 0xb408b81a1034a)))) (q (q (q (w 0xb606c81090a42 0x33a40d089a1039d 0xec40b4410d89be 0x45c086413b95ee) (w 0x42406c802d0bda 0x454246835481b3 0x1d0c290810901b2 0x42662789e081b3)) (q (w 0x2712086c491080d 0x99444e405780ae 0x1f541b587de822f 0x42462787ba82b3) (w 0x1d446c984148213 0x1f320fac6c9039f 0x136c16642038522 0x66c3a1420b8abe))) (q (q (w 0x84616882188337 0x253a109c33d13cd 0xfdc2db42198e76 0x212402b82dd06f2) (w 0x9645fe822e80af 0x2d2c5e0423781f2 0x1b5c52f423f974a 0x72a148c1c109ee)) (q (w 0xd2c45c42cd884a 0xb4e11b84dc85a3 0x385216dc5ab1685 0x77c3e842a98552) (w 0xbe61ca84a683bf 0x3632193c4410889 0x1458a43298972 0x18621a5c0b7000e))))) (q (q (q (q (w 0x1662029c05500a6 0x15628284e5063a 0x244c0e085ed19ad 0x11fc146833886df) (w 0x61401980d90bda 0x385407a80230382 0x244c071890506de 0xa342f6873a851b)) (q (w 0x3852146c9130382 0x8c13b8219005a 0xcc41e042198bda 0x53c2c280d31c2a) (w 0x241410c8a5f0afe 0x244c073828d166a 0x1dc1c081c101c6 0x8660198c630066))) (q (q (w 0x2ce48980230165 0x137c32383e709e5 0x200438082f70bda 0x130426c867d0ba2) (w 0x2734049842f0d52 0x34740cf840f07d6 0x38c07380df0a32 0xe04059874d1226)) (q (w 0x385410c803300ee 0x67e65780b39226 0x67a10cc0230e85 0x213bc9130e06) (w 0xcd41c885910056 0x341a184d5118e 0x1dc17e80b3197a 0x1aac4d38709079a)))) (q (q (q (w 0xd0c39986c10d7e 0x2c053864700ee 0x244c06585ed1936 0x1acc35e86fe8003) (w 0x29c1e680010fba 0x1d3c03b89130bda 0x23a000c9130196 0x1d0c489800103d6)) (q (w 0x1d4a000c0b31966 0x326c489805f08a6 0xdc3a68001033e 0x1d32000c6f104ee) (w 0x244a005c277006e 0x55c000800916ce 0x3562006c19f1226 0x67c00081a300b2))) (q (q (w 0xe42006c913001a 0x13ac37186ad03de 0x191c3a982fd09aa 0x28fc2f680510bde) (w 0x2c03b8001022a 0x244c0068e1501fa 0x2cc6484001833e 0x37425840018002)) (q (w 0x360dd8b488017 0x107401484a50d21 0x10a419f862b081a 0xae00083cd0862) (w 0xde00084b902ed 0x17e000836b0fdd 0x11c203bc00108e9 0x10bc1fd408f8002))))))))) (q (q (q (q (q (q (q (q (w 0x125c153863c8167 0x67e00084ac82af 0x1c20f5c8d70e85 0x18bc2e582c90252) (w 0x10620f7c0010d1a 0x86e00084c30436 0x1c6a13bc0010835 0x157c045428d822a)) (q (w 0xa643798190867f 0x423882dd0cbe 0x63e000818e86df 0x6420c6c0010319) (w 0x417041918002 0xb7e00082de85c3 0x88210fc001043d 0x416442218002))) (q (q (w 0x876000821c8593 0x10ea111c0010445 0x422243858002 0xe3e0008a388717) (w 0x118a1c8c0011481 0x436343958002 0xf9e000846887cb 0x11ba057c001015d)) (q (w 0x41df43eb8002 0xfde0008472877f 0x1792203c00108f9 0x42f8440d8002) (w 0x10660008bea881f 0x2f4220dc0011305 0x4336441d8002 0x10c600084bc8853)))) (q (q (q (w 0x131221dc0010985 0x426544458002 0x118e0008c2a88a7 0x18aa233c0010a0d) (w 0x41bc44698002 0x11be000859a86f3 0x12ba238c0010b41 0x423244738002)) (q (w 0x11d6000863488cb 0x184a23ec0010c0d 0x430b447f8002 0xbb600082ec891b) (w 0xf82253c00111fd 0x433243e18002 0x3e000800e895b 0x199a257c0010c29))) (q (q (w 0x43fc44b18002 0x13060008846897b 0x2122261c0010c09 0x443244c58002) (w 0x4de00081368993 0x1baa0bbc00102ed 0x438244cb8002 0x136e000855a89b3)) (q (w 0x102a16ec00105b9 0x404a440b8002 0xf8e00083e2812b 0x2fa039c00100e5) (w 0x438c40bf8002 0x4e6000813889bb 0x7ea055c0010155 0x40f141fb8002))))) (q (q (q (q (w 0x13ae000852e83c7 0x52a0c0c0010301 0x4093414b8002 0xbee00082fa824f) (w 0x154a279c0010e51 0x410045058002 0x1276000849c8403 0xd7a26bc00109ad)) (q (w 0x41b5435f8002 0x141e000884a86d7 0xe2102c0010409 0x413740398002) (w 0x566000815884df 0xae204ec0010139 0x427842b98002 0x13d600084f489e3))) (q (q (w 0x5e212fc00104bd 0x406741798002 0x12660008498819f 0x21a286c00112e9) (w 0x40d640878002 0x65e0008196835b 0xf7a083c001020d 0x402b43df8002)) (q (w 0x77e00081de80af 0x3632193c001064d 0x419445218002 0x600082728653) (w 0x1fca08dc11b0241 0x8c0164121899e 0xb611982e08047 0x9ce5e086e714ad)))) (q (q (q (w 0x1302267c5c70ead 0x370c164452f80a2 0x20822a0c08f0d1a 0x1ed43ec87c70b2a) (w 0x156e1d284528aa7 0x1d4a2b0c73b1319 0x158e3aa8d270876 0x8bc27e80fd1a2d)) (q (w 0xf4449345718bc6 0x45434e43d188ca 0x345c370840688cb 0x1dc2c782d48aef) (w 0x904049840b07ce 0x15e42c7821e8483 0x2e4084421f847a 0xcfc29342d5818e))) (q (q (w 0x102e0d2818e87cf 0x149e2af85ed04ad 0x15e61648b5f0505 0x15fe0d0896b045d) (w 0xbe140802f0505 0x1d2a2c2c9f90fb1 0x49c1bc406580ca 0x152c24c4127855a)) (q (w 0x9fe192827e8b17 0xb7c170857b03fa 0x164a16fc6830d92 0x34c22544e389c6) (w 0x144c01f86308897 0xdfe1bf8c2c807f 0x163e11980fd0439 0x15d42b9817305bd)))))) (q (q (q (q (q (w 0x15ce258874882e7 0x119a261c4890985 0x289c3a145958912 0x108437384228b37) (w 0x6844b081a28b43 0x68e08485fc8343 0x29522d4c4251781 0x66a2d9c1a50b06)) (q (w 0x16e410545b7834a 0x168c15087d48417 0x47a261c5ad0986 0xcc6788c0317ba) (w 0x17065c8838e823f 0xb720cec19d0e85 0x74403745d18466 0x1796150827680df))) (q (q (w 0x1eca2f8c40f1015 0x18163d587af081e 0x172a007c29d001d 0x87c20945cb853a) (w 0x87e420862911a2 0x1212209c2a1095d 0x2f3c18d83010d26 0x1dc1c5819f0d72)) (q (w 0x1d3c20787528603 0x234412f88068637 0x97e30283bf0126 0x1512242cbf50e85) (w 0xdac3ad454585ae 0x109c215834886d7 0x20ac17e8c5d075a 0x1f0412e83e48693)))) (q (q (q (w 0x17c62f887fe8c0b 0x1d3a303c42d07c9 0x6ec0a7460f881e 0x1f9c23f8816829f) (w 0x1d4c307874a8377 0x14961e685248c27 0x1a0c128854500e9 0x18561fb88b3015e)) (q (w 0xf3423546178b02 0x18c60d08c2c8c57 0x30b202bc2a100ad 0xe941b5463384ca) (w 0x31740e287ee8c6b 0x41e32781068c8f 0x23c0f7c1a703dd 0x193e1508251028e))) (q (q (w 0x1d5232ec1d10439 0xb040c746658a1a 0xa8438841918322 0x4541bf86308583) (w 0x199e126861e8c63 0x41a336c2e502d9 0x93420e41238246 0x19d6404876b1506)) (q (w 0xb461dd82d11781 0x1fba2d4c5a90e99 0x974266466d8cda 0x144286467d8f86) (w 0x13ee27d83a101fa 0x13f45ae88430b31 0x16b42c1857d034a 0x2d7452685988afb))))) (q (q (q (q (w 0x1cbc396868d1082 0xa842be854b0b46 0x2f043a6457d8b5a 0x15d2348c425085a) (w 0x105216fc3ad05be 0xd9224ac3a7092a 0x125412186270d12 0x15d62c484b08487)) (q (w 0x123216fc6f905bd 0x1fac08a866d1b96 0x6cc08341158fde 0xb7a083c29d0536) (w 0x12c22c4c6830b96 0x8f416e45cb8466 0x71432388248c4f 0x19b642e83648c8f))) (q (q (w 0xd92083c10709e1 0x12542598699086e 0x94415081ee86cb 0x23c3e48dfb03df) (w 0x2fe05f87fe8d13 0x1a4e3ff8d310e65 0x203234ec2570e85 0x193401246938d26)) (q (w 0x3f411983d08d53 0x274c15d82e5058e 0x172c11743d184ae 0x95e12b80268b97) (w 0x143c11e85bf020d 0x1a0c40b87b303b2 0x41e1df8629015e 0xf9421b843d0c95)))) (q (q (q (w 0x2bc3938489019e 0x50c2a88534886f 0x6de11a81b68287 0xb2221ecd750af9) (w 0x7940d0450f8466 0x44e0898c01045e 0xf92087c10f0e85 0x1c4c27c41a1884a)) (q (w 0xb720f2c3bb1326 0x202229ac73f049a 0x25422a8c81b0fba 0xec45248dcf037e) (w 0x6fe289881f06e2 0x1f02170c1b305c1 0x1cdc3de4371819e 0xb8611c82e08763))) (q (q (w 0x3ea359c259145d 0x2e4a006c229001a 0x10c4262807509fa 0x442c142298542) (w 0x2d2c353841e8863 0xfa225c0d30896 0x2d7403a81a50466 0x11462288168807f)) (q (w 0x1d40a181290485 0xe0a121c4d504a2 0x1a0c01f438384c6 0x4a40db403f815e) (w 0x6de03a84d50286 0xde235ac5ab11bd 0x5ce05786f902e6 0x107c50283c715c9))))))) (q (q (q (q (q (q (w 0x1afe28c81ce8d7b 0xd6e1fd84cd06b5 0x2a7a06bc37701ad 0x12843f743fb8b72) (w 0x107c3538a048943 0x14c2330c2f10cc2 0xef2151c1d50546 0x37fc20a811f074a)) (q (w 0x7042668489084a 0xe2c0e285a8823f 0x29621dec077114a 0x1f041b883a50426) (w 0x10de2d684368427 0x1d32266c3cd071d 0x368429043298652 0x16a633e87c08a43))) (q (q (w 0x19f603b88a50c59 0x191c276842d06b5 0x17e28c805e89db 0x191e4028519019d) (w 0x7163f7870d0389 0x764353c7250e9d 0x23c31787410e8e 0x10945e088368d83)) (q (w 0x37c2f586c08d8f 0x153424b81fe8d97 0x23cc351800883ff 0x10940bb46cf8192) (w 0x11ec23e46cf8d9e 0x1d1c367874103fe 0x1d5405787270d82 0x1d4406f80e30d96)))) (q (q (q (w 0x1b0617d874088f7 0x1732365caf90b2d 0x1b0470446cf85e2 0x146406f84531c0e) (w 0x157c23dc75108f6 0x11f45a085ba8d83 0x2bc3938497054e 0x2bc39381fe8da7)) (q (w 0x145440241ff8e82 0x1d1c0ff878d05ce 0x1b0c317872701be 0x1d5403b808f015e) (w 0x7fe3a8847b0d82 0x22941fe85eb127d 0x38742d7447b80ee 0x1dc45285af82ee))) (q (q (w 0x1b5e06f80e30d83 0x13f421081030e41 0x16ac08f85db0e86 0x125c2f5864b0f82) (w 0x1f14264843f0872 0x159c3b1877d188e 0x1c9c03b88a50a5a 0x10941df86df015e)) (q (w 0x1d74249876a823f 0x17ac35387408c97 0x47c0ec808f0c5e 0x37c07181ff08f6) (w 0x2a9208fc55f0dae 0x2ce44e6853b0ab6 0x144c148851b0bd6 0x37c08f855f0dae))))) (q (q (q (q (w 0x1d3a08fc1ff0066 0x1b2a148c74105ce 0x10943c48adb09aa 0x18bc153828085cf) (w 0x1a12153c1d9011e 0x1d0c0e080330ac2 0xb9a0e0c13d028e 0x1c240bb81d9054e)) (q (w 0x18bc14842a7877e 0x1d1c0578727011e 0x704153851505cf 0x37c03b86c30e8e) (w 0x47c3aa81ff01c6 0xa9e3638d028383 0xcbc4d0858f09ed 0x145401984df03b2))) (q (q (w 0x1d1c361867105ce 0x1d543608077011e 0x38c08f81c103fe 0x138c2ce411f81be) (w 0x7060ec85ad187e 0x90208fc11f0ea1 0xa443aa41ff886a 0x54e0a987428483)) (q (w 0x582033c18500cd 0x6140e34161830a 0x16602c8742838f 0x1d0a0ccc1990e85) (w 0x61408e41b98372 0xa460c28950823b 0x1d0a173c9a90e85 0x61434f447b9412)))) (q (q (q (w 0x13de0c285f689c7 0x1d0a2adc1851425 0x61460e45619a12 0x17de0c286088b1f) (w 0x1d0a304c185186d 0x323c3a146859962 0x1a9e48087428d3f 0x1a82360c71f0e85)) (q (w 0x1c5c3a146a1830a 0x1ade35b87428d97 0x2f9236bcc1b0e85 0x6142aa46d9830a) (w 0x6d60da87428aab 0x12fa1cdc1850735 0x3043a144bf830a 0xb8e17187428183))) (q (q (w 0x25a236ec8fb0e85 0x61419746e3830a 0x1b9e0c28b6c865f 0x1d0a374c75f0e85) (w 0x61472543398672 0x1bbe0c2870a8dd7 0x1d0a366c1850d99 0x11e43a146f3928e)) (q (w 0x5d60c2817488f3 0x1d0a37bcd510e85 0x155c3a142c5858a 0x1bc637887428aaf) (w 0xc3208dc1850235 0x61409c430d830a 0xe1e1c387428273 0x1d0a048c0910e85)))))) (q (q (q (q (q (w 0x1743a1435586aa 0x5fe0bf874280bb 0x135a2a4c5490e85 0x32343a144d7830a) (w 0x6b60d687428dff 0x1d0a0a7c14f0e85 0x11c3a1415182a2 0x12a62548742808f)) (q (w 0x1d0a011c0230e85 0x6141a543f387e6 0xa361468742830b 0x1d0a1a5c4650e85) (w 0x15fc3a144658c66 0x6f60de87428aff 0x1d0a1bfc37f0e85 0x1943a145278a4e))) (q (q (w 0x95e12b874280cb 0x1d0a1c1c3830e85 0x18c43a143d187a2 0x45608a87428c63) (w 0x1d0a109c2130e85 0x44c3a1400d801a 0xcc08f87448227 0x12a4004411f81ce)) (q (w 0x1c0608f87488c67 0xb72352c13d0d49 0x8542a047038542 0x8f438187468e0b) (w 0x1902385c75b0e02 0x2cb420f470d8542 0x25c23147178bbe 0x9f40818223012a)))) (q (q (q (w 0x118e22a871684fb 0x13a426584fd0bc1 0x108420f82f7078e 0x11542f0c3bf0dbe) (w 0x1c6615084ce8e2f 0x1c0429686150e8d 0x1c7e13b873e8e3b 0x1c8639580cf0fa5)) (q (w 0x84c392c0a70d4d 0x84e03b86c30bd6 0xf6427484fd0b99 0x108420f800905ee) (w 0x13a61df86df0d46 0xf3425684270b81 0x10941a984e90e9a 0x12241f283a50642))) (q (q (w 0x17ac08187c106e2 0x14b43e187c50426 0x2d2109c70b0702 0xf92190c7ff0da6) (w 0x1c9c3418489059a 0xea42f042cd815e 0x1d3419082cd1016 0x18dc0368619012e)) (q (w 0xbc0c386210446 0x6ac11982350bfa 0x1d415084b7034e 0x76430a85eb04a2) (w 0x14b410a87010426 0x18bc33880af0d06 0x6ae2af870b011e 0x128c0fe823904f9))))) (q (q (q (q (w 0x19c432f83790962 0x6d42c14213811e 0x6d62ac83b5069a 0x375213ec92d05e9) (w 0x1f021a9c45f07f6 0x192a1b8c7c3099a 0x18bc36183610bca 0x23c03b85fd0e4e)) (q (w 0x4243a380e5015e 0xea608f85eb01c2 0x157a0d5c55f0356 0x189433643fb8e3a) (w 0x117e24a8095012e 0x109424ac5eb094d 0x8cc22f874d0bc2 0x40c0548223187e))) (q (q (w 0x1f5c3ea87cf03b2 0x2bc364811f0f76 0x1c2c0d5808f0ce2 0xb3419040a987f6) (w 0x2fc4111806d0c76 0x8d40a281870bfa 0x12dc15082510466 0x1a0c3a381d900ea)) (q (w 0x1b60478671015e 0x118c31180970e99 0x8cc11a85fd17e2 0xa8412882230eda) (w 0x194c0ec85e500ea 0x17ac03687c30ffe 0x2bc34182150152 0xefc384808f0ce2)))) (q (q (q (w 0x1d3a036c3fb0e16 0x1b42af40a9859a 0xc02036c55f0752 0x1f543e98145885a) (w 0xa6c09141878fbe 0xb742588c3f053a 0x48e0ec808f0ce2 0x56c23d817f0ded)) (q (w 0x121c34b40438086 0xa8434686710c5e 0xec40d7817282b7 0x5fe3dd87c90f7a) (w 0x1a9a0d5c5810fd5 0x1c843ea40c5818a 0xde431785448603 0x14b4150808f0246))) (q (q (w 0x138438087470e32 0xfc3a343a980da 0x1b41d4870b007f 0x47c0bf406d8e02) (w 0x1b6036855e82ff 0xa1a1d4c6d11ac5 0xa1e1c3813d0e4a 0x68a083c1071035)) (q (w 0x68e08f80a7017a 0x165c19e84831a59 0x73435d8c5d070f 0x1f543ed87cf0fb2) (w 0xefc38480af0d92 0x1d6a1d8c3f70dda 0x8546de81070382 0x23c33880af0e2a)))))))) (q (q (q (q (q (q (q (w 0xea2083c3bf0e12 0x50c2a681fb0b62 0x1bb437c84d50b26 0xefc38481d907ee) (w 0x50e057868305c2 0x8d457a81b104fd 0x48c0dd87e70b12 0x185405786f90286)) (q (w 0x6dc12841438b86 0x1a0c0838143102e 0x18541fb86ed015e 0x7640d186a70762) (w 0x41e3a3806d023e 0x1e7c24f83870c15 0x1a9c1d8810706b2 0xefc384811f0346))) (q (q (w 0x76403683f70dda 0x85414341078e8e 0x50e083874700da 0x50c1808d9303f5) (w 0x191c3a3811f020e 0x18541b981070286 0x1d1c08381430602 0x1b41fb86ed023e)) (q (w 0x3942f2873e820f 0x47c08387490287 0xdb43ec41078e8e 0x1f5c3ed87cf0fa6) (w 0xe342b48ce68347 0x1f6c3ec81cd02ca 0x30fa0dbc2150fae 0x14c4081838d05ae)))) (q (q (q (w 0x6dc3dd41bb83b2 0x1b7c047865f023e 0x1b41fb86ed077e 0xe743de41b7820e) (w 0xcf41c483a500a2 0x1aec3f6819105ee 0x1f1c3e48103132a 0x2bc37c87c5056a)) (q (w 0xefc36f808f0cbe 0x41c03683f70dda 0x160440e41c1836e 0x6dc083806d03f7) (w 0x51c25b427f8382 0x9fc15ac1d9050f 0x41e08381b70382 0x1e420dbc2f70939))) (q (q (w 0x1c144c2829f01ba 0x7062708123047a 0x10942a281b70841 0x1b241d6857b0b12) (w 0x117439f41b7847a 0x6dc05a423d8b56 0x194034875105f6 0x3cc58886ff0c76)) (q (w 0x6940d8813d014e 0x94425b85fd005e 0x23c31780af0542 0x48c11c823503b2) (w 0x1d4205ac4e10eae 0x144032822306be 0x4f46ca8b1101fa 0x19c412884b7034a))))) (q (q (q (q (w 0x76403b86ad011e 0x1d2405a874d0eae 0x2d63a38107023e 0x1d5c079c23d0989) (w 0x704119823b0542 0x2d438081230c2a 0x2d608384e10e8e 0x48e2a682ab02c5)) (q (w 0x21e42e385bf046a 0x1f1c3dd87c9035e 0x1a0c08384e1023e 0x1b405a80af0df2) (w 0xa1c30b881c820f 0x2d408381d90e02 0x110424640b580da 0x42406e87510e7e))) (q (q (w 0x1d246de875b05ba 0x1d52083c11f0eae 0x41c3ab85c300ae 0x1b43a38701016a) (w 0xb740708108820f 0x47c6de810702c7 0x15c3b941b78e02 0x1d1c07285e50ee2)) (q (w 0x170c0368701020e 0x143202bc0b5036e 0x2fb40eb821700a6 0x23c32f83790a62) (w 0x2c342884053846a 0x186416b802e816b 0x1d3404b80950426 0x88c3b880730e2e)))) (q (q (q (w 0x19c432f81030376 0x8cc0ec808f0c5e 0xa84382402f8476 0x4f466b830480e7) (w 0x25612884b7034a 0xbe40a802f02b5 0x1d1c0ec809500e5 0x1c0402b806d042a)) (q (w 0xad4017855280e7 0x85408f87470e92 0x1b404780af0d06 0x1345a4402f80e6) (w 0x14a4218830480e7 0x168c35a8a78812b 0xed42c1854b06ea 0x7d204bc35305de))) (q (q (w 0x2541d280af0a2a 0x69402b870b005e 0x1c043a3821504a2 0x41c0a18700820f) (w 0xd8438841078e8e 0x1a0c10a870c82b7 0x1c040838747015e 0x6ee0178514836f)) (q (w 0x1db20e0c0970ee1 0xa41908097059a 0x85c5f6850d0c6e 0x704388853103ae) (w 0x1c9c150808f0cbe 0x8cc12881a50bca 0x2bc3418075046a 0x203416688028053)))))) (q (q (q (q (q (w 0x1f9416687e2812f 0x6ec014809700a6 0x15c0db82a100ea 0x1b40578683005e) (w 0x50c38081070e8e 0x129a014c7470e02 0x1c02017c765085e 0x1c2c0148057007e)) (q (w 0x1a0c03a8700807f 0x34a029c747015e 0x16e42ae82f50f4a 0x8cc6e78d5d1702) (w 0x15c385806d00a6 0x52a01fc03f0052 0x339c2a58cdd034a 0x1d541fb86ed0e8e))) (q (q (w 0x85401f832f09a6 0x1c2c014806d00ae 0xf6c1c940298e02 0x11642eb403f9322) (w 0x14e1d2899103ee 0x4d434f88530afd 0x47c05b800904b6 0x1d1202bc6a7136e)) (q (w 0x24442d406d8052 0xc002825b026a 0x15e1f980568123 0x34e4db863100d9) (w 0x4241bc86a50b4d 0x36c3808057014e 0x2202bc9b7023e 0x1d1a062c0c9018a)))) (q (q (q (w 0xb1202bc06d00ae 0x9642a1410782a2 0xe0c6dc8d9112ca 0x2b8c37941358352) (w 0x52e04580088287 0x9f20a8c4510b79 0x178a0dbc4511696 0x1b5c1dc85dd13de)) (q (w 0x54430d85470a7e 0x6d400c86e904b2 0x24224870e82a3 0xfd418182f50d4e) (w 0x1a9c0218657136e 0x6ee30287c2836b 0x1054404806b0f21 0x1e1a035c025035a))) (q (q (w 0x6b640987ff0c56 0x20243c883a50865 0x1c040d6802500d6 0x2dc19e8109127e) (w 0x15c08f80090c36 0x1a9c02180a7136e 0x1b42f581bb0e9a 0x196a035c06d0122)) (q (w 0xc0c03e82f318fe 0xfd400481b50d82 0x26dc08f806b0cae 0x1b435380430bd6) (w 0xc5c17880d48087 0x1b2c1a689d918ae 0x10c1dd852709f2 0x1b402b86a70bd6))))) (q (q (q (q (w 0x3142e44043936e 0x10e0368043021e 0xe0c06281510b91 0x15c4db80430032) (w 0x134083404380da 0x1ae02b82e301f6 0x82a06ac14b0285 0x2644006410787ba)) (q (w 0x3637a81ed020e 0x1ac32483f301dd 0x43c0f280c501aa 0x26dc02b811f0abe) (w 0x2437a806a818b 0x31400c800d0abe 0x34c03680570086 0x1aa4290874c801b))) (q (q (w 0x342f58701014a 0x294013806100da 0x1d6c006806d0e02 0x156c03d84f68087) (w 0x774006806d01b6 0x3fa021c0430bd6 0x2954165405780d2 0x1c04021806b80a2)) (q (w 0x34036811f011e 0xe9419d40438abe 0xbb4542814708de 0x202c3cf880d035e) (w 0x1f543e1880f1026 0xefc36f8043023e 0x138c1ce40a5801a 0x11bc299833d05ee)))) (q (q (q (w 0x1f5c3ef81cd028e 0x47c3dd87db0fb2 0x1b7c05786f90086 0x1f1a062c00d077e) (w 0x131c43840d383f6 0x3943a38a550272 0x31406ac11f01c2 0x340368027014a)) (q (w 0x131c0708790820f 0x41c3e68825035e 0x9c00680a5018a 0x47c2c240a580da) (w 0x1f1402b8008818b 0x7f40b588870292 0x31409c84cf01a6 0x16c2608a55031a))) (q (q (w 0x10c08f80a500a2 0x15e006808f0cbe 0x27e26e809f0315 0x1d1c0a382a10509) (w 0x23c317804301a6 0x1c044e580a7001a 0x74437e405780ae 0x29606d855b014e)) (q (w 0x1f0a083c0510805 0x9c05287cd01aa 0x34021870101a6 0x41c3a340a580da) (w 0x47c047865f014a 0x34021870101a6 0x74404f8688814b 0x197c3a381470dfa))))))) (q (q (q (q (q (q (w 0x29c0698029011e 0x15c38080a51396 0x10e0368043001a 0x2b4279808307f9) (w 0xa7c2da861f0916 0x1a0c03b88a50c7e 0x124c3354057815e 0x1eec2af85eb0fa6)) (q (w 0x1dc36186810faa 0x23c31780af0e4e 0x1c6a041c06d023e 0x221c07e85b30b16) (w 0x79402888fd0a1a 0x197c04187d9018a 0x1a043ea808f0776 0xe0408f87bb0fae))) (q (q (w 0x20e0368043001a 0x119c12581a70261 0x1d45ae841b0986 0x14b42b3811f0542) (w 0x794021409f9026 0x1a0c3338740814b 0x1d6c07089b9015e 0x1b43a3803b0ea2)) (q (w 0x17ac2d440838106 0x1dc4528083060e 0x3846ad8aca81a7 0x7c150857881ab) (w 0xf4c05380610742 0x20c4e580d501a6 0x18bc05786830086 0x1d42069c06d011e)))) (q (q (q (w 0xc1c3a680d30c6a 0x10c04189cb01aa 0x2f4093874081a7 0x2943e186a90b52) (w 0x18408f87bb0f9a 0x229404189cb014e 0x29603680d300ee 0x18d453882cf0e25)) (q (w 0x18432680d30e9a 0x203206ac0830086 0x29406a81e50582 0x3406989cb014e) (w 0x1b4021806107a6 0xa6c00740438106 0x23c2e384dd0cbe 0xcf4619400f835e))) (q (q (w 0x51c18588b909f6 0x1d1c38c800c8107 0x47c24a40a58e02 0x102069c0430d22) (w 0x27dc13c804f19b2 0x2e9c05182f901de 0xb1c03e89910222 0xfe42e9827305ca)) (q (w 0x47c1858bc114ae 0x1e12020c5eb0086 0x55c303867501ba 0x1040dd874d0542) (w 0x34c02186910bd6 0x1db2027c0a500da 0xa842d680dd0302 0x47c02787d5035a))))) (q (q (q (q (w 0x17ac02081bb0e9a 0x412027c06d014a 0x37404683a30d86 0xf3415082eb054e) (w 0x20243ef88131b16 0x1043a681bb009e 0x13841c0811f0bd6 0x10c03680a50a5a)) (q (w 0x197c29740418abe 0x23c07e88cd01b6 0xcdc2f4800d0a56 0x221a027c04309be) (w 0x14432f832310aa 0x1c5439382a50b32 0xa8c06d808f033e 0x1f6446680af0b5a))) (q (q (w 0x1384006811f0f76 0x13c2b386910bd2 0x1f6021806d0082 0x67c1d2857d0e8d) (w 0x104348804f00fa 0x1f63ad806d0086 0x1d4403e80410b91 0x3a046c51500fb)) (q (w 0x3c3ab40d3828e 0x364c1de400f828e 0x1f52046c08d0086 0x47c3e1880d0c9e) (w 0x7bc04740d58052 0x2343e687df1be6 0x34014811f01aa 0x21aa020c07d0082)))) (q (q (q (w 0x1f604585d312aa 0xe52045c0e51279 0xf5420e408d95a2 0x10408f87bb0116) (w 0x2494235877e8117 0x18ac3ae40d58fa6 0x10d42be41078ed6 0x42404580d5020e)) (q (w 0xb443a680e501c2 0x47c05285eb0776 0x22e2af80430082 0x137406ac0e507a9) (w 0x41e08f87bb0f92 0x47c0628a5508e1 0xcdc29580fd001a 0x352a062c04309be))) (q (q (w 0xedc1d0400f801e 0x394007410f90d2 0x14408782f7179e 0x57c08380c50322) (w 0x1d3407e86b90cbe 0x38842958077011e 0x13840068029009e 0x22c26f83370082)) (q (w 0x232007c06d0086 0x3943b28679086a 0x1d34070800d023e 0x197c31786ed0106) (w 0x47c3ec808f07ee 0x13e02183bb001a 0x10c1dd82c30879 0x22c0078747009e)))))) (q (q (w 0x22c2e4804100da 0x1a2406981fa801f 0x3401481070e02 0x10c007808b09c2) (w 0x35416e404f8082 0x1f62041c11f0f76 0x141c4dc408d82b6 0x424041808d015e)) (w 0x13c1dd851501c2 0x22c007807d0e9a 0x10c006811f00da 0x7c75b0082))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,522480784801194034),(5,1585403418544709719),(6,13893058606),(7,16644694202),(8,1941675),(11,9187564045425673248975),(12,136903090692231),(16,963884132261617799),(17,74961924054142260064706606),(18,1035928528602734689),(19,9150666050926625734753),(20,1523767),(21,471006293541859169428238257925715126272006),(22,175934276116528),(23,8043645190835213623360),(25,1581239),(27,1008892088639299671),(28,70730646652354481600380956),(29,1117019163707097185),(31,596753597936247367525700157587),(34,114363102224523),(35,75264524655623515695046702),(36,8486475169637231820954),(37,66497856833785376934101131),(38,132503030833198),(41,58491082731284530119060893120712155223),(42,113652235457531251960594505),(43,436899195996561437),(44,9597706286),(46,8486434621845811585070),(47,74962256262181962155483214),(49,28992725175),(50,9597206574),(51,927820147581829167),(53,130875075275230732112896047),(54,1523894),(55,13651707627111436935255),(56,6368958884011645846577117779017768),(57,9187564032779745599534),(58,175926223003704),(59,428),(62,8634116676221385760882),(66,7969822201690033643656),(67,70730646787462470421659686),(68,4462655056206179551408873255616652),(71,432),(72,113811735502894),(74,75264524637596469849096238),(75,75264266356163332608106555),(76,83571004416057),(77,72543851193611650849718387),(78,1116992773347090480),(79,34714232343440864952905047053310378818239415672879),(80,1053928081825964123),(82,16107823290),(84,1121516160492773435),(85,34760565381073707878440974),(87,413),(89,1585320400987488281),(90,36271907132028932963270696),(95,70730425570698803507068954),(96,1085468126920122414),(100,14698537099),(102,1121523865665241272),(103,6510305360),(104,9150404799261513031734),(107,66498484158208914511577236),(108,8523359635189950996526),(118,9187564043225978699891),(120,108203325485551235583762470),(121,75263934134568296447967256),(127,31131758528153741401669642),(128,13208413748962376736809),(130,15791237121565339901978),(132,105565599793213),(133,100616656707630),(134,12765664862997775097882),(137,824236806195003438),(138,337599989511191209193378807767718978658350),(139,1121523864993980569),(141,8892384585907574980655),(142,1035920284480225327),(143,1581242),(144,6937138747480824195424324179132471),(145,61146921975065359761625190452133527600),(147,53330676260890),(154,1121523313090347054),(155,70730646958599258543751206),(157,75264524642109967228846195),(159,9187564045424532250829),(161,4746653365566915461914145561034798),(162,36574249253899980145090638),(166,6368939076971017257972522568499240),(167,8892366574258851520558),(169,129204227498030),(172,9150593972435423985728),(174,1116998272919207993),(176,1053936882281431087),(177,1013415481757409336),(178,7261682063566002567025611843829807),(180,1121528812863561843),(182,115456841883737),(183,3579078221850571399216),(184,8043645193034236928064),(185,297139765346468063436345974832),(186,1053939631060500527),(187,10469777496),(188,8265123232005696979002),(190,463901001343385614),(191,594273485399421968810917707823),(193,72845344643625127272333452),(194,113260234956847),(195,5030592244736755352193705695625280),(196,9597673518),(197,11142342363015744405542),(198,1360113478899417102),(199,1360113478899384334),(201,80273946525742),(202,97318255845422),(203,74962256307210263055564860),(204,94019452526638),(205,792727004046802990),(206,8892172917275247042606),(207,6510280784),(208,14563418203),(209,7342826558471408607628551009493056),(212,127005875298350),(213,8855364939789139140655),(219,9187564034428744392819),(220,106114751766574),(222,1040437628204556334),(223,75264524642109967228846272),(225,1085464278494945414),(226,106394622693045902286446670),(227,864788446778294319),(228,1080961228892078127),(229,114859759901112006355722299),(230,8634112159971199967296),(231,193529080660048),(233,1666395090622799925),(237,2332742040212997880927001661210630),(239,579421832738861276574572347418),(241,70730646931578211273465906),(242,74962293200719308578742414),(245,127005875388462),(246,100617327632498),(248,56826413423925238221193362),(249,837768498751094899),(251,12987489696179685089360),(252,517289347619380263718387602280466688049181),(255,544998782669348889),(256,15089945617880540651560),(257,856729468851422489244722987090),(258,65893541421349664530628668),(259,846820507706404471567714803734),(262,136354542829625),(263,9187564043225643245683),(264,614084152658017066841449095215),(268,14429937710),(269,6936868843000473018281953585455155),(270,1396146674501828646),(271,1042382087327481035551121268758),(272,1396146674501730326),(273,1396146124410372118),(276,792356888744416792031225454651),(278,4464621025927287545903),(283,1121499123834855559),(287,1121528813870309583),(288,114860719424547719092600891),(289,492787359823989263113510513061313433264153),(290,864776896872423488),(291,1585386926071619672),(295,1121528812863414441),(296,4362559536),(298,463044889579901707345624088729),(299,614090803521065538150564896814),(301,100616522227758),(302,9150593984536695742522),(303,569518312129322200471960215577),(307,9150454357005060964520),(308,1121502422705283248),(309,136901614207129),(310,1121528811319795827),(311,74961665939322517894914128),(314,193529080586332),(315,35738154885145),(320,1414163272303001642),(321,1414163272303001626),(324,11585037199187814793263),(326,1040432129102463022),(328,864792845160382511),(329,1441218405574598681),(337,517972784979550255),(340,1859771),(343,1121520016703479943),(348,7600923351761841406008),(349,69521278376644494291419251),(350,75264524642091273853288628),(351,105565801365660),(354,70729023460508926341382190),(355,116010826260627),(356,175926223011896),(357,15975704562301630013454),(361,1121499123834781831),(362,105563519279165),(364,1121514517198987417),(365,136897050124345),(366,4362567736),(367,8356649896469834682729153180336172),(369,1085468126852767790),(370,950361788238839923),(371,103915459821614),(383,886401642377635721902182293551),(384,8855446081557709193280),(387,14430101639),(388,3383355),(390,69823804979453883109933103),(391,1121528812863619241),(397,8486484121852985401423),(403,66526963793945),(404,1008926177660960865),(405,9150593985088197378200),(406,1121528813870080169),(407,75264524655623515695136815),(408,136903225057395),(409,8486511163792654278743),(410,111829881547431942942285874),(412,8597218666330316947502),(415,968387731620257906),(418,1121528814205984817),(419,32039633637626512138633226),(420,58492806419150407278871016666615701583),(421,9187564043223428407342),(424,481935193209544730),(426,69823804974949733793423406),(427,100617260425262),(428,1080992568462647392),(429,12987588811662685904984),(432,8043645193032022056987),(433,8634112154473641828406),(434,1837662170134618191),(435,193520556769309),(436,123159598211278),(437,136345952116816),(438,109412029935226482185691215),(439,463043377573595013278347870222),(440,67707889516568129596637242),(444,4362567728),(445,8265123215508995792923),(446,1441214007527989277),(447,127005875413038),(449,136901479964718),(450,4362469405),(453,6510313560),(455,53332421525578),(456,175926222979101),(458,66528171720760),(460,1117005965138223182),(461,1035930730914537519),(469,13960339595),(471,1855545175393804336),(479,420),(481,131955691233486),(482,75264524642109966758838415),(484,136904768413877),(485,75264524642109967967109296),(487,136901479940249),(488,3992146486540372919012540509454868265164398638),(489,1499200),(491,118211795902578),(494,117112149532786),(495,353),(496,50583642456090),(497,96723216208178772049739824),(498,6510305368),(499,1035946124077326450),(500,9187564045424129581225),(501,4464634545524142047297),(503,8892384607350803529900),(505,10537230382),(511,1558296054712582170),(515,424),(516,97317987409966),(517,1360184397399375886),(518,481935743771099215),(519,4243215057748501389391),(520,9262120979),(521,11806956639300933394491),(523,846825948315481241548315213846),(524,1711543786435780661),(525,175929981149237),(532,5050894460773731803735194545209366),(539,4464630041374624587867),(541,517972787932479526),(545,614091105900292572028834799814),(546,63779392733266),(547,1040432681274458250),(549,75264524642103917632946291),(551,616564870211051010642616639692),(552,1121528812796452979),(553,6510313552),(557,1612416773058781282),(562,1121523313090437166),(563,66528171753532),(564,409871001766641678),(566,72543814300120753712349232),(569,63778184716348),(570,66527433523256),(571,1035948325248549011),(572,132502762119214),(573,129203757473838),(574,6510280733),(575,62128917250127),(578,1085462629361762350),(583,1085495068646301745),(585,114860719424482289627127837),(588,517973337956999210),(589,616566985831266862540575596744),(592,9150512885652033036366),(594,1504253408134668358),(595,981890278393315392),(596,127005002620974),(597,968376736571383963),(598,517964540790104090),(599,11806956639300933394492),(600,4362534960),(601,1585333595798102089),(602,827014676889565655717609332750),(604,123155503587415),(606,96722330575308749361905720),(607,69521019991610427974770735),(612,6510215197),(613,63779392602162),(619,11142698173774585708558),(620,119857237205080),(621,9150666047629634240600),(622,62126769504303),(623,15705333875),(629,62129386946608),(630,871584749913169902095523651671),(632,1441218405574606903),(634,47834259308566),(635,69520097640875602649964591),(642,508965588275159088),(644,32989308665882),(645,14430118089),(647,175934276116540),(650,1794162),(652,131956429406289),(653,1121523313761656947),(654,9187564034978500583605),(657,103372345069028722682322966),(658,4243233075995502895183),(659,129204898291758),(660,1121528812326428718),(661,9150666051479267508390),(666,83571004416060),(667,1035913683047817277),(672,136351656190012),(673,127005942538286),(676,1085496714423746606),(679,1013428127551553683),(680,6937198172229634782358807857717270),(682,569508639911113083534466506799),(683,72844680538322124657705006),(685,1035928531555631151),(687,1925234),(688,8634058125027579084846),(689,8634112154473641590831),(690,15235178610),(693,16443531378),(695,986406527102468231),(696,886440331730425490280893210727),(697,12885360688),(698,1116998272918495280),(699,517972787999858726),(711,8523413684433464639535),(714,544998783340732476),(717,9799065646),(718,1693419988130267192),(719,208914457788476),(720,981902929555505267),(722,463901001410535438),(727,1585403418746486881),(729,1062963874154029103),(731,765703205647949870),(732,136905641074802),(733,208914994659388),(739,62126769537071),(740,128657491705971),(741,100616454545456),(742,1121523865061326963),(743,102816619479154),(744,12415672380),(746,828762948294213779),(747,9187564043225643262066),(755,101167351881842),(756,1040433780785995891),(760,569520125960471728564357226575),(761,1441187618846318617),(762,132505044328562),(763,69520097640875603253944367),(764,837770147146121331),(765,75264487744112722489966707),(767,134704403030131),(768,57493532858407334707833202927762669594),(769,74961665939322519102947388),(772,69823804979453883109654575),(774,4169401058206027399182),(775,8043298386725267234895),(776,846820508149126327687409426454),(777,8486484171882576412759),(782,134705007009907),(783,1441187618846343197),(787,66524816048183),(788,3449143),(790,1585403422907236449),(791,3547451),(792,127005875093550),(793,1040424982209970222),(796,13208332681419566997542),(798,4464630033127347781692),(800,11807033199941621612591),(801,74962293200719306162569384),(802,75264487744095128089059443),(807,4206339569703994179631),(808,34457559077345613054541851),(809,8486511180284925698087),(810,34760565381070958293868591),(811,981902930159394931),(812,4888640139939974774716667598012592),(814,1396214294534086694),(815,3547439),(816,616566683599771424287947759731),(817,11437526296992653131814),(818,11142887295272121319438),(820,75264524637605818181296335),(823,132504104607790),(824,3547447),(825,36269877760486248263516184),(827,3350841),(829,36225803845735123880726898429572309107),(830,136354072821857),(831,1711434386572542012),(834,842264400186425390),(835,10335903790),(837,11806997156850951454767),(838,3547457),(839,118761685672083),(841,7018293146509753131294524483231770),(842,222656742391880),(844,224306009833544),(845,1080992019110355112),(846,837770145065492526),(848,9187564044321865908271),(851,13892796462),(853,3481935),(854,3514703),(855,277330306866150151540777033775),(856,1121528813870252205),(857,136901480063123),(859,579425459663930110096673128494),(860,3514711),(862,7505108120034717828284770050531426),(863,1585399025263919310),(865,3514715),(866,1121523862913581171),(867,74961665925839760250421337),(870,8486470661088258187311),(871,1121523865061236851),(873,1121497468795052061),(876,131953543487535),(877,1085494517078237230),(878,12550496302),(879,3449191),(880,3481959),(881,1035925232282550319),(882,7505070978810781986970028349177906),(883,864788446711185455),(885,1035937326977835055),(887,1035928531555704879),(888,10335871022),(890,136901480063090),(893,8523413693231168536710),(895,10335961134),(896,1523776),(897,4362559544),(899,409863304178384925),(900,3449203),(911,83567246278711),(913,9187564043226247192749),(917,8855365002463449587776),(921,12765664862997775466522),(922,132503030800430),(924,828762946549137454),(948,1558330689396105298),(951,1693419988063158328),(956,12617964804669589348377),(969,819733752497750062),(971,93469629595694),(972,777497074875149279111913291823),(974,7084369463005371957271),(975,8634112177563386011744),(976,1044962122311065646),(977,1058448727910498350),(978,132503232192558),(1006,103367400792108542871592982),(1041,886401642377635721902182555727),(1054,9150666047626010296409),(1055,7600923335263932358715),(1062,1085494518957400233),(1070,1837521980254511180),(1075,12282380345),(1078,8043645190834743615543),(1087,28724166703),(1089,594278926599015239825683587153),(1092,1008911880117026877),(1098,132506722082992),(1099,8892366588004559020166),(1100,2629947),(1106,3514721),(1108,103916399558813),(1110,3383643),(1118,981863339888590894),(1120,3481903),(1121,8264798949191549976654),(1122,113809252540550),(1126,14698111110),(1128,3449175),(1132,9150593984536427307062),(1137,9150593972441799458873),(1144,842267148361449518),(1147,12550627462),(1150,864771402401169472),(1166,864793938631483456),(1168,1053928081825734717),(1170,1058451471387484224),(1171,13208413754460270542886),(1174,118761685950611),(1178,102816686727315),(1183,123159933321309),(1185,127007553347719),(1188,1085496168627437740),(1191,74962293200719305290121384),(1196,8486484158686758821927),(1214,1666398390298755122),(1224,132505379938511),(1226,13208332681418425950255),(1232,1121528813870399654),(1235,3481963),(1243,13892706350),(1245,1085491220020134095),(1250,1711429987989159996),(1253,13892796551),(1254,119857237205085),(1257,1035946125889749126),(1258,136903627759817),(1274,136904298930380),(1275,1116998273120706712),(1280,123709890977992),(1291,132506252378321),(1301,9187577545776375971992),(1307,1008927826593300680),(1309,127007620407462),(1310,136904298914002),(1316,1121528813870252208),(1322,131954280636463),(1323,127008023134415),(1327,136902151184556),(1338,1085491219147604103),(1340,8486466158589753508040),(1344,130307229155533),(1350,1121523315976364201),(1352,8560329705974331457736),(1362,1121528814205984976),(1369,8634058125577939419334),(1371,224854490456104),(1381,981886983818403975),(1384,12281389107),(1397,1085473625686343726),(1403,75264524642109967228846280),(1404,14497275987),(1411,13892796555),(1416,96768432914478),(1417,9150548930945954291766),(1422,101167351947411),(1425,1842038772410589241),(1434,106115557187752),(1439,136904701567177),(1445,136903762043084),(1446,1121523315976560841),(1459,102816619479187),(1465,842273747645841542),(1473,1121530462130856089),(1478,1044962122311327951),(1483,1842034374364004401),(1489,1085496168627699915),(1492,9187564044874642219212),(1508,1121530463137489065),(1517,1121528813870399686),(1528,1819489987075645487),(1535,1121528813467541680),(1540,11585037213481465929757),(1559,9150666050929376960608),(1562,1040455773166624934),(1568,1085473625619234989),(1571,7896044216647773003834),(1573,127008760782983),(1582,1585329197751697487),(1596,12550561934),(1610,102815948431406),(1615,1008891537675518010),(1620,9187519004480523329721),(1629,13355925639),(1640,1062978720112394410),(1643,1121528814071316649),(1644,12685074613),(1645,1085496168560730313),(1648,12765628834750780792858),(1653,4746653366473757432139193024839814),(1659,1008923974476701785),(1664,7896134288640320413774),(1665,1117015867252736089),(1675,13208386729564038815782),(1679,13208337187767973437478),(1683,126456051392551),(1688,8265123242997524987979),(1691,9150620988537844391975),(1703,224306882388040),(1705,8523413693231168536719),(1710,1121530463808970936),(1721,8486484144393913065499),(1724,29319882544347378251866159),(1736,96768164479022),(1737,14630527069),(1738,96768433111086),(1739,29319735037954830299922472),(1740,927827290380312637),(1741,1121528813870096557),(1742,10469515325),(1744,136345952133207),(1751,100065759207481),(1752,8486466127797655748697),(1754,83568722632727),(1756,1040432130646196270),(1764,127005942538409),(1765,12282282041),(1776,1080992567254687822),(1778,109411734719758510718410799),(1784,108203104088588605979025455),(1795,927827291655610446),(1802,1532018),(1803,8486470663288825249975),(1808,9150666051479267893455),(1822,596757829619378413292138127536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2527455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a020c1fd0245 0x10e5d48b4b07ae 0x126a027cba3073d 0x20e1dd866902d2) (w 0x8cc0288b1d01b5 0x6bc04784dd0596 0x137c65482c68117 0x107a03ec07d14ae)) (q (w 0x3411f84bf0342 0x3c0368019014a 0x10ac2138346811b 0x33c1c780b1018b) (w 0x249424484ad07ca 0x1eec3e9808d0e9a 0x17ac2968381023e 0x1b9c668408d8abe))) (q (q (w 0x15641da83e90b06 0x8fc27b81b7069a 0x157c00c800d023e 0xc406240b1801e) (w 0x122425683e5019e 0x14b41c087c106e2 0x157c058874d0bd6 0x2a2018c0a500da)) (q (w 0x234018800f0bd6 0xa243aa40318ea2 0x1c042ad81d10e8e 0x64006808f0c5e) (w 0x236018800f00da 0xfc1e286b1038d 0x233400480ed01b6 0x2345468bdb169a)))) (q (q (q (w 0x47c26f85c90192 0x2940368019001a 0xeaa01fc031001e 0xcfc0048043076a) (w 0x2e402540438032 0x18bc07d8c090efe 0x101436a8bc90802 0x264402985b90bae)) (q (w 0x23f402785150fa6 0xe043dd87d90012 0xaf42898019001a 0xc401f86f5023e) (w 0x23411f874d00da 0x143a025c00f014a 0x1b541508d5d0d1a 0x13c4c880530b72))) (q (q (w 0x12c3a3800900b6 0xfc28a80310032 0x8fc3a6851300da 0x12e00780a5011a) (w 0x1f643e98c090efd 0x2dc08482c90f76 0x1b54040868d0c5e 0x14c1ee85d7080a)) (q (w 0x98c07d86b11322 0x12c2f381ed0466 0x1bd4046823f0e9a 0x3408f803f0a2a) (w 0xc4007806d014a 0x1b0c24940318ea2 0x1dfc393887f0c5e 0x1f4c070830900c6))))) (q (q (q (q (w 0xa408f87bb0f52 0xfe2e4800d0bd6 0x93c08e85d1045d 0x2c4084813f13ea) (w 0x64070800d023e 0x3c0368083007e 0x20c2e48031014a 0xfe01880a5001e)) (q (w 0x26ec37185d9045d 0x29e467586591746 0x157c28a85f50086 0xeec01f806d0032) (w 0x3c018800d014a 0x1d1454681c6807f 0x34014811f09be 0xeec52480170e46))) (q (q (w 0x294007803f0062 0x4bc2b589a0802f 0x5c14881c71aba 0x2941dd87231492) (w 0x3408f8031007e 0x183408a400d801e 0x108c3ab842505ee 0x18c41728051083e)) (q (w 0x3e00682570352 0x5e3a6800d00bd 0xc6380806d001e 0x1d3401883ad06d5) (w 0x1d5c380806d001e 0x10843678314801f 0x1a6c006819f084a 0x1b434e800f0706)))) (q (q (q (w 0x1ef40b788bc8063 0xbdc6ca860d034a 0x107c2118153084a 0xb9402880fb0bd6) (w 0xc40d4813506fe 0x3c1c18701001a 0xc6006851900da 0xfe68080dd1c0d)) (q (w 0xd243c480dd0665 0x114c01f80cf0992 0x1ab405786c9033e 0x3428c404380ee) (w 0x11942098c468097 0x1a0c025819f0086 0xc43a6800d015e 0x1b400787010a5a))) (q (q (w 0x1a64252874a8063 0x21c18c81d5172e 0xbdc18a84cb0962 0x178c21085ab0466) (w 0x1ab421283f10bb6 0xf1c03b819f08a6 0x1bfa029c00d13a6 0x14a02fc477119a)) (q (w 0x1a6c17280fd0a32 0x3c1c1870113a6 0x1b434e800d0062 0xb942ec841e80a7) (w 0x14c0d485430f42 0xc426f800f00da 0x67c01f8452801f 0x340078519001a)))))) (q (q (q (q (q (w 0x353c0d98200807f 0x317421580430a0a 0x1b2401f83ad08fe 0x3c3a68355015e) (w 0x1c04006803109be 0x17c15d400f80da 0x3434e85f90352 0x1d4400787568063)) (q (w 0x10944be84da801f 0x385c37583c70842 0x219c0e883bf0e12 0xfe26e8233045e) (w 0x3dc01f82d5088d 0x14406d8b1d03e6 0x23c11988670596 0x3408f84dd0b8e))) (q (q (w 0x3c38081af00da 0x168405e8108807f 0x14e07b811f0dd6 0x5fc16f80b9107d) (w 0x5ac02984e1088e 0x3f403d818b03e6 0x144117822b01b6 0x13742e382cb0466)) (q (w 0x23c32f8701035e 0x34007811f015e 0xfe01f85c300da 0x10bc3b280dd0489) (w 0x1f3c395847f08a6 0xfc3a6800d023e 0x5e01f801680a7 0x974217829d0ce5)))) (q (q (q (w 0x8b4275812d03fa 0xeb426e85c708fe 0xfc3a68029002e 0x5e0078053035e) (w 0x3c00681ab0f79 0x140c33b825280bf 0x13ac059817310ba 0x7f41d783ad08fe)) (q (w 0x6bc05784dd0b8e 0x170c43f88a500be 0xfc3a68053002e 0x1d5c0078029023e) (w 0x624089400f8ea2 0xf1c3b48686802f 0x5c01fc9d30012 0x122462e86c9115a))) (q (q (w 0xf9c00687bd0f82 0xfc62e87e280a7 0x24fc08286c3114a 0x1a1c1f982d5014e) (w 0xfe006811f0012 0x8cc14188990591 0x1ce405381d10542 0xfc00186f106ae)) (q (w 0x1c041f3851500a6 0x18c2001c00f00da 0xc01fc28d0b36 0x9a001c00f00da) (w 0x5e007806d002e 0x18c40f585651aa5 0xc00680170352 0x1d1a00bc00f00da))))) (q (q (q (q (w 0x67c02184250452 0x1c04057804b0d06 0xc00b800d0e9a 0xe007806d007e) (w 0x1c040d7851508d9 0x34001800f023e 0xc2001c7510eae 0xfaa007c00d08ee)) (q (w 0x13fc41183991bc2 0x1d543ad84070dc2 0x3438085eb0ea6 0x5e036800f0e9a) (w 0x47c3eb83d10fbd 0x187c3a04027801a 0x3841198747004e 0x1a744e982bb058e))) (q (q (w 0x101c370806d0006 0x3400b808f0d1a 0xac23d8410804f 0x103c493801301fa) (w 0x1d2c3a782fd0fba 0x1b0c35c86ab0a4e 0x4e20386e100ee 0x1d52015c00d0e95)) (q (w 0x34009802b1046 0x1d4c3ad84070dc2 0x1f8c25082068027 0x15446d886108087) (w 0x10e20b804305fa 0x5c01380130e99 0x149c004401380da 0x4e0098756802f)))) (q (q (q (w 0x113435e833109a1 0xb72013c3bf0e12 0x8bc025c2330212 0x120c0e54053823e) (w 0xc2401386830e4e 0x17ac3d487a706c6 0xa408f844d001e 0x7e2007c0030026)) (q (w 0x13943a085010ad2 0xde426a81b30362 0xbf407081090eaa 0x1d1c2f587010056) (w 0x1b843a68003023e 0x2bc3938407134e 0x1422007c753001e 0x2b430f801395a2))) (q (q (w 0x1a0c3a78741053e 0x384013c747015e 0x3c001806d0e02 0x17e28a800f8eae) (w 0x1c9c047862f0481 0x38403b86c3015e 0x17c007855f0e8e 0x7c2fc400f8006)) (q (w 0x3436685a10576 0x1d04070800280bf 0x3c2e38747053e 0x1d02007c7010eae) (w 0x1a0c257829f01c2 0xc3a383d3015e 0xe3ab800f00da 0x19fa007c0990eb5))))))) (q (q (q (q (q (q (w 0x94420d82a11af2 0x1ef468f87c480c7 0x2254066407b801a 0x137c2a480fa8103) (w 0x1e841a581a90706 0xc28980290e8a 0x21e34e803a8107 0x1f5440982930ed9)) (q (w 0x1a0c364862d0f86 0x21c3a8408d823e 0x12cc031408780da 0xc2434186c90e4e) (w 0x1e9c3d887ab0f72 0x34014811f0f52 0x2962fb80da80c7 0x1545f883ed0d29))) (q (q (w 0x94415085bb0b22 0x14e41a082a30b5a 0x202c3cf880d028e 0x1f0c3ea87e51026) (w 0x2bc3938715023e 0x1c2420389a70dc2 0xa0202ac00d077e 0x1d0414f861f15a2)) (q (w 0x2bc3418755028e 0x1d1c054c08f0c5e 0x2a405e80a4815b 0x9400287010e8e) (w 0x18c2f580550eb6 0x37944064055810e 0x1f943ff809f0f3e 0xc08f87c30faa)))) (q (q (q (w 0x269c05787270d06 0x184a04fc00d080e 0x1d3404f875b085a 0x21c031805500be) (w 0x28c13c4055801a 0x28ec195831280c7 0x213429e858706d2 0x30436d851704c2)) (q (w 0xdfc17280fb0f4a 0xc00685490a86 0x18a043c1a90bd2 0x150c172841f06fe) (w 0x21c26f884d06aa 0x3408f806d0352 0x25f202ac00300aa 0xb7443383c703a2))) (q (q (w 0x3740bb810902da 0x18e1df8709023e 0x17e402880fd0cc9 0x6142f5865f01b6) (w 0x1b2403185af017a 0x343a38309011e 0x1543ad870100da 0x37404640558ea2)) (q (w 0x9c02a8063815e 0x156380806d00aa 0x14d2043c3cd0819 0x384380811f0212) (w 0x1563ad805501ca 0x1d02046c0990e05 0x1d5204cc74f0e0e 0x1943a387530486))))) (q (q (q (q (w 0x20c06d87510e7e 0x1c0420389a70d06 0x2f402a80af0d92 0x27e07080dd0bd6) (w 0xf0421085d91129 0x102403988970a16 0xf6417280fb01b6 0x274c35980b7058e)) (q (w 0xe0c041800d0062 0xc070806d0d3a 0xc6c03240a380aa 0x2dc06d873f085e) (w 0x1a7406e80090ea2 0x20c04f874d00da 0xfcc051805501c2 0xda451b808880cb))) (q (q (w 0xd407d86b11b36 0x2cfc08880db0792 0x13dc2fc80b90a26 0x340c280030012) (w 0x340c284f6806b 0xda423085cc8113 0x137c29d8aa50662 0xd40448513037e)) (q (w 0xc070811f01ba 0x194006806d00aa 0x1d4c25c860e806b 0x17c3a6802b0113) (w 0x17dc06d80dd017a 0x1b40c280350bd2 0xae00680e100ca 0x10943c485710f15)))) (q (q (q (w 0x17ac3a381770da6 0x119420386e104ca 0xd602a802b00da 0x16ac49f81090b75) (w 0xd426c84251706 0x39408f80af0e4e 0x1d4402a802b00da 0x47c077403581ca)) (q (w 0x1b434e88cc80cb 0xac25d8064813f 0x1ca051c751006a 0x1acc49680fb142e) (w 0xe0c0018031089a 0x16ea018c05500da 0x17ac2c687e30922 0x345c27387e9029a))) (q (q (w 0x8bc04080fd09fa 0xde41198249034a 0x20fc3b382b90be6 0x1ef43e787e70f02) (w 0xac036800d023e 0x1c9c34180350006 0x1b84047862f015e 0xd60518055080e)) (q (w 0x12041ae83770305 0x2ffc2ea82c71402 0x14c0d282330332 0x24380837905ba) (w 0x3404f868701b6 0x17ac051869d0706 0x1b40018109057e 0x14e08f802b00aa)))))) (q (q (q (q (q (w 0x1dfc3e983610219 0x35ca039c11f0f76 0x74403d85091a3e 0x20411580fd09fa) (w 0xb740d28233045e 0x47c084807306f2 0x1d34001802b00da 0x1dc36184070dc2)) (q (w 0xd4051803100aa 0xc602a808300a6 0x1f943c080570fc5 0x155201ac00d0f7a) (w 0x93c2ef822b0412 0xe2c2f840538006 0x8cc01a8053084a 0x17c3a6807305ba))) (q (q (w 0x47c2f5893f0212 0x17e202bc0770d86 0x1b342fb84f70ade 0x206006803100da) (w 0x20e405879f0c71 0x27e3f2847d0f01 0xe63c482fd0071 0x3f401c847d0105)) (q (w 0x14c212809f1b96 0x1d3408482dd0466 0x101c370811f0102 0x1b402b8701001a) (w 0x20602a802b0062 0xa7c11581d10f31 0x109407e81790072 0x23c3178053045e)))) (q (q (q (w 0x17c3a680350096 0x47c02b87010102 0x1b402a80310056 0x17ac0568700806b) (w 0xe6018806d0056 0x160a025c0730e99 0x2a403d40578ab2 0x78c2d585dd09fa)) (q (w 0x285c11581d100ae 0x8bc22b89f501fa 0xb740d2823300a6 0x1d34025810906f2) (w 0x1b84361803900be 0xc08f840700ee 0x1b402a80310056 0x1442054035806a))) (q (q (w 0xf2432f80db0896 0x4ec04780fd119a 0x342f584df1342 0x1542f485130062) (w 0x19a018c003006a 0xb640324039800e 0x14e02a802b00da 0x4ec1bc853b0689)) (q (w 0x47c02581090b92 0x1dc3618003001a 0x28f4226820e8097 0xc4001804b00a6) (w 0x154015803500da 0x18c018c5150057 0x945658cba806b 0x107c21083c70406))))) (q (q (q (q (w 0x1dc36184d9084a 0xdec14f8012804b 0x943e18787097a 0xc408f8701006a) (w 0x4e03680af0d06 0xc401a8da109b1 0x4e3a880130e9a 0x963ad808d0e8d)) (q (w 0x4e00980eb0e02 0x1ce40858479129d 0x694119822f0bce 0x47c084837905ba) (w 0x4c38080030abe 0x262025c02b00da 0x14e3a38755028e 0xc400987010096))) (q (q (w 0xac01f802b0abe 0xd4013401380da 0x9e380803100da 0x1c0401380eb0049) (w 0x940298012804b 0xac28a855f0e02 0x10bc1d386508027 0x1b0c1ff843f0872)) (q (w 0x12241f280cf071e 0x1f1c03b83430ec6 0x1f0c3de87c101ba 0xac018855f001a) (w 0x179c23c8738801b 0x1d40d28233058a 0x157c37a870104a2 0x1a0c001806d0056)))) (q (q (q (w 0x34012c013015e 0x1d1c3278096801b 0x1c042af8029004f 0x3401580130062) (w 0xb7416d8472801b 0x4c3e187c102f2 0x3408480310e02 0xa40138025023e)) (q (w 0x1c04009802b0abe 0xb8c07d400d8062 0x179c39c402588f2 0x8cc08f8162804f) (w 0x3437a8025004e 0x4c015806d0e02 0x51c03840038006 0x1d5409481a70c5e))) (q (q (w 0x1d1c16e8379011e 0xc2af87010052 0x3407081090056 0x3613d8003823e) (w 0x4e40583590931 0x2032013c5ef0005 0x78400140138026 0xae0f380028053)) (q (w 0xa018c2b10005 0x32c00140358bda 0x12e0638002807f 0xa029c28f0005) (w 0xa5400140558176 0x17e061800280af 0xa031c2970005 0x325400140659c2a)))))))) (q (q (q (q (q (q (q (w 0x1c6159800280db 0xa039c1e90005 0x55400140758516 0x20615b800280f7) (w 0xa041c8f70005 0x173c001408d923a 0x26659a8002812f 0x327a04fcb670005)) (q (w 0x1a14001400d801a 0x29663c80028147 0xa054c1f10005 0x22a400140ad8f46) (w 0x2ce62080028163 0xa05bc39b0005 0x1b7400140b9926a 0x2f619680028177))) (q (q (w 0xa061c4ab0005 0x17400140c58aae 0x31e12a800280bb 0xa010c0210005) (w 0x23c400140c9833a 0x3360a780028197 0xa067c2190005 0x36400140238046)) (q (w 0x35611b800281a7 0xa06ccb730005 0xaa400140eb85a6 0xe1b7800281db) (w 0x1f6c40781270f19 0x1d3425c838a820b 0x42614c8062820f 0x42e06683391291)))) (q (q (q (w 0x335c52f809915d5 0x40455b40998cde 0x200c27884d506ca 0x1ebc3f188091002) (w 0x2bc364808f0d1a 0xea087c4070dc2 0x96411741138122 0xe0c036819901f6)) (q (w 0x13c22d83a0822b 0x3ac065411f89aa 0x122c25640eb80da 0x4a6256874e8247) (w 0x28c353412d927e 0x1742b08143003e 0x9c01a801f936e 0x38c316405d819e))) (q (q (w 0x43e08787d28147 0xe3a097c4371041 0x4be1e6812f0686 0x13b42b380a3021e) (w 0x2bc364874d038a 0x86a051c0cf006a 0x1f9417e8335079a 0x1ec440587ff101a)) (q (w 0xefc46887090146 0x9c01a874d00ba 0x3382051c065019e 0x3435341318916) (w 0xea006c0910226 0x4c43c1403b8de2 0x44e3fb87f10fc2 0x48e3f181230f01))))) (q (q (q (q (w 0x36440778735018d 0xeb43ab80c90f2e 0x1b0c089826f0246 0x96c04b80ad00ee) (w 0x12c02f80090312 0x33c01d80a700aa 0x111201dc00d0066 0xf3420784e50b8a)) (q (w 0x101c03284d50dc2 0x202c17e87ff101a 0x1f9401a80ad8fe6 0x9c006803b1026) (w 0x97a006c0a3019e 0x70c042403b885e 0x32c0ca826b01f6 0x6941c28748810b))) (q (q (w 0x33429480850216 0x114c1d285190e82 0x3740bb893f084a 0x3406d873f01c6) (w 0x9c35380350076 0x1bc403280cf0e9a 0x9c096874c810b 0x33c0428055014e)) (q (w 0x362042c75100ca 0x45406d40a38176 0x32605c8738818f 0x99416e802f0fa1) (w 0x18c14c80c90466 0x9c01980cf01b2 0x2ec3788751018e 0x1ada017c00d010a)))) (q (q (q (w 0x2c4208ac0cf0032 0x77c25881a50326 0xcc0678035022a 0x8cc02f804b014e) (w 0x17c06480eb00ca 0x214013802f0096 0x1c4054400d801a 0x7e067801e805f)) (q (w 0x8340d183910e81 0x23c346801f01c2 0x39c01a8407134e 0x3662042c00d004e) (w 0x36c16e8051096a 0x1dc356874d0f3a 0x6941f784d0822b 0x1e7408a809d074a))) (q (q (w 0x394070820d0086 0x1ae4066874d01ce 0x33c01a801f00ee 0x77c072809c8087) (w 0x15c08581a50cde 0x33c01a801f014e 0x1d6c1068394803f 0x21400f8043084a)) (q (w 0x7e0328027001a 0x3ca021c0e50019 0x1a3413b82c90466 0xdb43a74057811e) (w 0x1d12042c5371b32 0x1d54070808500ae 0x269c07381a30eae 0x7c01a8027080e)))))) (q (q (q (q (q (w 0x15e032800d0d4e 0x2166cc82770ecd 0x654015810906f1 0x14a404a80fb034a) (w 0x2143c94095819a 0x1d2404a83a5096a 0x39437f80db00a2 0x15c06680e10132)) (q (w 0x1a9c01380770d5a 0xd400f80cf001a 0x15e073800c803f 0x12b439983430141) (w 0x1e144368390812b 0x1f4c1a8877e8133 0x9da04ec7d90f9e 0x1d02050c7711242))) (q (q (w 0x21404c80a106a2 0x274021808f0d1a 0xfc02a805700ba 0x10e01a801f014e) (w 0x1ed43bd83510f55 0x15402e80430f5e 0xd400f80a7007e 0x10e12d8008803f)) (q (w 0x190a02bc645045d 0x17614c8379034a 0x364411381a50059 0x36c0cc809e805b) (w 0x21600f86f10196 0x18c14c8535032d 0xd400680e50066 0x2143ad801f00ca)))) (q (q (q (w 0x28600f86f10146 0x17c02180530461 0x33600f80a10096 0x5e02f804b002d) (w 0xfc06780910d6d 0x6942e540918096 0x77c04181890336 0x33c01980170122)) (q (w 0x33404b803f014e 0x284025805f0086 0x1741024097803e 0xcc031829901c2) (w 0x9c3ad803500ca 0x25c04280c1001a 0x9406c400d803e 0x7c378800d0052))) (q (q (w 0x624016400d812e 0x17c02180530196 0xcc05381df0096 0x5c048808f0d1a) (w 0x194006803f019e 0x3141184017803e 0x12c02f8043002e 0x3600f8097001a)) (q (w 0x1d2200bc0a3003d 0xcc064823305ba 0x31c00b80630532 0x2ec006801f0de2) (w 0x12c40c485b6802f 0x10c119823101b2 0x2440ef80c901d6 0x5c053804b00be))))) (q (q (q (q (w 0x34013803500ca 0x3600f8033019e 0x18f200bc541032d 0x1dec46c87b1092e) (w 0x16543e9401f8f72 0x25f2012c6270faa 0x4343e94029811a 0xf142258af6805b)) (q (w 0x1ac402684850662 0x137c02380bd01f6 0x10e006803500ca 0x1b4011c02300c9) (w 0x99c1744047801a 0x19406981b900e2 0x33c0068047037a 0x14c07c802280a7))) (q (q (w 0x33dc10f4053801a 0x3740ac83bf1b6a 0x38428c87450eb6 0x176067874d0d4e) (w 0x229427688890c05 0x1743a6802700ee 0x1d1202ec0cf0d4e 0x3940ae8071843a)) (q (w 0x5c14c806303a2 0xefc314852b01fa 0x3d402e803509be 0x11c06780d300a6) (w 0x18ca00bc065001a 0x17c025800d00da 0x3400b8023008f 0x38c01b8750802f)))) (q (q (q (w 0x33c3a680df01ce 0x1dc45286be8047 0x18742684053804e 0x19ec1e184570bbe) (w 0x16400480e504e2 0x384013807505ce 0x5c25486a700a6 0x3d403680470046)) (q (w 0x3406780d301f2 0x1ea43ce822280b3 0x21638f874480bb 0x12c2038c2d700e1) (w 0x21449080710082 0x7443ab80e500ba 0x14c070805900c6 0xefc07e86f90c52))) (q (q (w 0xd426f86fb015e 0x1d3400b85c309c2 0x1b402386a70952 0x3406780d30046) (w 0x99c059401780ca 0x5c07c804301ea 0x204012801e8047 0x198c3d7401f8532)) (q (w 0x18c0e880290002 0x23c33885ad003e 0x63a683bf0e12 0xa6404082dd0409) (w 0x13f45898474803f 0x18c0e88a91043a 0x336c072815d003e 0x137c04786710002))))))) (q (q (q (q (q (q (w 0x1d6c3538035004e 0x1b40268d9501fa 0x10c01180cf01a6 0x3406980f9008e) (w 0x60328017019e 0xd44db84df1aa5 0x33c069806d1b72 0x19400680010352)) (q (w 0x1ea417f87d88003 0x2d2006c7d70fbe 0x16940be812b0282 0xc436c8268802f) (w 0x101c460818c803f 0x9601882688047 0x16b408081db0b25 0x1c240e9817d002e))) (q (q (w 0x40c21d831f077e 0xa620386e11be2 0x252411082330165 0x169401481a5002a) (w 0x40c21d83bf0c52 0x101c3708df109fa 0x4cc18640158ace 0x3722014cc35171a)) (q (w 0x1be4020403184c6 0x10605784dd0b8e 0x115408b84ef0841 0xb5c6bc84668087) (w 0x229425986af0b3a 0x106c057871500ee 0x11e2d6808f0d1a 0x11c1bc8b230961)))) (q (q (q (w 0x11e03b88a506ca 0x1b12026c22500c5 0x8bc350811d01ee 0x17618885a080b3) (w 0x4036c06701b5 0x7dc441835a80e3 0x2032040c74d114a 0x317444440858caa)) (q (w 0x41445285c71b32 0x23649f830100ee 0x22021c043079d 0x25e0298091960e) (w 0x28600080ed0c11 0x91c0b581251b2d 0x14406e8023031e 0x1d5c1d78329014a))) (q (q (w 0x1dc45280af0e9a 0x28e0fe808f0cbe 0x9c05180411019 0x6bc1bc84b1006a) (w 0x25c3ab80a10e92 0x14c27085c30002 0x1d72020c0531396 0x1a2c11d877306fa)) (q (w 0x197c69384d6812f 0x1d5c06d8051011e 0x12b2020c0410002 0x2863ea87d302e2) (w 0x12b42e382ad0f09 0x1d3449f81050142 0x15405380530cae 0x40208083007e))))) (q (q (q (q (w 0x2dc01a807c8083 0x640008b070012 0x4045809080fb 0x14c3a487570032) (w 0x10400c80830082 0x19c052404180a6 0x18240064053800e 0x29542ba400d89be)) (q (w 0x10602080010e92 0x1ac06d406787a6 0x1040008067011e 0x144165808e80cf) (w 0x1ae06d874914aa 0x154053808d0001 0x82045c067007e 0x2404580218cae))) (q (q (w 0x19c025803f00be 0x13f421440418082 0x1f5c0e681650206 0xcbc00040678f52) (w 0xd426f82bb0117 0x16ca046c0270082 0xab41c2859f0a96 0x24fc22983a50e82)) (q (w 0x1cfa051c0af0e4e 0x1d2401d80a301ba 0x137c0df874d014b 0x149440640b3806a) (w 0x2cc3f287ff0f3e 0x1d3401a84df037e 0x1040008027011a 0x1b6003806c811b)))) (q (q (q (w 0x1f943d880851015 0x4036808c810b 0x1f4c20687d8811b 0x107c05183c70f9e) (w 0x37449f838b084a 0x23401380010cfa 0x1bea051c751006a 0x4bc0e240b38236)) (q (w 0x1d4403b88a5021e 0x137c051874d0166 0x159c0008027006a 0x842046c08d0082) (w 0x1d34005874d1a06 0x1465d85a08147 0x22c05240b5804e 0x1d3401384df0082))) (q (q (w 0x2340008035016a 0x2941ef80a2814b 0x2340008027016a 0x2c316408d8ea2) (w 0x1f9405688128017 0x2c402686c48147 0x144c01e80ef0792 0x2401880431342)) (q (w 0x401c80db0576 0x1d2a018c0db0082 0x11a201cc75b008e 0x1f9440687ff1a62) (w 0xaec17b84e10072 0xe602883d30b42 0xe201eccd900c5 0x406d803100a6)))))) (q (q (q (q (q (w 0xd401384df0ace 0x1d32018c041011a 0x74437280398112 0xefc384855b04ca) (w 0x137c000813b00b2 0x1040468035004e 0x2c3a640438062 0x10c03b88a50ea2)) (q (w 0x1d2a018c0270062 0x137c09d83cf0072 0x1fd449f80aa8073 0x1d5406e87e10fe2) (w 0x1dc452862d0016 0x168401c8c4b0146 0x36c028801d0036 0x137c0138031000a))) (q (q (w 0x16020808d006a 0xc9a005c2f70ac5 0x1d6c3a8873f1b26 0x74c1928016803b) (w 0x1f640e68165094e 0x1b7c3ea87a90fae 0x1a3a018c3bf0e12 0x4f44ac80630342)) (q (w 0xde4011818f0532 0x5a01cc08f0cbe 0x10641f28df1063a 0x1d3c3a98d930ac6) (w 0x1c9c34687550e8a 0x23c1df86df015e 0x18242e180310ea2 0x5e06d805109be)))) (q (q (q (w 0x1d14693865d0005 0x10e047867105ae 0x10c258803911c5 0x5c00487490c82) (w 0x9c58380db00a2 0x4304808f0d1a 0x137c02080050ace 0x5ec0314017806a)) (q (w 0xe62c18175038e 0x29e45d183750a3e 0x5a2023c3171566 0x11c026c2ef089e) (w 0x1d403c80d680a7 0x29e467580471566 0x73c1d2804d062e 0x137c045800101de))) (q (q (w 0x52407f40478082 0x59c0fe89210a6e 0x12c41bc8023031e 0xdd428f85b301f6) (w 0x29e40158ab31746 0x9d40268053062e 0xc402380dd127e 0x159c00085c30116)) (q (w 0x1dc45284df0082 0x9c028808f0cbe 0x2c1c06d800900d2 0xae0028035002e) (w 0x4600881750b05 0xe5c008806f00c5 0x61c32082990b1e 0x1a3426f838109c2))))) (q (q (q (q (w 0x2c1c1df8709011e 0x3fc0a2403181b6 0x5ac0a489591a6e 0x8c0c788e303fa) (w 0x190402183e30962 0x1a401580310e92 0x36c02880270012 0x23c346865f160e)) (q (w 0x10400080170e9a 0x272c01a80050702 0xc1e94017800a 0x3f400080db00a2) (w 0x36411582330462 0x272c0028017160e 0xfc02e4003800a 0x49c3c2400580be))) (q (q (w 0x24fc25687ff002f 0x1f4c30087d88047 0x5a015c7d50f9e 0xe2c2128af907c2) (w 0x1b0c015893f017e 0x29c01f805500ee 0x48c04a80168063 0xac018874d0d26)) (q (w 0x29c01a80770d86 0x5e001803f00aa 0x1b0c05f81290225 0x20c001402b80ee) (w 0x28200bc017060e 0x154053874d0046 0xe00b8003007e 0x5e0e4802501f5)))) (q (q (q (w 0xba011c07b0a36 0x5c012c03301f2 0x1c400e851b0046 0xc0718001004e) (w 0x22c013801c802f 0xd426f8033002e 0xaea00bc00301c6 0x40368017004e)) (q (w 0x114c07489cc802f 0x1dc28c87510102 0xcc0598000803b 0x1cfa011c00309be) (w 0x8c042803b01c6 0x5c3a68027003a 0xc01a80010066 0x21c3ff4017816a))) (q (q (w 0xdc01387e5127e 0x38c01a80df0eaa 0x5e00180170e9a 0x2c2d0401d8106) (w 0xcc0008005006a 0x5c01f805f0006 0xd40154005803a 0xfc02a8005127e)) (q (w 0x17ea002c017014e 0x229412384250cc2 0x2a2005c9d500ee 0x271409e801f0532) (w 0x1c9c0058013101e 0xcc3aa893f015e 0x20f4078875a8017 0x4da009c2470d8e))))))))) (q (q (q (q (q (q (w 0x349c0058013185e 0xefc36f8077114a 0x182401380330eaa 0x38c019800109be) (w 0x144e580df006a 0xd3c28e400b8006 0x9402d80fb073e 0x10941d28009008a)) (q (w 0x9b44e5838b08a6 0x5e46180da8027 0x37c49f83810026 0x2c00289cb004e) (w 0x231408f40138006 0xe2c22986c7074a 0x4c00b83bf0dbe 0xe0406f893f0016))) (q (q (w 0x38c4e580270eaa 0x2e0018005006a 0x1d4c229856d1be1 0x1d14693818f0ea2) (w 0x1b7c047865f0eae 0x28aa009c93f077e 0x441ec80630bfe 0x1c019841f0d1e)) (q (w 0xbdc4ca80d08023 0x44363844309aa 0xe2c2298425074a 0xcc3aa83bf0dbe) (w 0x202c3cf80148023 0x14400980110f62 0x2c06f893f01b6 0x137c3aa8609004e)))) (q (q (q (w 0x407189cb006a 0x2e00280030066 0x2c01f86570105 0xf343bc400b800a) (w 0x463d887ff0eda 0x42009c0df1399 0x137c2c782f70652 0xd400080770d72)) (q (w 0x38c019800b0e9a 0x10a2008c0270006 0xf342128d030126 0x1ffc090876d09fa) (w 0x1ec4329879f026e 0x563a680770d72 0x4400a8013020d 0xd401980e3004e))) (q (q (w 0x272c001800b0002 0x10bc1b34005800a 0x1b243ff87850ed6 0x24fc07180af095a) (w 0x14053803f00aa 0xe001800b0e9a 0xb72002c1ff0fbd 0x46119800b9b3a)) (q (w 0x1d22009c76f0fbd 0x25c3a240158016 0x766d7800a802f 0x7e00180e10e92) (w 0x122011c0270135 0x28f4011820f08a2 0x9343ad4023889a 0x1b407080230016))))) (q (q (q (q (w 0x52011c73f07a6 0x38409d80590466 0x426f800300d6 0x3e007800a802b) (w 0x8c00a874901c2 0x40018035003e 0xe2011c091002b 0xecc54085fb061e)) (q (w 0x27542a783d900fe 0x96003844d147a 0x13f43ab848f0b49 0x4c3d4800d0fae) (w 0x1b7c012815d0016 0x14405783bf0e2a 0x401480db01c2 0xc00a803509be))) (q (q (w 0x163c033400d8046 0xf3429184f505ee 0x43ce80270fa6 0x1b7c03b86b909be) (w 0x74001874d077e 0x3401a800301c2 0x1ea400287648027 0x76070800a800b)) (q (w 0xc009815d000a 0x38f2002c00d0e9a 0xecc71089f70522 0x242a780b70172) (w 0x137c000807d160e 0x71a006c0270006 0x4e1e58723109a 0xf4c009801100b1)))) (q (q (q (w 0x38400084df00d6 0x58401e40138006 0x1bbc08889f704f2 0x1cc06d809f0456) (w 0x340098023000e 0x401a8015000a 0x8cc00e8748800b 0x7c06d801b045e)) (q (w 0xc0728003000a 0x1e0738002800b 0x360418005800a 0x15ca009c0570455) (w 0x1dfa00ac15d14aa 0x111c009401b805a 0x44002805f0096 0x4600280550e92))) (q (q (w 0x1fd2009c1191341 0x200200ec7f70aee 0x7404a88030aee 0x3f40e884fd0dca) (w 0x8bc061822b0d8a 0x2c36187090466 0x27406a887f077e 0x4c02a803f014e)) (q (w 0x1400f8011001a 0x2e000803509be 0xfc02a800f0139 0x1401a800b014e) (w 0x3600d87d08017 0x39c00180e50015 0xabc006400b8006 0x23c361868d002e)))))) (q (q (q (w 0xfc053808310fe 0x64041400d80aa 0x2c000800d001f 0x262006c0050006) (w 0x1b7c0b287450e66 0xefc27e86c30d1a 0xcf43a6887f011e 0x18453a8307009e)) (q (w 0x29c00080830116 0xeec0028055007e 0x137c0058003001a 0x14005800f006a) (w 0x8400a4007800e 0xfc02580010012 0x1c005800500be 0x1844a181e48003))) (q (w 0x401a80830776 0x1c00580050006 0xc072800301ce 0xca) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h55 h59 h61 h72 h75 h79 h80 h95 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2527455 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4127,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R u63 Z3246 63)⟩,⟨(R Z455 u75 75),(R Z1469 u61 61),(R Z2324 u111 111),Z3613⟩,⟨Z926,(R Z1769 u33 33),Z2653,Z3831⟩,⟨(R u82 Z1120 82),Z1958,(R Z2908 u119 119),Z3949⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4160,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1366 u59 59),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3323⟩,⟨(R u80 Z608 80),(R u62 Z1504 62),Z2359,Z3661⟩,⟨(R Z969 u81 81),(R u34 Z1810 34),Z2693,Z3864⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R u125 Z2955 125),Z4028⟩⟩,⟨⟨(R u65 Z237 65),Z1404,Z2242,Z3458⟩,⟨Z652,(R Z1550 u126 126),(R Z2457 u16 16),Z3738⟩,⟨Z1027,Z1855,(R u125 Z2735 125),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1217,(R Z2059 u72 72),(R (R Z3017 u114 114) u126 126),Z4055⟩⟩,⟨⟨(R u79 Z344 79),Z1428,Z2271,Z3546⟩,⟨(R u80 (R u79 Z807 79) 80),(R Z1631 u16 16),Z2594,Z3789⟩,⟨(R Z1072 u81 81),Z1905,(R (R Z2801 u114 114) u126 126),Z3923⟩,⟨Z1262,Z2103,(R Z3121 u123 123),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1323 82),(R u98 Z2163 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R Z509 u66 66),Z1478,(R u62 Z2332 62),Z3617⟩,⟨(R Z941 u17 17),Z1780,Z2664,Z3837⟩,⟨Z1132,Z1971,Z2912,Z3955⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1389 u95 95) u123 123),Z2226,Z3333⟩,⟨Z625,(R u62 Z1513 62),(R Z2378 u126 126),Z3683⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),(R Z2697 u114 114),Z3874⟩,⟨Z1186,Z2014,(R Z2962 u123 123),Z4035⟩⟩,⟨⟨Z247,Z1411,Z2253,Z3493⟩,⟨(R u79 Z659 79),(R u63 Z1560 63),(R Z2461 u16 16),Z3758⟩,⟨Z1039,(R Z1877 u33 33),(R Z2749 u119 119),(R (R Z3903 u8 8) u72 72)⟩,⟨(R Z1231 u72 72),Z2067,Z3091,Z4061⟩⟩,⟨⟨Z406,Z1433,Z2277,Z3561⟩,⟨(R u80 Z815 80),(R (R Z1654 u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨(R u18 Z1077 18),(R u34 Z1916 34),Z2872,Z3929⟩,⟨Z1273,(R Z2114 u97 97),(R u127 (R u125 Z3163 125) 127),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1331 82),(R Z2191 u59 59),(R u63 Z3271 63)⟩,⟨Z521,(R u125 Z1491 125),(R u62 Z2339 62),Z3632⟩,⟨Z952,Z1792,(R Z2673 u50 50),Z3849⟩,⟨(R Z1155 u55 55),(R Z1984 u55 55),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2231,Z3341⟩,⟨Z638,Z1527,(R u63 Z2388 63),Z3716⟩,⟨(R u82 Z998 82),(R u98 Z1836 98),Z2710,Z3880⟩,⟨Z1197,Z2028,(R u62 Z2972 62),Z4041⟩⟩,⟨⟨Z300,Z1415,Z2257,Z3517⟩,⟨(R Z694 u16 16),(R u63 Z1571 63),(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨Z1052,Z1887,(R u62 Z2762 62),(R (R Z3909 u8 8) u72 72)⟩,⟨Z1235,(R Z2086 u33 33),(R Z3096 u59 59),Z4068⟩⟩,⟨⟨(R u1 Z423 1),Z1441,(R Z2300 u61 61),Z3579⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2636,Z3806⟩,⟨(R u18 Z1089 18),(R u98 Z1932 98),(R Z2881 u55 55),Z3935⟩,⟨(R Z1285 u81 81),(R u34 Z2128 34),(R (R u125 Z3175 125) u126 126),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1344,(R Z2196 u59 59),Z3317⟩,⟨Z565,Z1500,(R u62 Z2348 62),Z3641⟩,⟨Z963,Z1799,Z2681,Z3860⟩,⟨Z1167,Z1997,(R u125 Z2943 125),Z4022⟩⟩,⟨⟨(R u65 Z226 65),Z1399,Z2236,Z3445⟩,⟨(R u79 Z646 79),Z1538,(R u63 Z2399 63),Z3722⟩,⟨(R u82 Z1011 82),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨Z1210,Z2043,Z2994,Z4048⟩⟩,⟨⟨(R u79 Z340 79),Z1424,Z2265,Z3538⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1627 u16 16),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩,⟨Z1064,(R Z1899 u97 97),Z2782,(R (R Z3915 u8 8) u72 72)⟩,⟨Z1248,Z2094,Z3117,Z4074⟩⟩,⟨⟨(R u65 Z440 65),Z1446,Z2311,Z3589⟩,⟨(R u82 Z910 82),Z1751,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨(R u82 Z1109 82),(R u98 Z1942 98),Z2901,Z3943⟩,⟨(R u18 Z1293 18),(R u98 Z2145 98),(R u62 (R Z3200 u61 61) 62),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1316 82),(R u98 Z2157 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R Z483 u2 2),(R Z1470 u61 61),Z2329,Z3614⟩,⟨Z935,Z1777,Z2654,Z3832⟩,⟨Z1126,Z1959,(R (R Z2909 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4162,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R Z1367 u59 59),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3325⟩,⟨(R u80 Z610 80),(R u62 Z1507 62),Z2362,Z3670⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),(R Z2694 u114 114),Z3866⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),(R u125 Z2956 125),Z4031⟩⟩,⟨⟨(R u65 Z238 65),Z1406,Z2243,Z3488⟩,⟨(R u79 Z656 79),(R Z1551 u126 126),(R Z2458 u16 16),Z3739⟩,⟨Z1032,Z1866,Z2736,(R (R Z3900 u8 8) u72 72)⟩,⟨Z1223,(R Z2060 u72 72),Z3071,Z4056⟩⟩,⟨⟨Z345,Z1429,Z2273,Z3553⟩,⟨(R u80 (R u79 Z809 79) 80),(R u80 Z1644 80),Z2598,Z3791⟩,⟨(R Z1074 u81 81),(R u34 Z1906 34),(R (R Z2804 u114 114) u126 126),Z3924⟩,⟨Z1264,Z2106,(R (R Z3122 u123 123) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u82 Z1325 82),Z2166,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z510 u66 66),(R u125 Z1480 125),Z2333,Z3618⟩,⟨Z948,Z1789,Z2665,Z3839⟩,⟨(R Z1151 u55 55),(R Z1979 u55 55),Z2920,Z3956⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2228,Z3335⟩,⟨Z627,(R u62 Z1515 62),(R Z2379 u126 126),Z3684⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),(R Z2699 u114 114),Z3875⟩,⟨Z1187,Z2016,Z2965,Z4038⟩⟩,⟨⟨Z281,Z1412,Z2254,Z3495⟩,⟨(R u79 Z660 79),(R u63 Z1562 63),(R u80 Z2474 80),Z3759⟩,⟨(R Z1044 u17 17),Z1880,Z2753,(R (R Z3906 u8 8) u72 72)⟩,⟨(R Z1232 u72 72),Z2070,(R Z3092 u59 59),Z4062⟩⟩,⟨⟨(R u1 Z415 1),Z1436,Z2278,Z3572⟩,⟨(R u80 Z816 80),(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R u18 Z1081 18),(R u34 Z1917 34),Z2875,Z3930⟩,⟨Z1274,(R Z2115 u97 97),(R u127 (R u125 Z3164 125) 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1332 82),(R Z2193 u59 59),(R u63 Z3272 63)⟩,⟨Z522,(R u125 Z1492 125),(R u62 Z2341 62),Z3633⟩,⟨Z960,(R Z1794 u97 97),Z2678,Z3854⟩,⟨Z1156,Z1985,(R (R Z2934 u59 59) u61 61),Z4017⟩⟩,⟨⟨(R u1 Z213 1),Z1394,Z2232,Z3384⟩,⟨(R Z639 u15 15),Z1528,(R u63 Z2390 63),Z3718⟩,⟨(R u82 Z1000 82),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨Z1200,Z2039,(R u62 Z2977 62),Z4044⟩⟩,⟨⟨Z316,Z1418,Z2258,Z3521⟩,⟨(R Z695 u16 16),Z1606,Z2488,Z3763⟩,⟨Z1053,Z1892,(R u62 Z2767 62),(R (R Z3912 u8 8) u72 72)⟩,⟨Z1239,(R Z2088 u33 33),Z3111,Z4069⟩⟩,⟨⟨(R u1 Z424 1),Z1443,(R Z2302 u61 61),Z3582⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R u18 Z1094 18),(R u98 Z1936 98),(R Z2883 u55 55),Z3936⟩,⟨(R Z1286 u81 81),(R u34 Z2131 34),(R u62 Z3194 62),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1355,Z2198,Z3318⟩,⟨Z573,Z1501,(R u62 Z2349 62),Z3642⟩,⟨(R Z964 u81 81),(R u34 Z1800 34),Z2682,Z3861⟩,⟨(R Z1176 u95 95),(R (R Z2005 u111 111) u119 119),(R u125 Z2944 125),Z4023⟩⟩,⟨⟨(R u65 Z231 65),Z1400,Z2239,Z3447⟩,⟨(R u79 Z647 79),Z1540,Z2435,Z3733⟩,⟨(R u82 Z1012 82),Z1850,(R u125 Z2731 125),Z3885⟩,⟨Z1212,Z2045,Z2995,Z4050⟩⟩,⟨⟨(R u79 Z341 79),Z1425,Z2266,Z3539⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z1628,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3784⟩,⟨Z1065,(R Z1900 u97 97),Z2783,(R (R Z3916 u8 8) u72 72)⟩,⟨Z1251,Z2097,(R (R Z3118 u123 123) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z449 65),Z1447,Z2320,Z3591⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1754,(R (R Z2646 u119 119) u123 123),Z3828⟩,⟨(R u82 Z1113 82),(R u98 Z1943 98),Z2904,Z3944⟩,⟨(R u18 Z1297 18),(R u98 Z2148 98),(R u62 (R Z3201 u61 61) 62),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1319 82),(R u98 Z2158 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z488,(R Z1471 u61 61),Z2330,Z3615⟩,⟨Z936,Z1778,Z2655,Z3833⟩,⟨Z1129,Z1962,(R (R Z2910 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4163,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1369,Z2223,Z3327⟩,⟨(R Z615 u75 75),(R u62 Z1509 62),Z2364,Z3680⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),(R Z2695 u114 114),Z3868⟩,⟨Z1182,Z2011,(R u125 Z2957 125),Z4032⟩⟩,⟨⟨(R u65 Z239 65),Z1407,Z2250,Z3489⟩,⟨(R u79 Z657 79),(R Z1552 u126 126),(R Z2459 u16 16),Z3741⟩,⟨Z1037,Z1867,(R u125 Z2744 125),(R (R Z3901 u8 8) u72 72)⟩,⟨Z1226,(R Z2063 u72 72),Z3085,Z4059⟩⟩,⟨⟨(R u79 Z346 79),Z1430,Z2275,Z3559⟩,⟨(R u80 (R u79 Z810 79) 80),(R u80 Z1646 80),(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨(R Z1075 u81 81),(R u34 Z1910 34),(R (R Z2805 u114 114) u126 126),Z3925⟩,⟨Z1265,(R Z2111 u97 97),(R u127 (R u125 Z3161 125) 127),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1328 82),Z2170,(R u63 Z3269 63)⟩,⟨(R Z511 u66 66),(R u125 Z1482 125),(R u62 Z2335 62),Z3619⟩,⟨Z950,Z1790,(R Z2670 u50 50),Z3840⟩,⟨(R Z1153 u55 55),(R Z1982 u55 55),Z2921,Z3957⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1391 u75 75) u123 123),Z2229,Z3337⟩,⟨Z628,(R u62 Z1516 62),(R Z2380 u126 126),Z3686⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),Z2700,Z3876⟩,⟨Z1189,Z2019,(R u62 Z2966 62),Z4039⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1413,Z2255,Z3496⟩,⟨Z669,(R u63 Z1566 63),(R u80 Z2476 80),Z3760⟩,⟨(R Z1046 u17 17),Z1881,(R u62 Z2755 62),(R (R Z3907 u8 8) u72 72)⟩,⟨(R Z1233 u72 72),Z2076,(R Z3093 u59 59),Z4063⟩⟩,⟨⟨(R u1 Z417 1),Z1438,(R Z2297 u61 61),Z3574⟩,⟨(R u80 Z819 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2624,Z3803⟩,⟨(R u18 Z1087 18),(R u34 Z1918 34),Z2878,Z3931⟩,⟨Z1277,(R u34 Z2122 34),(R u127 (R u125 Z3165 125) 127),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1341,(R Z2194 u59 59),(R u63 Z3273 63)⟩,⟨Z528,(R u125 Z1493 125),(R u62 Z2343 62),Z3637⟩,⟨Z961,(R Z1795 u97 97),Z2679,Z3858⟩,⟨Z1158,Z1988,(R (R Z2935 u59 59) u61 61),Z4018⟩⟩,⟨⟨(R u65 Z221 65),Z1395,Z2233,Z3417⟩,⟨(R Z640 u15 15),Z1532,(R u63 Z2394 63),Z3719⟩,⟨(R u82 Z1007 82),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R Z1203 u8 8),Z2040,(R u62 Z2978 62),Z4045⟩⟩,⟨⟨Z319,Z1421,Z2259,Z3524⟩,⟨(R u80 Z701 80),Z1607,Z2499,Z3764⟩,⟨Z1057,Z1893,(R u62 Z2768 62),(R (R Z3913 u8 8) u72 72)⟩,⟨Z1242,Z2091,Z3112,Z4070⟩⟩,⟨⟨(R u1 Z426 1),Z1444,(R u125 Z2308 125),Z3585⟩,⟨(R u82 Z906 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R u82 Z1103 82),(R u98 Z1937 98),(R Z2884 u55 55),Z3937⟩,⟨Z1288,(R u34 Z2132 34),(R u62 (R Z3198 u61 61) 62),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1363 u59 59),(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨Z581,Z1502,Z2356,Z3651⟩,⟨(R Z966 u81 81),(R u34 Z1801 34),Z2690,Z3862⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2006 u111 111),(R u125 Z2945 125),Z4024⟩⟩,⟨⟨(R u65 Z232 65),Z1401,Z2240,Z3452⟩,⟨(R u79 Z648 79),(R Z1548 u126 126),Z2446,Z3735⟩,⟨Z1023,Z1852,Z2733,Z3886⟩,⟨Z1213,Z2051,Z3007,Z4053⟩⟩,⟨⟨Z342,Z1426,Z2268,Z3540⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1629 u16 16),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3786⟩,⟨(R Z1070 u81 81),(R Z1901 u97 97),Z2795,Z3918⟩,⟨(R Z1256 u17 17),Z2100,(R (R Z3119 u123 123) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z450 65),Z1452,(R u125 Z2321 125),Z3595⟩,⟨Z917,Z1763,Z2647,Z3829⟩,⟨(R u82 Z1114 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),Z3945⟩,⟨(R u18 Z1299 18),(R u98 Z2151 98),(R u63 Z3235 63),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1322 82),(R u98 Z2160 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z491,(R Z1473 u61 61),Z2331,Z3616⟩,⟨(R Z940 u17 17),Z1779,Z2656,Z3835⟩,⟨Z1130,Z1965,(R Z2911 u128 128),Z3952⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,(R (R Z1388 u75 75) u95 95),Z2224,Z3328⟩,⟨Z618,(R u62 Z1510 62),(R Z2376 u126 126),Z3682⟩,⟨(R u18 Z974 18),Z1824,(R Z2696 u114 114),Z3873⟩,⟨Z1184,Z2013,Z2958,Z4034⟩⟩,⟨⟨Z244,Z1410,Z2252,Z3491⟩,⟨(R u79 Z658 79),(R u63 Z1557 63),(R Z2460 u16 16),Z3756⟩,⟨Z1038,(R Z1875 u33 33),(R u125 Z2746 125),(R (R Z3902 u8 8) u72 72)⟩,⟨(R Z1229 u72 72),Z2064,Z3087,Z4060⟩⟩,⟨⟨(R Z349 u72 72),Z1432,Z2276,Z3560⟩,⟨(R u80 (R u79 Z813 79) 80),(R u80 Z1649 80),(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨Z1076,(R u34 Z1911 34),Z2859,Z3928⟩,⟨Z1267,(R Z2112 u97 97),(R u127 (R u125 Z3162 125) 127),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1329 82),Z2179,(R u63 Z3270 63)⟩,⟨Z516,Z1490,(R u62 Z2337 62),Z3620⟩,⟨Z951,Z1791,(R Z2671 u50 50),Z3848⟩,⟨(R Z1154 u55 55),(R Z1983 u55 55),Z2922,Z3958⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2230,Z3339⟩,⟨Z637,(R u62 Z1520 62),(R u63 Z2385 63),Z3697⟩,⟨(R u82 Z997 82),(R u98 Z1829 98),Z2706,Z3879⟩,⟨Z1191,Z2025,(R u62 Z2971 62),Z4040⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1414,Z2256,Z3498⟩,⟨Z671,(R u63 Z1568 63),(R u80 Z2479 80),Z3761⟩,⟨Z1051,Z1882,(R u62 Z2761 62),(R (R Z3908 u8 8) u72 72)⟩,⟨(R Z1234 u72 72),Z2083,(R Z3094 u59 59),Z4067⟩⟩,⟨⟨(R u1 Z420 1),Z1440,(R Z2299 u61 61),Z3575⟩,⟨(R u80 (R Z829 u72 72) 80),(R u98 Z1735 98),Z2630,Z3805⟩,⟨(R u18 Z1088 18),(R u34 Z1922 34),(R Z2880 u55 55),Z3934⟩,⟨(R Z1282 u81 81),(R u34 Z2125 34),(R u127 (R u125 Z3166 125) 127),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1343,(R Z2195 u59 59),(R u63 Z3274 63)⟩,⟨Z532,(R Z1494 u95 95),(R u62 Z2345 62),Z3639⟩,⟨Z962,(R Z1796 u97 97),Z2680,Z3859⟩,⟨Z1161,Z1991,(R (R Z2938 u59 59) u61 61),Z4019⟩⟩,⟨⟨(R u65 Z225 65),Z1398,Z2235,Z3441⟩,⟨(R u79 Z645 79),Z1534,(R u63 Z2396 63),Z3721⟩,⟨(R u82 Z1009 82),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R Z1205 u8 8),Z2042,(R Z2989 u50 50),Z4046⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z1423,Z2261,Z3536⟩,⟨Z722,Z1617,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩,⟨Z1063,Z1894,(R Z2776 u50 50),(R (R Z3914 u8 8) u72 72)⟩,⟨Z1247,Z2093,Z3113,Z4073⟩⟩,⟨⟨(R u65 Z437 65),Z1445,(R u125 Z2310 125),Z3587⟩,⟨(R u82 Z907 82),Z1746,(R Z2643 u119 119),Z3823⟩,⟨(R u82 Z1107 82),(R u98 Z1938 98),Z2898,Z3938⟩,⟨(R u18 Z1290 18),(R u34 Z2134 34),(R u62 (R Z3199 u61 61) 62),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1364 u59 59),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3321⟩,⟨Z607,Z1503,Z2357,Z3658⟩,⟨(R Z967 u81 81),(R u34 Z1802 34),Z2691,Z3863⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z2948,Z4025⟩⟩,⟨⟨(R u65 Z233 65),Z1403,Z2241,Z3456⟩,⟨Z650,(R Z1549 u126 126),Z2456,Z3737⟩,⟨Z1025,Z1854,(R u125 Z2734 125),(R (R Z3895 u8 8) u72 72)⟩,⟨Z1215,Z2054,(R (R Z3016 u114 114) u126 126),Z4054⟩⟩,⟨⟨(R u79 Z343 79),Z1427,Z2269,Z3543⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1630 u16 16),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3787⟩,⟨(R Z1071 u81 81),(R Z1903 u97 97),(R (R Z2800 u114 114) u126 126),Z3922⟩,⟨(R Z1259 u17 17),Z2102,(R (R Z3120 u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z452 65),Z1458,(R u125 Z2322 125),Z3596⟩,⟨Z924,Z1765,Z2652,Z3830⟩,⟨(R u82 Z1115 82),Z1955,(R (R Z2907 u119 119) u128 128),Z3946⟩,⟨(R u18 Z1302 18),(R u98 Z2152 98),(R u63 Z3236 63),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
