import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953518256) (lf 3326251) (lf 155655)) (node (lf 10403111059) (lf 131955422757064) (lf 3383707) (lf 10403111059)) (node (lf 6510092305) (lf 106994141352965631956762658) (lf 136351656640566) (lf 6510092305)) (node (lf 16174817457) (lf 134706483716275) (lf 138554169589866) (lf 16174817457))) (node (node (lf 13356032135) (lf 116561924391106) (lf 3260741) (lf 13356032135)) (node (lf 12282159239) (lf 16443449557) (lf 105563317338136) (lf 12282159239)) (node (lf 3288670247) (lf 127558852821190) (lf 12885540928) (lf 3288670247)) (node (lf 101717107957927) (lf 138555110105330) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13624500363) (lf 15638143177) (lf 3539291) (lf 13624500363)) (node (lf 6107127819) (lf 53332287234073) (lf 133051376877596) (lf 6107127819)) (node (lf 1450155) (lf 1630362445917470794) (lf 16644595832) (lf 1450155)) (node (lf 1531963) (lf 136905641238713) (lf 1531963) (lf 1531963))) (node (node (lf 96216999387271) (lf 14832738445) (lf 3285391) (lf 96216999387271)) (node (lf 157231907782670) (lf 53332555817037) (lf 126455514972206) (lf 157231907782670)) (node (lf 96218744414351) (lf 139104396091597) (lf 16912449626) (lf 96218744414351)) (node (lf 12953559227) (lf 3260675) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1597575) (lf 1630403) (lf 3506479) (lf 1597575)) (node (lf 14161436819) (lf 1728595) (lf 100065222246416) (lf 14161436819)) (node (lf 811043) (lf 133056612294850) (lf 12482887738) (lf 811043)) (node (lf 92487031301390908245950482) (lf 134156727894194) (lf 136355683172466) (lf 92487031301390908245950482))) (node (node (lf 109960827576454) (lf 15503794375) (lf 3359055) (lf 109960827576454)) (node (lf 101715094462601) (lf 1777875) (lf 126454038577176) (lf 101715094462601)) (node (lf 58827831861259) (lf 1908841) (lf 128655746220096) (lf 58827831861259)) (node (lf 101167352135830) (lf 991347) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10537246859) (lf 58829979639883) (lf 3473761) (lf 10537246859)) (node (lf 85772310036618) (lf 16711885001) (lf 12482723875) (lf 85772310036618)) (node (lf 1548465) (lf 129758144512202) (lf 15435874382) (lf 1548465)) (node (lf 1414163272302936090) (lf 136905573990584) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 95667109314694) (lf 1504246261309030414) (lf 3482023) (lf 95667109314694)) (node (lf 794653) (lf 68725718605853) (lf 136351119769646) (lf 794653)) (node (lf 96218677297294) (lf 1974385) (lf 16107044960) (lf 96218677297294)) (node (lf 16980091067) (lf 3482023) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 106662426919046) (lf 696393) (lf 3391803) (lf 106662426919046)) (node (lf 116558434312338) (lf 1744981) (lf 9664462864) (lf 116558434312338)) (node (lf 100617059360903) (lf 958565) (lf 126456320278586) (lf 100617059360903)) (node (lf 133603213598867) (lf 68727597867123) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 2885902347) (lf 7047028807) (lf 3162451) (lf 2885902347)) (node (lf 7969822186296669536392) (lf 1728711) (lf 100066027552796) (lf 7969822186296669536392)) (node (lf 15772016811) (lf 136905372803303) (lf 138551351017536) (lf 15772016811)) (node (lf 106115288719513) (lf 942135) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13758603405) (lf 128656485138570) (lf 3162467) (lf 13758603405)) (node (lf 121508719730843) (lf 136903761928345) (lf 102266258800686) (lf 121508719730843)) (node (lf 1941693) (lf 1941613) (lf 16643981390) (lf 1941693)) (node (lf 103366643761306) (lf 1711436585662906428) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 936828446616682632) (lf 53331750412361) (lf 3187075) (lf 936828446616682632)) (node (lf 532497) (lf 138553297895628) (lf 13087719478) (lf 532497)) (node (lf 62126769446953) (lf 1657386792259289136) (lf 128658296356966) (lf 62126769446953)) (node (lf 139101174472861) (lf 3408159) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 10134610055) (lf 1745091) (lf 3350935) (lf 10134610055)) (node (lf 10268893331) (lf 14564368595) (lf 85772107743256) (lf 10268893331)) (node (lf 100067236438150) (lf 128108608643271) (lf 136351925076026) (lf 100067236438150)) (node (lf 4094074931) (lf 139104933028083) (lf 4094074931) (lf 4094074931))) (node (node (lf 11476787339) (lf 15638012103) (lf 3359067) (lf 11476787339)) (node (lf 3959660571) (lf 1777753) (lf 10469720092) (lf 3959660571)) (node (lf 102816082649227) (lf 136355549880550) (lf 1597536) (lf 102816082649227)) (node (lf 105565532897432) (lf 8121131097) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 43433863553039) (lf 15906480331) (lf 3359083) (lf 43433863553039)) (node (lf 990895282651873420) (lf 1558296054712582170) (lf 11677581358) (lf 990895282651873420)) (node (lf 1360113478899417102) (lf 132507057873101) (lf 15704342618) (lf 1360113478899417102)) (node (lf 68723570860085) (lf 139104597409980) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 936845489248239752) (lf 62127843434513) (lf 3416479) (lf 936845489248239752)) (node (lf 6510092317) (lf 53332555800657) (lf 126456051843126) (lf 6510092317)) (node (lf 106114751783057) (lf 132506722107568) (lf 138553901154406) (lf 106114751783057)) (node (lf 1441187618913452080) (lf 3195173) (lf 1441187618913452080) (lf 1441187618913452080))))) (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 3359023) (lf 9518817198302440800262)) (node (lf 12013723795) (lf 114912656949392) (lf 83572547584016) (lf 12013723795)) (node (lf 319523) (lf 133606435250403) (lf 138550679928886) (lf 319523)) (node (lf 16174686353) (lf 134706483585203) (lf 133057014022256) (lf 16174686353))) (node (node (lf 7305658333200028598407) (lf 1630279) (lf 3293509) (lf 7305658333200028598407)) (node (lf 819738705199775878) (lf 16443482325) (lf 13087473688) (lf 819738705199775878)) (node (lf 7046832169) (lf 127558852821158) (lf 12885639232) (lf 7046832169)) (node (lf 101717107957911) (lf 136355885498580) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 7453250302387237781643) (lf 15638012041) (lf 3318163) (lf 7453250302387237781643)) (node (lf 6107389979) (lf 66526963769369) (lf 136349911810076) (lf 6107389979)) (node (lf 1548459) (lf 1630362445917470762) (lf 16913031292) (lf 1548459)) (node (lf 33539064422427) (lf 136905641107641) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 79174434898054) (lf 8707854109071898132620) (lf 3375473) (lf 79174434898054)) (node (lf 237593) (lf 68725987057755) (lf 128654538260526) (lf 237593)) (node (lf 96768768688294) (lf 16980517101) (lf 827488) (lf 96768768688294)) (node (lf 106115557187741) (lf 3293443) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1204363) (lf 1663171) (lf 3522863) (lf 1204363)) (node (lf 7748434236364146507923) (lf 12470512450370236071954) (lf 102264245534736) (lf 7748434236364146507923)) (node (lf 1315106070263562274) (lf 827491) (lf 12482986042) (lf 1315106070263562274)) (node (lf 102816619585683) (lf 134156727763122) (lf 138555109113976) (lf 102816619585683))) (node (node (lf 109961364447366) (lf 15503777927) (lf 3408207) (lf 109961364447366)) (node (lf 101715094446217) (lf 14564352199) (lf 131951596797976) (lf 101715094446217)) (node (lf 10994520702000933650442) (lf 66528037642313) (lf 131954281152576) (lf 10994520702000933650442)) (node (lf 101167352037526) (lf 991335) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13758472331) (lf 58829979607051) (lf 3490145) (lf 13758472331)) (node (lf 102265051635858) (lf 14564270233) (lf 12885426211) (lf 102265051635858)) (node (lf 1450125) (lf 129758144512170) (lf 15704342606) (lf 1450125)) (node (lf 1414162721943142426) (lf 136904768684216) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 3288473615) (lf 1504245711217672206) (lf 3506545) (lf 3288473615)) (node (lf 204817) (lf 68725987057693) (lf 138550143057966) (lf 204817)) (node (lf 1450033) (lf 1657386792527921232) (lf 16241279072) (lf 1450033)) (node (lf 139100906021021) (lf 3514795) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 4764852231) (lf 11953940565911115726914) (lf 3473723) (lf 4764852231)) (node (lf 116558702747794) (lf 5973385299) (lf 128652524994576) (lf 116558702747794)) (node (lf 127005875364007) (lf 1892455) (lf 128655343566906) (lf 127005875364007)) (node (lf 102266796662930) (lf 68727597867093) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 10403029131) (lf 7047159881) (lf 3277139) (lf 10403029131)) (node (lf 972878684850667656) (lf 1728663) (lf 102265050841116) (lf 972878684850667656)) (node (lf 12550758539) (lf 132506789404873) (lf 1597518) (lf 12550758539)) (node (lf 136902151184567) (lf 843831) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1171471) (lf 1679437) (lf 3309923) (lf 1171471)) (node (lf 846763051944411276) (lf 1117012018828214424) (lf 105564793733166) (lf 846763051944411276)) (node (lf 1941645) (lf 68727060930667) (lf 16912449614) (lf 1941645)) (node (lf 102816283967642) (lf 1711436585126035516) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7674638247921714299016) (lf 62127843434569) (lf 3219847) (lf 7674638247921714299016)) (node (lf 794641) (lf 121510263619740) (lf 12214452278) (lf 794641)) (node (lf 12953460911) (lf 132506990739664) (lf 131956831289446) (lf 12953460911)) (node (lf 16980091037) (lf 3473695) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 11208351879) (lf 1679561) (lf 3375425) (lf 11208351879)) (node (lf 10268893319) (lf 14832804051) (lf 95667712540696) (lf 10268893319)) (node (lf 126456052433063) (lf 128108608643239) (lf 138550948364346) (lf 126456052433063)) (node (lf 1499191) (lf 136905641320661) (lf 1499191) (lf 1499191))) (node (node (lf 13624270987) (lf 14564335817) (lf 3391835) (lf 13624270987)) (node (lf 6107144219) (lf 66526963769429) (lf 10469769244) (lf 6107144219)) (node (lf 129205167055019) (lf 131957033582792) (lf 15705071722) (lf 129205167055019)) (node (lf 136352328261814) (lf 8121032793) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 5301723143) (lf 13758980237) (lf 3391851) (lf 5301723143)) (node (lf 8117414155484147122316) (lf 1558295504352788506) (lf 11677679662) (lf 8117414155484147122316)) (node (lf 1360113478899384334) (lf 16175177963) (lf 16107044954) (lf 1360113478899384334)) (node (lf 68723570860061) (lf 139104597278908) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 5570256915) (lf 62128917192721) (lf 3473789) (lf 5570256915)) (node (lf 4362280977) (lf 6510288977) (lf 128655075131446) (lf 4362280977)) (node (lf 132504104607919) (lf 1085497268139327664) (lf 131957099724906) (lf 132504104607919)) (node (lf 106115490054320) (lf 3326245) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 1138823) (lf 680003) (lf 3408175) (lf 1138823)) (node (lf 14161207443) (lf 131955422757008) (lf 85771570872336) (lf 14161207443)) (node (lf 352291) (lf 128658297348290) (lf 105565599039546) (lf 352291)) (node (lf 132504104607889) (lf 133605898215603) (lf 136355548954736) (lf 132504104607889))) (node (node (lf 84122371432583) (lf 56630151028807) (lf 3211591) (lf 84122371432583)) (node (lf 1253401) (lf 16443416725) (lf 10201284632) (lf 1253401)) (node (lf 1400875) (lf 127558852591782) (lf 12885688384) (lf 1400875)) (node (lf 100617327796375) (lf 138554908754132) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 86321394720907) (lf 8560262142083443769480) (lf 3375457) (lf 86321394720907)) (node (lf 102814874558611) (lf 16711885013) (lf 138548935098396) (lf 102814874558611)) (node (lf 1400973) (lf 1630362445917274154) (lf 737358) (lf 1400973)) (node (lf 1414163272303001642) (lf 136905574121688) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 95667176464522) (lf 1504246261309063238) (lf 3408241) (lf 95667176464522)) (node (lf 237585) (lf 53332555816989) (lf 131953073193006) (lf 237585)) (node (lf 96768768688270) (lf 16175177933) (lf 15435874400) (lf 96768768688270)) (node (lf 139101174472891) (lf 3326211) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1597579) (lf 1728707) (lf 3162419) (lf 1597579)) (node (lf 86321931657363) (lf 16309199059) (lf 105562780467216) (lf 86321931657363)) (node (lf 1368103) (lf 860261) (lf 12483035194) (lf 1368103)) (node (lf 133603213631667) (lf 133605831098546) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1138699) (lf 1035937878814244998) (lf 3457359) (lf 1138699)) (node (lf 972861642219094152) (lf 1777863) (lf 133051108442136) (lf 972861642219094152)) (node (lf 12550791339) (lf 66528037642281) (lf 133053792796736) (lf 12550791339)) (node (lf 100617260679318) (lf 991287) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10537279629) (lf 129206375243915) (lf 3514795) (lf 10537279629)) (node (lf 102265051635850) (lf 16711884953) (lf 16643981347) (lf 102265051635850)) (node (lf 1941681) (lf 129758144315562) (lf 16107044942) (lf 1941681)) (node (lf 103366643826858) (lf 2072701) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 114908697059465) (lf 1712209) (lf 3539313) (lf 114908697059465)) (node (lf 532505) (lf 139103053717661) (lf 102266795671606) (lf 532505)) (node (lf 35737416622097) (lf 1657386792527921200) (lf 16643981408) (lf 35737416622097)) (node (lf 12953559197) (lf 3547567) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 9597689991) (lf 1646787) (lf 3506491) (lf 9597689991)) (node (lf 1237015) (lf 7852433491) (lf 131951059927056) (lf 1237015)) (node (lf 127005338427527) (lf 7047274595) (lf 131953878499386) (lf 127005338427527)) (node (lf 133053122240658) (lf 68727597867061) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 13624254603) (lf 14027399367) (lf 3293523) (lf 13624254603)) (node (lf 972878684850651272) (lf 1630359) (lf 105563585773596) (lf 972878684850651272)) (node (lf 15772115115) (lf 136904835915977) (lf 1597530) (lf 15772115115)) (node (lf 136901614297241) (lf 2039929) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 3154255887) (lf 14027432139) (lf 3342691) (lf 3154255887)) (node (lf 990878240020267148) (lf 1558296054712647754) (lf 11677491246) (lf 990878240020267148)) (node (lf 1062952877965000844) (lf 68726792478797) (lf 786522) (lf 1062952877965000844)) (node (lf 1548349) (lf 139104664395965) (lf 1548349) (lf 1548349))) (node (node (lf 936845489248256140) (lf 62128917192783) (lf 3375485) (lf 936845489248256140)) (node (lf 794689) (lf 138553297895580) (lf 12214550582) (lf 794689)) (node (lf 11879702673) (lf 132506990739632) (lf 133056342933606) (lf 11879702673)) (node (lf 1135012671898730652) (lf 3522847) (lf 1135012671898730652) (lf 1135012671898730652)))) (node (node (node (lf 13355835527) (lf 1745097) (lf 3178821) (lf 13355835527)) (node (lf 12282175639) (lf 16443416787) (lf 100065759117336) (lf 12282175639)) (node (lf 126455515504774) (lf 128108608413863) (lf 12885450816) (lf 126455515504774)) (node (lf 3691405335) (lf 139104664576213) (lf 3691405335) (lf 3691405335))) (node (node (lf 11476885643) (lf 15638077641) (lf 3473755) (lf 11476885643)) (node (lf 50031738724379) (lf 53332287332377) (lf 128653330300956) (lf 50031738724379)) (node (lf 129204361715851) (lf 136355080093896) (lf 16107724912) (lf 129204361715851)) (node (lf 136351858475160) (lf 66528306077785) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 5301985295) (lf 14832771277) (lf 3457387) (lf 5301985295)) (node (lf 990895282651824268) (lf 1810525) (lf 11677728814) (lf 990895282651824268)) (node (lf 1360112928808026126) (lf 16980484331) (lf 16241279066) (lf 1360112928808026126)) (node (lf 68723839311925) (lf 139104060407996) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10403094675) (lf 132505178579089) (lf 3506557) (lf 10403094675)) (node (lf 6509764625) (lf 1585320401323098192) (lf 131953610063926) (lf 6509764625)) (node (lf 132503030849681) (lf 1990771) (lf 133056611369066) (lf 132503030849681)) (node (lf 12953551032) (lf 3211559) (lf 12953551032) (lf 12953551032))))) (node (node (node (node (lf 1204359) (lf 811075) (lf 3457327) (lf 1204359)) (node (lf 12013756563) (lf 131955422724240) (lf 95667175669776) (lf 12013756563)) (node (lf 417827) (lf 133056343859394) (lf 13087752250) (lf 417827)) (node (lf 1466419) (lf 134156727894226) (lf 138554572243056) (lf 1466419))) (node (node (lf 110511187435657) (lf 12027736542807803314182) (lf 3342663) (lf 110511187435657)) (node (lf 101715094462613) (lf 9003002018649834406036) (lf 10201333784) (lf 101715094462613)) (node (lf 58827831894059) (lf 127008761233574) (lf 126456722931776) (lf 58827831894059)) (node (lf 101167352135846) (lf 138555110105300) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 9731940491) (lf 1663051) (lf 3408225) (lf 9731940491)) (node (lf 102814874558603) (lf 14564368537) (lf 11677319203) (lf 102814874558603)) (node (lf 1941675) (lf 1630361895557480490) (lf 786510) (lf 1941675)) (node (lf 1414163272303001626) (lf 136905574121656) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 95667176464518) (lf 1504246261309063182) (lf 3457393) (lf 95667176464518)) (node (lf 532509) (lf 68725718605909) (lf 133052584837166) (lf 532509)) (node (lf 96768768655502) (lf 16980484301) (lf 15704342624) (lf 96768768655502)) (node (lf 12685107357) (lf 3350935) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1597587) (lf 1859779) (lf 3359035) (lf 1597587)) (node (lf 117108525703317) (lf 16309182611) (lf 9664315408) (lf 117108525703317)) (node (lf 88859811120682653817520134) (lf 893029) (lf 12483076154) (lf 88859811120682653817520134)) (node (lf 133602945163411) (lf 2007157) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1812062219) (lf 1646665) (lf 3490127) (lf 1812062219)) (node (lf 972878684850667668) (lf 1777815) (lf 95667980976156) (lf 972878684850667668)) (node (lf 11745452171) (lf 108807751456828358694338600) (lf 136352327729216) (lf 11745452171)) (node (lf 1515577) (lf 942183) (lf 1515577) (lf 1515577))) (node (node (lf 13758505101) (lf 112163810721930) (lf 3539297) (lf 13758505101)) (node (lf 102264984453258) (lf 136903762026649) (lf 100067235512366) (lf 102264984453258)) (node (lf 1548429) (lf 129207784521898) (lf 16241279054) (lf 1548429)) (node (lf 103366643826842) (lf 1711436585663037532) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 792713258540826760) (lf 53331750412365) (lf 3309941) (lf 792713258540826760)) (node (lf 794649) (lf 139103053652125) (lf 105565330604086) (lf 794649)) (node (lf 62126769446959) (lf 1657386792527724592) (lf 16912449632) (lf 62126769446959)) (node (lf 16980123837) (lf 3383707) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 11208302727) (lf 1679555) (lf 3522875) (lf 11208302727)) (node (lf 100615582834835) (lf 7852466261) (lf 138548129792016) (lf 100615582834835)) (node (lf 127005875298439) (lf 7047274567) (lf 133053390143546) (lf 127005875298439)) (node (lf 133053390676114) (lf 112434528969722038816768052) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 10403045515) (lf 14564270279) (lf 3342675) (lf 10403045515)) (node (lf 1269787) (lf 118761350283414) (lf 10469621788) (lf 1269787)) (node (lf 15771984011) (lf 136905372803273) (lf 786499) (lf 15771984011)) (node (lf 136902151184537) (lf 8121131113) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 5301739535) (lf 14832738507) (lf 3342697) (lf 5301739535)) (node (lf 990895282651873428) (lf 1558296054712647706) (lf 13087653934) (lf 990895282651873428)) (node (lf 1433647) (lf 139104396091627) (lf 15435874394) (lf 1433647)) (node (lf 68723839311931) (lf 139104597410012) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 936845489248256136) (lf 53331750412305) (lf 3391869) (lf 936845489248256136)) (node (lf 6509797401) (lf 138553297830044) (lf 12214599734) (lf 6509797401)) (node (lf 16174686383) (lf 132506990543024) (lf 136354877866086) (lf 16174686383)) (node (lf 4362575921) (lf 3178789) (lf 4362575921) (lf 4362575921)))) (node (node (node (lf 11208417415) (lf 1745101) (lf 3195205) (lf 11208417415)) (node (lf 12282159251) (lf 14832836821) (lf 102264782405656) (lf 12282159251)) (node (lf 126456052375686) (lf 127008828350631) (lf 13087801408) (lf 126456052375686)) (node (lf 3691307031) (lf 139104933028053) (lf 3691307031) (lf 3691307031))) (node (node (lf 13624369291) (lf 14027399305) (lf 3490139) (lf 13624369291)) (node (lf 6107127827) (lf 66526963769417) (lf 131951865233436) (lf 6107127827)) (node (lf 129205167022219) (lf 136355549880520) (lf 16241942642) (lf 129205167022219)) (node (lf 136352328261784) (lf 136905641238745) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 96216999387275) (lf 15906611405) (lf 3506539) (lf 96216999387275)) (node (lf 221199) (lf 53332555817045) (lf 11677769774) (lf 221199)) (node (lf 97318524477583) (lf 15906726093) (lf 16643981402) (lf 97318524477583)) (node (lf 68723839311901) (lf 3195139) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013707411) (lf 132505178546321) (lf 3539325) (lf 12013707411)) (node (lf 6510092313) (lf 1859683) (lf 133053121708086) (lf 6510092313)) (node (lf 12953460881) (lf 134706483716307) (lf 136355146301546) (lf 12953460881)) (node (lf 12953551024) (lf 3309867) (lf 12953551024) (lf 12953551024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8822c6c27504c9 0xc0c190458f8476 0x164e16582208b23 0x103a201c4810805) (w 0x165e22285958902 0x118a2ccc2550b1d 0x98c110459b8902 0x167e043838c8b3b)) (q (w 0x118a1fac3ed07e9 0xeb427c45a18806 0xecc2bb45a38756 0x5622d1c5a30a02) (w 0x3c424845a5824e 0x64400840f181ea 0xfdc238840c8b4f 0x7e20c4c10b0312))) (q (q (w 0x8d411641f983ae 0x59401d834c87ef 0x4c40bb835b081b 0x50c0a383d88b53) (w 0x16b616683ca8b57 0x11d22d7c3990715 0x113422545b187de 0x10b6234842c8b67)) (q (w 0x1024217c44d085d 0x16de24084388b6b 0xfac20a45b9888a 0xfc423c841087d7) (w 0xfae1f5843e8b77 0x16f628681eb0add 0x11d229ac5350021 0x150c00845bf8b6e)))) (q (q (q (w 0x170628f80108a87 0x422e1c5390021 0x52410045c58a0e 0x7fa2e4c1fd0b8f) (w 0x172e0f783dd029a 0x101a2c9c2c70b25 0x2c065440787d2 0xeb427940cb819a)) (q (w 0x13c400840cd8aa2 0x102e1f6840a89e3 0x7fa2e6c12f02c9 0x17460f785cf82e6) (w 0x11da2e9c1130359 0xb341e4447788f2 0x42c1f383fa8bab 0xfee01b816887cf))) (q (q (w 0x7322ebc3990791 0x17660f081fb0282 0x176e0e7803d0399 0x177629783a90a59) (w 0x177e27783ad0a5d 0x13dc2f0c3ad0ad9 0x17961cc83888bc7 0xd2a2d8c5b10851)) (q (w 0x120421445e78606 0x10ea2f5c4450bd3 0x6040ff45ed88f2 0x4e41fd81d08bdf) (w 0x17c626b801087f7 0x36a299c5330021 0xcf22f9c2ef03e6 0x17d61bb8375047a))))) (q (q (q (q (w 0x25e04b818b0351 0x8ee11d824106f1 0x15521f4c3e908cd 0x17de25d856f05d2) (w 0x17e60a181510699 0xdb22fdc48108b1 0x11641a245fd8b42 0x119623b846488b3)) (q (w 0x10121f7c3ef08b1 0x1046208845988f2 0x11d21f6c3ed082d 0xfc1a744178b2a) (w 0xec1a745ff807a 0x166c21446018072 0x166e1ab83d68853 0x11722fec5fd02b1))) (q (q (w 0x5240b2460388d2 0x49c1a246058286 0x182623c845a8c0f 0x116a2d0c5a102b1) (w 0xa8c1ee445988b2 0x1074238843088b7 0x182e1a983d28863 0x8821b7c35306dd)) (q (w 0xcf41b9460d853e 0x183e0938504867b 0xf12308c29b0441 0xf12309c329071e) (w 0xf541d346158676 0xf4420b81c48c2f 0x18660de81fc882f 0x74a30dc18d0359)))) (q (q (q (w 0xa841eb461d831a 0xbd410f82f68c3f 0xbde226846a85eb 0x11ae0c6813503a5) (w 0x42310c2a3070d 0xe32311c09f0142 0x11e41f84625831a 0x189e181838687e3)) (q (w 0xbf2314c15107ad 0x17ae13a82670bd6 0xde2315c3530681 0xfc421d462d8662) (w 0x92405d82d887e3 0xde40a683728c5f 0x11a6234843c8c63 0x4bc008445d88ba))) (q (q (w 0xd941104633822a 0x93a31ac23b06ea 0x5401546378416 0xb6231cc07900ea) (w 0xbdc225463b85c6 0x112e0b8836c85ef 0x112a31ec18d0711 0xd741d3432d865a)) (q (w 0x18fe1ad833e8897 0xf2431f46418736 0xe1c1c482990342 0xb6a31fc2210c82) (w 0xdac061846708d2 0x1374235827509a2 0xe1a233c4db0512 0xcd427284670896)))))) (q (q (q (q (q (w 0x46431f821d0666 0x135c19083270652 0x12ba225c3510606 0x10e431d80bb01aa) (w 0xb8c1e784750902 0xe7415282a309d6 0xe1c26e8221071e 0x136c22582b10452)) (q (w 0xd401f835109b2 0xd3c1a58247049a 0xada01ac30309ae 0xd6c30a444b858a) (w 0xdaa233c39b058a 0x189c233446984ea 0x4fc30e44678736 0x189e1d584e088d7))) (q (q (w 0x190e233863f89d2 0xd632181370069 0x13a2322c27509c9 0xeb427446478756) (w 0x51c1a7446788ce 0x188c11682b68c93 0x63c1c582a10c97 0x19241818467099e)) (q (w 0x93c26b80350022 0xd610f84d7006a 0x7f2233c1eb095d 0x84191464d83c6) (w 0xc0c1c386410642 0x169a01ac0350c86 0x3d42694641827e 0xdac17b82fc8c87)))) (q (q (q (w 0x193e214836a85ef 0x121a328c2750b1a 0x14c035816b00ea 0x6a400f811c80d7) (w 0xd7c1104653834e 0xd626b80350cab 0x84c22884710839 0x135c1468654883b)) (q (w 0x7fc2694035806a 0x18a41ed445181ea 0xdac23283ce88e3 0x18a61dd83b908cb) (w 0xdaa32ac33f0641 0xcc41e246578652 0x196e1cc83d68cb3 0x19761c583c30351))) (q (q (w 0x134432fc0c30395 0xadc32e81870c82 0x133c26d84d7045a 0x190609284e10766) (w 0x186c32e8021056d 0x6cc2694661831a 0x7240c381d70352 0x198426880c30396)) (q (w 0xecc26784db0c82 0x6aa320c12509c2 0x126c1168021036a 0xbf415c80ef056e) (w 0x19042078481088a 0x13841d984cf09ae 0x103e26d84dd05c6 0xd3420781370c45))))) (q (q (q (q (w 0x136413a803509ae 0xecc26784e509ba 0x63c32e464189c2 0x192e311864b0022) (w 0x163415c8223056d 0x11e4222842b05fa 0xb6421c843b0902 0x192c33084d10186)) (q (w 0x1904123824d0c46 0x9d426d84d705c6 0x133c27284dd09b2 0x71221cc4e10766) (w 0x134417e81250b2e 0x61c0c682b9069a 0x185416e825703aa 0xe6432d83d90716))) (q (q (w 0xecc267843909d6 0x136413a84e1006a 0x135c11084e509ba 0x10e606182d8838b) (w 0x18fa211c4230425 0xe9c1c341c5838a 0x11e613e83768877 0x121a240c2570bf1)) (q (w 0x188e0c1859781e6 0x9f42cb463f86ee 0x135c11081c50c7e 0x13420e2c4dd006a) (w 0x119e06180bb08ce 0x84a2cbc14106ed 0x113421f44318862 0xd34002824e887f)))) (q (q (q (w 0x68c225840f045a 0x18fc13683b3099e 0x185410f803509ae 0xe2c16283c909ba) (w 0x103e27081c50736 0x12bc225c0f909a5 0xf64176844d83de 0xe6c26e80350cb6)) (q (w 0x103c27541c5838a 0x23c15341c5838a 0xd24020824e881f 0xf5c275463f8696) (w 0x191a320c2dd05c6 0x93a0e2c4e1038a 0x179c10f804109ae 0x71401a83030692))) (q (q (w 0x134c0eb8416849f 0x50409a81fb09a2 0x61c1c781250782 0x440c78118882f) (w 0x105c19083230042 0xf74275843b05c6 0xe340208143070e 0x136c12b84dd0bce)) (q (w 0xd2426b824f0442 0x7160e280350606 0x69a127c33106e5 0xf2220bc1a9003e) (w 0x83c18346478366 0x192e03f8092860f 0x942116c2090459 0x82c2cc42518416))))))) (q (q (q (q (q (q (w 0x185e15186168b33 0xcba113c203044d 0xc441cb432f861a 0x816102828a872f) (w 0x43a095c1050255 0x42418041038206 0xa2e02885f2821f 0x622180c20907ed)) (q (w 0xf8c0014189820e 0xf961f2800287c7 0xa1efc3df0005 0xfe4085400387c2) (w 0xf8620f82128217 0xf7a109c4210425 0x11cc08543df88e6 0xf8623983e08217))) (q (q (w 0x84a001c4610005 0x110c21a421388c2 0xf8e22183e287ef 0x10021fcc4430845) (w 0x10641f244018832 0xc2c103810e87cb 0x81e1078304821f 0x4220cc20f0021)) (q (w 0x14ec008441f8a7a 0x108e2f6842a8843 0xdda21ac1a30325 0x50c0e7444384be) (w 0x70c1a2446183a6 0x11ce1b0833c8387 0xe3229dc29b0c41 0xf6a29ec389053a)))) (q (q (q (w 0xe6c32c45f382a2 0x19760f681fe8c43 0xd02330c2e90c5d 0xe2a331c5fb05fe) (w 0xf9422a4665874e 0xf9421b4667821e 0x61c144838a8cd3 0x19b60df81a88cd7)) (q (w 0xd02337c3310c61 0x2842f846718c12 0x8ac2f84673813e 0xf3c2d882648ceb) (w 0x10aa2d8c3530492 0xea427446718ce2 0xdac21482648cef 0x19ee1d784e08cf3))) (q (q (w 0xf6c25782a501ad 0x19f605b84670176 0xdc233fc01b0021 0x7840ff468182d6) (w 0xdaa342c1810d07 0x6c40fe468786a6 0xb742f986408d13 0x135c110839d0be7)) (q (w 0x81400986688c83 0xb64133812900f6 0xd1c13284d105aa 0x138c17f818d0492) (w 0xa340e283870716 0x16dc2fd83ad099e 0x190417e84450bd2 0x135c1108291073a))))) (q (q (q (q (w 0x139c27484c709aa 0x1a22094c4e504ea 0x3bc269849b03e2 0xeb4267864181ea) (w 0x136c27482e5095e 0x89c10882048cd3 0x1ec1f28427086e 0xb5416c8013005e)) (q (w 0x17a42db84378b1a 0x19a417e85eb088a 0x9d426384d50492 0x189c18984db09ca) (w 0x93433a466989d2 0xc0c14783490caa 0x19a42718035038a 0x4a427384e90c4e))) (q (q (w 0xb62094c4d909b6 0x7cc257462788ce 0x19a616e82e507ba 0xd8433ac1f307b9) (w 0x1a2e17284af05ba 0x134c346c0ff0935 0xa9c0f8808f0d1f 0x8841ce828d07b6)) (q (w 0xb7417284af0d16 0x5241bb42a789ae 0x11142db86268d23 0x9b4348462785fa) (w 0x60422546278c4e 0x9741778377095e 0x9241b0862707ba 0x1a4e31383d88897)))) (q (q (q (w 0x9bc218c4310409 0xb6417e807b04e2 0x117c21f85b305aa 0xbfc34983510682) (w 0xa441ce828d070e 0x924153844b0442 0x139c26a84df09ae 0xcf412e859a854f)) (q (w 0xf72225c30306fe 0xd2412382570c4e 0xa3411086690896 0xa9c2718035038a) (w 0x136409484e709ae 0x89a094c4eb09b6 0x99c2c682278026 0x16cc17e42a784ea))) (q (q (w 0x137433b81288897 0xbb417782208253 0x7c4313c3dd0b37 0x3a407a84af09a6) (w 0xbb4257469389ae 0x121a33ec62f0cfa 0x9b413b83770306 0x119c31384ae8d2b)) (q (w 0x2ee16c84d70176 0x16dc15b828905a9 0x19e404e84630446 0xeb41dd84cf06d6) (w 0xd4401a84e30492 0x119e13a82c30936 0xa241a4824705a9 0x2ea313c1c50606)))))) (q (q (q (q (q (w 0x1a5e31384e30492 0x119e26d84670d25 0x117c21f867d05b1 0xa341c382ff0682) (w 0x138c1108249073a 0x135c1a8803506c2 0x136423384e50d26 0x19dc27384e909b6)) (q (w 0x193c153446789d6 0x138c12483ab0776 0x19a415f8351006a 0x109417c84e709ca) (w 0x135426f82e107c2 0x103a17cc2bf0576 0x8821ddc39d051a 0xbe41dd840f8d16))) (q (q (w 0x119c16e82e5095e 0xb0c24d867709ce 0x13a426e84d70252 0x4a627584db09b2) (w 0x4c213807b07c9 0xb5416c82f98062 0xd142f582a70b1a 0xbdc271832b0492)) (q (w 0x131c26a8351006a 0x138434b83e584ea 0x17ec2db85e90756 0xbf41d484e7088a) (w 0x139426e82b904ea 0x19c2213c4eb09d2 0x109422982a7021e 0x1952153c3e107f2)))) (q (q (q (w 0x88c2fd834105fe 0xcac1b5865108c6 0x9241d584e1054e 0x137c1a8803509c6) (w 0x139413a84e909aa 0x12bc33b867509ce 0xb7417082df05ca 0x13ac26c84dd084e)) (q (w 0x109e14f861e8657 0xbf422285b70175 0x71427182490d2a 0x139c1b182b90552) (w 0x13ac26c84dd0cee 0x2ee26d81290656 0x134c26b85930d19 0x8841ce83db03e2))) (q (q (w 0x13ac27384d706c2 0x119c213840e88cf 0xb7417284af0cee 0x135c094832b0176) (w 0x2ee27584db09ba 0xc0c094c2b10ca9 0x139c0e283ab09c2 0xcae27484e30752)) (q (w 0x103e11483330641 0x12bc0f8818503fd 0x3f407b84d3090e 0x8a419040fd81fe) (w 0x3a432084ae884f 0x13ac1d68467899e 0x86c31f461f89d2 0x138c181832b0c83))))) (q (q (q (q (w 0x18a4270835106a6 0x13a426b861f0756 0x139413a867709ce 0x187e181840e8657) (w 0xdca327c07b0409 0xdd211ac239046a 0xd2328c377047a 0xfdc22946698c3e)) (q (w 0xd0403d810f040a 0x16dc2fd863b05aa 0x13aa1fbc3cf08ea 0x9241fb867186c6) (w 0x139c1a8866909c6 0x45c193467d89c2 0x93414785f10456 0x187c1a4863f038a))) (q (q (w 0xb52126c4d70606 0x9922f8c63b0c9e 0xbec113c267044e 0x10cc2f8843d085a) (w 0xd541f08213084a 0x92426a84df07ee 0xf640f982f28427 0x103c15b837f07ae)) (q (w 0x2ec10d821d046a 0x934271821309d6 0x1384267809d0cfa 0xae41d583ad0772) (w 0x19dc27382bb057e 0xcac27482c30936 0x163417c8226846b 0xd142f582d505b2)))) (q (q (q (w 0xca42c884e30492 0xf9417b822f0452 0x9d426384d506a2 0x190431342bb89c2) (w 0x17aa15fc4d70606 0xafc2718249086e 0x17a42db85fb0576 0xbf41d5844509c2)) (q (w 0x13a426384d504ea 0xaee11a867709ce 0x8841e7836109d5 0xd4426b8291052a) (w 0x936334824c852b 0xbc009807b0ccd 0x99c16c82d50682 0x17a42db85fb04ca))) (q (q (w 0xafe12482fd088a 0x17ec1a082ff0875 0xa54110847506c2 0x1ec14484310522) (w 0x137c26b82d905aa 0xa461a884e709aa 0x2ec1fc8393079d 0x11d41a0810f08a6)) (q (w 0xa4421e85b70c06 0x138c27484d509be 0xd4427384e1049a 0xa4419986308523) (w 0xafc136827104de 0x8d426384d506a2 0x133c12684e30492 0x13a41d584e1075a)))))))) (q (q (q (q (q (q (q (w 0x19dc27382bb09ca 0x814108822684df 0xc1ef8433084a 0xb54017801300f6) (w 0x16dc132826705b2 0xe17e84450bd2 0xa009c18306ed 0x138c124826f0d2a)) (q (w 0xeb427084cf049a 0x8d415d84e50756 0x139c27484c709aa 0xc0c1a4402f8cee) (w 0x9241ae84e280f7 0x8461468386840b 0xe7410842358542 0xbc17186708423))) (q (q (w 0xb9425782dd0cea 0x93601782e309d6 0x17a42c884630cad 0x139c153822709c6) (w 0xf84212827509c2 0x8a410284d509be 0x2ec1a884e1045e 0x13ac16f82e10cee)) (q (w 0x13a41d5802f05c6 0x12bc33a824d09ca 0xb7417182e509d6 0xf9c22b402f805e) (w 0xbe01784da8177 0x816181864900f5 0x89e19382390645 0x18fa117c1e503a1)))) (q (q (q (w 0x936181807b04ae 0xd3a137c0c703a1 0xbc26e4271826a 0xa460c681a6805f) (w 0xc8c19080210231 0xa9e19b8220852b 0xaee16482c50441 0x88215fc335084d)) (q (w 0x802161c2d1059e 0x9742c742cf836e 0xe941e442df853e 0xd742fc83dc85c3) (w 0xbee0db83ca85f3 0x6560e880870329 0xca4190432b839a 0xa7418e82b686ab))) (q (q (w 0x2741e583c90356 0x184c1b5429d836a 0x11dc22483e9079e 0xa741704393888e) (w 0x133c077849b036a 0xbc27384dd0762 0x19d2170c4e70cf6 0xb94257839d86ba)) (q (w 0xec423343d785ba 0xb8617084dd09ce 0x134a1efc5fb0c55 0x6cc34743e181fe) (w 0x133c212c1b507cb 0x10c61b383dc884f 0x1394243818306f1 0x10ce136827504ee))))) (q (q (q (q (w 0xb8416680ef0935 0x16e416c42e1805e 0xb8617084dc886f 0x904223c2a90389) (w 0x8dc15581c48893 0xb2422342378b22 0xdc2155c2e1005e 0x10b41f4826700d6)) (q (w 0x18fc21e825b04aa 0xd43138275048e 0xcc419a84e5040a 0x13ac17184d70606) (w 0x4dc339406b8652 0x71411c82b6888f 0x1344235867288a7 0xa2405b80c308a6))) (q (q (w 0x80222bc2d505b2 0x3d424d84d3036a 0xfa41b8816b01de 0x9d41948457087a) (w 0x188c23c848688af 0x6a202bc26700ae 0x111c2298385084a 0x115c1238349069a)) (q (w 0x10f42168056888f 0x1142229c2d500af 0x91c1a685f90282 0xa34110869508a6) (w 0x139419b81c50512 0x11420e2c4d7088e 0xb8c0e2814d02a2 0x13841d984cf09d6)))) (q (q (q (w 0xbc17082ab00d6 0x63409a81cc80d7 0x13841818294888f 0xf2c21284cf0766) (w 0xaac170802f00d6 0xf92035c4dd09b6 0x13841d984cf059a 0xe642248237078e)) (q (w 0xd741eb81c4846f 0xe6426e8237078a 0xd4126865a838b 0x133a01ac4d7066a) (w 0xd427083b3038a 0xe6426e8237078a 0xbc170806b09b6 0xc1988644806b))) (q (q (w 0x1ae26384d509c2 0x71613a835305ed 0xc1411bc2a9070d 0x135c03582ab8626) (w 0xefc12482e106fa 0xbc27182b905c6 0x1354219800285ef 0xf5e170837d098e)) (q (w 0xbf418a83df0889 0xf8218ac275038a 0xb1426b86350302 0x126c1eb831509ca) (w 0xae4171802f059a 0x13ac17b84e30492 0x1aa17bc03509ba 0x135c155406b8be6)))))) (q (q (q (q (q (w 0x12bc0f883e08557 0xf5c16e82e507b6 0xb3424d82ab00d6 0xae4271824906fa) (w 0xbdc170802f0732 0xf22035c03509ba 0xb62155c02f084a 0x17a42db826701be)) (q (w 0x9d41a9836b08c6 0x18ea06fc2e30492 0x189426880c300ae 0x15c144845280af) (w 0xecc26782e30d2a 0xe6c110836509c2 0xc141d984cf0556 0x1394198833709c2))) (q (q (w 0xbc17084d701be 0x15e19484e30492 0xfdc2db829305a9 0xf3c18b82fd08ea) (w 0xd4c06f85b10726 0x37e171824904ea 0x1354001826d0c61 0x924170837d098e)) (q (w 0xe27582e309c6 0xdf416082bd0425 0x190a109c2e305c2 0xc109849b036e) (w 0xe3c06f84e50796 0x138c2758057078a 0xe01782e106fa 0xf2c00183b3084d)))) (q (q (q (w 0xe2758057005e 0x14ea02bc1f30899 0xdac11084630cc6 0xf6c1ec835104be) (w 0xecc270833500ae 0x135c13a8425099e 0xf1419483c90492 0x15e01782e10732)) (q (w 0x133c0da80fd0935 0x139419884e10766 0xf241e284e300ae 0xbc17080030732) (w 0xe01a84dd00d6 0x73a017c41d021d 0xc26d4035831a 0x15e13a86868007))) (q (q (w 0xbca035c04d00dd 0xe6432d83d903d6 0x3f60c6865281bf 0xf62109c303057d) (w 0xd6c009429386ba 0xf2c0da82948557 0xb0610e82f2857b 0xe5a0b8c17107cd)) (q (w 0x1832170c3f908de 0xe6c1c342f784ae 0x47430d4305851a 0xb641f880e0862b) (w 0x95c30843378186 0xe5e19882bc8727 0x19521ebc3350789 0x73a1efc3210482))))) (q (q (q (q (w 0xfac0e443e18b4e 0xe00184d887cb 0xf621f8c42f08bd 0x5ac0fd43f7829a) (w 0x7c042801087f3 0x1076181834e810b 0x59a1aac2ff06a9 0x10dc17e442580c2)) (q (w 0x5dc0b244278186 0x59c0a081688867 0xd2c12c8636886f 0x5fc32e4449869e) (w 0x36403e80dc889b 0x1e4121863880fb 0x5240a683dc88a3 0xef61de83ce88a7))) (q (q (w 0x115e0e880870399 0x35a19ec25f0679 0x1682233c0d5029e 0x42235c36f024e) (w 0x64c1c6446f8106 0x121e147859e88ef 0xdd224dc1130355 0x46419344af828e)) (q (w 0x104620881c8898f 0xbca22cc4590689 0x133e1ed83d904be 0x18f2268c31d0239) (w 0x7a41ec44d58732 0xe1c044819306ba 0xd3a26bc3990712 0x17f212cc34b04b2)))) (q (q (q (w 0x15424744d982de 0xecc277405580ba 0x152226fc52709bb 0x1592270c4f30766) (w 0x15ca271c4f70766 0x1232272c4fd0766 0xd2a273c52501e6 0x3c427344e986b6)) (q (w 0x18da273c07901e3 0xd2c0a881d1007e 0xd3e09a8259069e 0xe241c380890326) (w 0x15e41d9850289d7 0x163e13a82668b1b 0xdb413a816f0a41 0x5440e8459186d6))) (q (q (w 0x174290459f8696 0x4ac1f183fe8b43 0xffe0a1816287c7 0x19fa2d8c42304cd) (w 0x16e60b28163006e 0x4b42f8c1d108ae 0xe2429e83a68be7 0x18360d081ba8bfb)) (q (w 0xe8a308c223064d 0xd741a543a388b6 0xe8c1d0445b8262 0x9dc13d854c8743) (w 0xb8c17284c484f7 0xf9c22a810e8747 0x996124826487cf 0x1582309c1110359))))))) (q (q (q (q (q (q (w 0xbae1d184b905d6 0x17da1d1c39907b1 0x7c0b345f785d6 0xbca30fc46f0032) (w 0xa8c2cd862384ba 0x18d609884e88c4f 0xf1c1e482410675 0x87419d83ca8483)) (q (w 0xa8612083a50542 0xa16142821b050d 0x58a141c21f0505 0x7fa143c147029a) (w 0xe04183463982d6 0xf6431383dc860f 0x18fe19883748c4f 0xb62320c3630d21))) (q (q (w 0x9fc11046438492 0xd0e09383428c8b 0x33a324c28f0719 0x2240cb464f807e) (w 0x198e0d486578706 0x199e0b981ef03f5 0x65a01cc03902c5 0x19a60d581a70106)) (q (w 0x59a206c13d0819 0x6dc32640398072 0xc2610783088ce3 0xbda042c20d0109) (w 0x8341c942f78416 0x19ce09884328727 0xeea309c0a10c25 0xc4417043bb858e)))) (q (q (q (w 0x41608283e285c3 0x19a14ec2c50539 0x18da032c065000a 0x1061a4834b0082) (w 0x1312033c2ed0775 0x58a1ddc56f01d2 0x95431b43e3828e 0x65c003811c898b)) (q (w 0x19de01e85b8832f 0x19ee1918227067d 0xcba33ec09f0021 0x44400840bb8176) (w 0x124413c8546865f 0x19fe12482da84f3 0xaa343c13102c5 0x2740d4468b8486))) (q (q (w 0x1a3e0c685fc8d1b 0xf7222ec45d068d 0x51c0e6469186c6 0x74401f80c88d27) (w 0x82c138403f88ae 0x79c0e84271841e 0x1a5e0c681cc8d2b 0x6a234cc09f0351)) (q (w 0x7e0c68291003e 0xf62148c3c3056d 0x7540e6469b8742 0x81c11583248d3b) (w 0xe960c683a48d3f 0x7340e980370c09 0x1a8e0a480388d43 0x2060e980810351))))) (q (q (q (q (w 0xd2a352c14d0d35 0x10440ac46a7829a 0x1aa60dc83c88823 0x13e2355c12d08ad) (w 0x1692356c4ff075e 0x7ea22cc12708b2 0xf1a357c1ef0302 0x9242aa43c78732)) (q (w 0x7941ec46b18a8e 0xec41d985748d67 0x6041ba46ad8d5a 0x7bc35783d90782) (w 0xec427a46b586c6 0x15ac1d884f68d6f 0x1aee1d884fa8d73 0x3ae07580ef0921))) (q (q (w 0x99a35ec3a90ad5 0x58a0acc1590b6a 0x26c00845b58292 0x1b401446bf8132) (w 0x2c0c9406d847e 0x1b0e0bc81fe8d83 0x83c10682190875 0x1b1e0c6838a8d8b)) (q (w 0xb62364c17f03fd 0x44c14342d987ca 0x1b2e092834487cb 0xe461c8839507cd) (w 0x1a821cac3bd05f9 0x4f40b243bd8272 0x7242dd80e087cf 0xb0c31082208b77)))) (q (q (q (w 0x18b6316827d04fe 0x10e2350c01b023d 0xe641ed43eb87d6 0x1b3e13e80408d9b) (w 0xddc11d825f0441 0x67c203815c8477 0x16ee0e485bb0826 0x135a368c2e307a1)) (q (w 0x2240c944d78606 0x8ee14f823a8da7 0xd3236ac2490871 0xa9a36bc141029a) (w 0xa9e1bb837906ca 0xa9c13ec27d0c89 0x69c01c861e854f 0x189a1b2c1130936))) (q (q (w 0x9fc1bc449b8ca2 0xb441e5427f8666 0x10e2199c1b5066a 0x924303437985ba) (w 0x104609384108c0f 0x9ba058c0170161 0x51c0e8426f8272 0x73a313c1510c3f)) (q (w 0xc0c12c464583ce 0x1b6e1af834c8db3 0x18fe0a881490c7d 0x1b6a153c183054d) (w 0xcc427e46db826a 0x9d424a44f989f2 0x59213dc27b091e 0x176a36ec12d02ea)))))) (q (q (q (q (q (w 0x7a434946df83d2 0x6560a381948d27 0x1a4230fc1e90c3d 0x187c34d469183d2) (w 0x187e0f481cf031a 0x192a34dc2490c75 0x8b415b46e1854a 0x157c1d684f48dc7)) (q (w 0x162c1d6850289eb 0xf740ca86928b17 0x1b961d8852c832b 0x472261c3ad0985) (w 0xb3414e808f0162 0x2c60da809d0356 0x634373c3030bf9 0x1bae06280108dd3))) (q (q (w 0x191408b86ed818e 0xeac0c6861b0aca 0x14e42b683a90ad6 0x4e1b180128c8b) (w 0x6be08681af0355 0x135c377c3b10ad5 0xecc28846f18aca 0x130e26184b08de7)) (q (w 0x1bd610782090641 0x7420cac6cd0329 0x1c06446f78266 0x4cc34a46f9800a) (w 0x1400380ce8267 0x98c03e864e8d2b 0x194c0d280b28df7 0xe7c11083330486)))) (q (q (q (w 0x6d416183cb0792 0x7cc17784308587 0x10c609a85e6873f 0x8b2099c0c70265) (w 0x1bf631b82b7000a 0x111a2bbc3af0aed 0x134415b444783d2 0x6ac0598657002e)) (q (w 0x6d42d6868d0792 0xd740f983a28167 0x27416680b289a3 0x1bfe1ae824c8167) (w 0x105e2ed84170021 0x31c380c0c50b85 0x15a431684908e07 0x14e40b5816f02da))) (q (q (w 0x5541ad85668c5b 0x382382c125024e 0x7440ad80b7033e 0x11b4092840b07ea) (w 0xada1b6c36d09b2 0x176c38186bf0456 0xa541c0837f039e 0x13661668539078a)) (q (w 0xd441a984310acd 0xca4198856906da 0xc2a3805d09b2 0xeb42b683b10ad6) (w 0x39c25d81e709ee 0x15bc27b83b30aca 0x18b42b5436d81ea 0xecc1d8856d0aca))))) (q (q (q (q (w 0xbfc3084431875a 0x151c358834704d6 0xc218836c89b3 0x166a1b6c0f509ee) (w 0x7a40ca83c5066a 0x39c16683990976 0xec42b685650ad6 0x143429c83ad0766)) (q (w 0x3d4286836d09ee 0xf241d2868c832b 0x2c616681b50162 0x3d407384bb0c8a) (w 0xe7c161436d813a 0x27429c81b50356 0x73c08b87008587 0x15940c6861b0dbe))) (q (q (w 0x15b41d483ab0ad6 0x39c25d85bd0586 0x274286836d079a 0x3620cac0f5032a) (w 0x1ec12682550df6 0xc14110835f00a2 0x73e18185390426 0x73c161c0e70975)) (q (w 0x15942f183b10ad6 0x159c0e084f70766 0x1742b781d70822 0x15540ca80c30a8e) (w 0x7e20e7c0f50006 0x101c20d815b035e 0x1b9a0d7c4130b2a 0xea40e3856b030e)))) (q (q (q (w 0x15b41d58565035e 0x159c0e0809d0166 0x1742b781d70822 0xc2aa80c30a8e) (w 0x8840a18258835f 0x15ac1098303060a 0x73c1d983b10aca 0x159c0d784f70bc6)) (q (w 0x151c02e85390822 0x75c2aa80c30006 0x6be0ca80f50ade 0xd6c15583030d9d) (w 0x57408684d90ace 0x1594203842d0c06 0x73e0e483ab0826 0x159c0a985e70be9))) (q (q (w 0x73c09281270e0a 0x179c2b341f98ada 0x50c0e785f5024e 0x15ac0fc81cf82a2) (w 0x13dc059856d0752 0x5b42b484910862 0x75c0d7816b02de 0xc2a3805d0ade)) (q (w 0x15540ca80c30382 0x1ac422c41af81ea 0x135c1d1856706a2 0xecc2b285e30dde) (w 0x7e627b854700ba 0x13dc1d986f10bc5 0x7e40ea84110ace 0x1554061854700ba))))))))) (q (q (q (q (q (q (q (q (w 0x84e1d5856483f3 0xde41ee42ab8ada 0x116420283510bda 0x1742aa86b10b4a) (w 0x9341ee436d8a8e 0x1af429c82ab06ba 0xdb62b6836d0ace 0xdb407381f30975)) (q (w 0x70400181f90166 0x7e60d780f5032a 0x14e41b1849b0025 0x12440b5816f0ad2) (w 0x7540e7401382da 0x2cc2b686bd0ada 0x151c02e843109ee 0x5ac2aa80c30382))) (q (q (w 0x5b4248816f0ad2 0x1ac42b3416d8006 0x7e40b6801282df 0xc07a8195035e) (w 0xd4c13a84648027 0x2bc370868c82db 0xb340da80b10792 0xd6423c40b1813a)) (q (w 0x152c1a9854c832b 0x3e607c84b6835f 0xd2a0e7c3070481 0x1b4c1c441f98286) (w 0x166c1794241870e 0xf641ee86510546 0xd2412b83dc860f 0xe041ec436d83f2)))) (q (q (q (w 0xd040928351039a 0x7a417f8309068e 0xdb61b6804086f3 0x12321d2c01309bd) (w 0x9b413b83770306 0xe8c0f482408307 0xec41a8852d0732 0x163c2f484630b22)) (q (w 0xe5c15e852b0652 0x9de29084ef09a6 0x18241bc860f068d 0x1964295858f0856) (w 0x9dc17f83090732 0xe942928249059a 0x134c2d085210a52 0x177c00985230026))) (q (q (w 0x10a42c742778026 0xe5c194852b00ae 0x149412482cd057a 0x148c26985a10a42) (w 0x4c2ef8013074a 0x1414313824e86f3 0x10e4295826d016e 0x10fc2c782670c76)) (q (w 0x9b61718249085e 0xe3c1c0869d07a1 0x49409386590a0a 0x11f431583470a56) (w 0xbfc166826d08be 0x14942ef82e30492 0xc2429185a10a42 0xe9413b853106f2))))) (q (q (q (q (w 0x9b600984d30a52 0x91c2c784230871 0xd4409a807b0a0a 0x884171846504b2) (w 0x13ac1828531071e 0x147c1d8852d09ae 0x148413a82bf09de 0xaf41cb83290a56)) (q (w 0x9b41d28525059a 0x148c00984d30b42 0xc0c37242778026 0x13bc13683a504ee) (w 0x9b600985df0026 0x4c29383af0a59 0x2cc2eb80b084ef 0xaf613681b5059a))) (q (q (w 0xd1e29783ab0a4d 0x9de0098277057a 0x197a15ec0e90969 0xe7c0494379824e) (w 0x2cc11080af012e 0x6d414e82cd013a 0x147c05980b10666 0x24e13b826d0026)) (q (w 0x9d429583630305 0x2c6172862e812f 0x2dc061861f0a09 0x8a415b828905b6) (w 0x19c1cf85930442 0x10ac2f680b1096a 0x25c1d482670a5a 0x2742d085230492)))) (q (q (q (w 0x9dc136851f0a4a 0x134c29480930a5e 0xde2033c0130a42 0x17f4282818707d6) (w 0x117421c40978d1e 0x5441ba40b1824e 0x56c092816b039a 0xd440c140b382ba)) (q (w 0x1824217834104ce 0x2ce05984050812 0x14ac2c783f10c55 0x186c086831b0166) (w 0xbfc0588505031a 0x92417185dd012e 0x149404e85a10a46 0x134c049827704da))) (q (q (w 0x14a403385310a42 0x92c16d40678026 0x24c2ee40978182 0x63c00840b38026) (w 0xc0c1ae836c8183 0x18ec211858e8307 0x107427482470a56 0x10fc31d424b8606)) (q (w 0x72c03d8415048e 0x30c1258125028e 0x1ba42fe8505030e 0x168429181830a62) (w 0x134c29280b30606 0x19c049827704da 0xf3a009c0130a42 0x7bc1fc40678b7e)))))) (q (q (q (q (q (w 0x13f402e827502b2 0x6dc35a81270492 0xec428084ed09e6 0x4c00186bb0752) (w 0x5b427c407b8d6e 0xb8c049c38f0652 0x140c0db85d50b5a 0xec428084f309f6)) (q (w 0x1ab418980130752 0x1a9203dc6b700f6 0x7940ff81fd036e 0xcaa059c07b0026) (w 0x5b60f181ff0282 0x6dc2ea80930b59 0xec428084f30a06 0x1aec18982eb0752))) (q (q (w 0x1ab403d816d0166 0x5ac0ac407b8026 0x160c0ea827503f6 0x30c12483970b76) (w 0x15740db82cd00ba 0x145c09383ad0b12 0x1ab418480030026 0x1ec2be854f09fe)) (q (w 0x5b407484c08127 0x1ae4009807b0126 0xf1c168833a80f7 0x168c0db86b50bae) (w 0x17ba049c01300f6 0x7bc0fe40b383e2 0xf74311837682b3 0x8440f7818106c6)))) (q (q (q (w 0x2ce009807b0166 0xc1a0b6c1ef0025 0xd8c1ee837704ba 0x2cc107816d0302) (w 0x3cc24a40b38026 0x56c201846306e2 0x4340bf805504f6 0x5ac14a867b0652)) (q (w 0x5b40fe81ff036e 0x2cc04980030026 0x5b60db8158821b 0x3cc1f483710929) (w 0xca405b80e107e6 0x2a4053824501a6 0x164c11482b7012a 0x130a04ac39f0b36))) (q (q (w 0xdfc04a80a981d2 0x15413d828507b2 0x172c0bf814b029a 0x7bc0fe81ff02d6) (w 0x2cc086820f02da 0x24c03d80030026 0x3a407984848127 0x2ce0c082ce812b)) (q (w 0x43615982a9015d 0x2a20b6c5c90025 0x2cc0c081ff03da 0x52416740b38026) (w 0x4c0c1c1b703fa 0x3cc0cf84888397 0x102c1fa815b01c2 0x15ec34d855a81c3))))) (q (q (q (q (w 0x11b41b885870a9a 0x36405b80e10882 0xcfc10d821d05e2 0x12520adc27b0652) (w 0x122c249849708d6 0x5fc13d805501e6 0x72c054865d02d6 0x24c05980030026)) (q (w 0x2cc34280128167 0x6dc0f081fc833f 0xe1415c82b68397 0xb8c190844f05fa) (w 0x13d411580e102b6 0x169c04d85a30b16 0x15413d86c5018e 0x7440e68095016e))) (q (q (w 0x7840bf81410296 0x4c341816b0396 0x67c059807b0006 0x7bc0ff40938126) (w 0x13dc16785e08137 0x1782063c1810167 0x26c0f7814d0746 0x9e402c846a8137)) (q (w 0x5ac0bf85470922 0x15a404d856f0166 0xc009850d018e 0x24c27b856700f6) (w 0x7f40db85e080b3 0x24c27b801303c2 0x6c40ac405980b2 0x24e02e850880f7)))) (q (q (q (w 0x4c02c81b10b91 0x13b41d6851880b3 0xe8418185a28137 0x7bc1ae836d07b2) (w 0x4c0b681b700b2 0x31e05485e28167 0x5b40db81ff03da 0x38422041598026)) (q (w 0xb8c04d84390186 0x1540b5858b09ea 0x91c05985e30006 0x5b40db817f0dae) (w 0x15602c81590026 0x1b5a059c1e303fd 0x7840fd8135007e 0x15400980590c9a))) (q (q (w 0xcac2f385a281c3 0x7840598135029a 0x16402a80e1036e 0x10742d140b38026) (w 0x4d419581b7007e 0x16407081e10166 0x12ea01fc0550026 0x6c42e3405581ca)) (q (w 0x6c40fe8013007e 0x1b22009c013007e 0x3fc295403f83c2 0x3bc25040598956) (w 0xeb42c240b381ea 0xecc25440e189fa 0x5fc24140e5893a 0x12620acc0f301de))))))) (q (q (q (q (q (q (w 0x7fa0adc0ef01d2 0x55c009816b82b2 0x55c00980b282db 0x4c0f6815a8303) (w 0x120a0b6c16d02ae 0x15220cfc0f301de 0x6020e5c5510756 0x6430d416d82da)) (q (w 0x7ec0a580da8303 0x974178424b83da 0x14441d5851884db 0x27c050841884ef) (w 0xea41d5857484f3 0x9ec2bb858884f7 0xa4e0f7829284f7 0x19a214ac0c3038d))) (q (q (w 0x156a0cbc653032e 0x8fc015429d8c16 0x17ba11fc06f00ea 0x5403642d183da) (w 0x5660ac80b280db 0xe4205dc30d0175 0xa0a084c3110212 0xd4c2b34283843a)) (q (w 0xc1e106838685d7 0x1a5c186c14103fd 0x44c33d431183ca 0x4ec13885f08667) (w 0x15602a849084e3 0x7b42e7436d812a 0x44c1ff81fe86e3 0x5cc0fd439182e6)))) (q (q (q (w 0x71a1cfc1ed072f 0x10ea05cc1db0172 0x408143a18a76 0x41c085818907fa) (w 0xc2c18783428003 0x5740cc81210002 0x49c2d283790392 0x40e0c383788003)) (q (w 0x1a62083c17306c9 0x17c1f3410b831e 0x57607a82bc8243 0x149a0c4c0f50a41) (w 0x19fc290419981ea 0x170215ec5290a46 0x108c132430b81ea 0xd0e2398220861f))) (q (q (w 0x40608080ff0905 0x5a21d2c53b05e1 0x5cc2e64169825a 0xf360c78648878f) (w 0x8b21f3c1bf0355 0x82432a42398472 0x2e428443eb842a 0x4941f740b9896e)) (q (w 0xfc60dc83ca87df 0x83c106800f08ed 0xc3e187864287e7 0x16042a986430ac1) (w 0xfe637984ec87eb 0x15fa14ec29d0ab1 0x129a1fec4fb075a 0x15c2075c19f01d6))))) (q (q (q (q (w 0x151a0cfc4fb0766 0x3d42ef41898312 0x100e07a852887ff 0x3d429144058ace) (w 0xc3e061830e880f 0x182a204c0ed094d 0x1ac40eb84390b7e 0x14942b485550ace)) (q (w 0x104e2db86428823 0x16dc23a860b01c1 0x12d407184a0882b 0x107607684988837) (w 0x76e05e81db05b1 0xa7629181d70539 0xa7413a844b08f9 0x9d4213429d8ab6))) (q (q (w 0x101412480f50a56 0x70c321429d853a 0x70e2fd85b70492 0xbc2211c3ad09e1) (w 0x1242213c21b043a 0x3ee08084a701f6 0x302080c16f0871 0x59c01c81ad00c2)) (q (w 0xbc20b7c09d0226 0xddc1c5825d0536 0x5f40c3838f06a2 0xc0e383d107a6) (w 0x16dc09383ed08ea 0x92432182d90882 0x3c416e84050186 0xa9a093c1d70312)))) (q (q (q (w 0x5bc2ef42d98c42 0x20b7c17d05b2 0x16841bc8337033a 0xdf4189816f0006) (w 0x5be06180b30a52 0x14ec1d582a70a5d 0x14940b782070a4e 0x11041f6840b0492)) (q (w 0x30c321843d0c06 0x49c16e85290312 0x101c2aa412781e2 0xe92093c12702df) (w 0x676126830304be 0x63c00880610ce5 0xbc414d82a30716 0x4c0be81950242))) (q (q (w 0x129c1d984f7032b 0x3c407a80ed0aca 0x13ba16cc127033a 0x3c405983b3032a) (w 0x67416c85250a4e 0x9742214127824e 0xb6617f83a0832b 0x9b6337862104d9)) (q (w 0x5b4001817b0cb9 0xde616882f4866f 0xcf6178825d0679 0xa093c379024d) (w 0x5b40d98379873e 0x1c04186e2873f 0xcde19b82f48743 0x6141bd82cf08a1)))))) (q (q (q (q (q (w 0x616130825f04ba 0x15bc167c0f50a61 0x15ba1d2c12706f7 0x49e1d28127066e) (w 0xcde1fe84150da9 0xb741d2c0f50821 0xd4c314829c87a7 0x14ac297852904ea)) (q (w 0xb741e985210a4a 0xe4400143d3824e 0x33420ac16d080f 0xdba0e5c5470396) (w 0x7540e184630c72 0xff419b827506a6 0x15ca19bc5e301c2 0x181a20ac569082a))) (q (q (w 0xe4421e80030c06 0x10a612485650872 0x10ae23a85b70871 0xf3c1db83b90389) (w 0x10541a984290856 0x72c12483370756 0x48c11880ba838b 0x76402b836f062e)) (q (w 0x10ac21e860b07d2 0x161413a8439061e 0x9240e2856d099a 0xe442b841c58396) (w 0x15fc0b683ab0006 0x72c19b81c50ace 0x7161e9812705ba 0xeac0b684070aad)))) (q (q (q (w 0x7142af855509ea 0x6642b241c587a6 0x3d429741cb8756 0x6740e582318ada) (w 0xa18bc1c50397 0xe460b6833786e2 0xe442b643b78aca 0xbd40ce83b70756)) (q (w 0x2ea0e2c1c5062e 0xbf402b81230466 0x9d4222846306de 0x14a429283530386) (w 0x76426585210a56 0x3d429540bb83ae 0x15c11183548247 0x17ec1f482650682))) (q (q (w 0x9d423a847b0bd2 0x70e124860b06a6 0x10440c484030246 0xb74189819d0176) (w 0x2ee0e283b5024e 0x190a091c0830869 0x1a32033c35300ce 0x9960598233836a)) (q (w 0xd3409280c30391 0x11fc12f825707da 0xe3c15183d105e2 0x185416e8127074a) (w 0x49c21380bb038a 0x71c0c382648393 0xe3c1e8847f07da 0xecc277861505ba))))) (q (q (q (q (w 0x72429385250186 0x49c21380bb038a 0x89412982e08393 0xc3c033829705e2) (w 0x81c294829d0a76 0x149c28e837d05ba 0x30c292852b04ea 0x70432b8264844b)) (q (w 0x8b413c82b684cb 0xc1c08613027a 0x9940b6834d0692 0xa8c178825f04ae) (w 0x89430a8525084e 0x76429383b309de 0x109c0c481c903ae 0x7141da81270176))) (q (q (w 0xf1418c83868177 0xfb40818388824f 0x190c058844105fe 0x3aa058c0c30492) (w 0x4c0754103889a 0xbd409ec44d06e2 0x191c12040bb8176 0x75e05d816e8393)) (q (w 0x7fc0fe81b702b1 0xbd40e281d703da 0x129205dc0bb0aaa 0x2ec1bd415981de) (w 0x99c02e8336838b 0xfd4124843d085a 0x154c13a85610b02 0x3cc226849683af)))) (q (q (q (w 0x2ec0e282f50ade 0x39e073841c8177 0x15a20e2c29d0821 0x5dc11d41d985d6) (w 0xae416e8189038a 0x109c169801305be 0xdc40e580bb053e 0x109c17a82d30026)) (q (w 0xe1a0e5c0bb053e 0x19bc1b98207077e 0x6260e2818883fb 0x15520e2c2490c55) (w 0xbd2112c4a501de 0x97c0fe81890206 0xaa416f829f05e2 0x72c16682dd0572))) (q (q (w 0x102429241898176 0xb34132c0b30477 0x3aa133c0bb0396 0x73c0d44185830a) (w 0x3bc07241cf8366 0x99c0c281cf09c6 0xb340c4819d0692 0xbc417b825f0396)) (q (w 0x2ec14f82af084e 0x4a0c4c37b030b 0x109c17a82d306e2 0x72e0c480bb053e) (w 0x7f42c380c303ad 0x97c2b082dd0552 0xb440e7850283af 0xabc1a485790766)))))))) (q (q (q (q (q (q (q (w 0x6240e581d7033a 0x15bc17882f704be 0x61416f82f5084e 0x149205dc0bb053e) (w 0xf620c2c15d0586 0xe041f285ab0b6a 0x2740898333035a 0x5f413f41898026)) (q (w 0x129c0c4801302fb 0x166c1d580ed0aca 0x3c42b685e30a4a 0x6241ff41cb830a) (w 0xd1a0bec01302fa 0x2cc2cd817d01ea 0x2ec07881850396 0x97c10882f282fb))) (q (q (w 0x2ea0e5c24d0606 0x86c16041cf8dfe 0x7f602f830a83af 0x48e15981230b5d) (w 0x151a093c127056d 0x5b42b385550162 0x16ac1fb81630006 0xe2412081a103e6)) (q (w 0x6142cd8335040e 0xf142eb81c105ba 0x2c605d817d0732 0x17e412b83930df9) (w 0x72c30a83570746 0x2c4268839903ae 0x7040be85d70246 0x1b0c07540b18176)))) (q (q (q (w 0x72e009861882fb 0x2c406381f10ba2 0xca4234424d8176 0x12ec07184a684cf) (w 0x199a13fc15b04f3 0xa7613f82978362 0xc009816d04f1 0x2c4126829d0583)) (q (w 0x1a240be429d8176 0xa740f8824d0587 0x2170c0bb0162 0x10f420583ed0c06) (w 0xeac061805d0882 0x15b42b385470202 0xb74170800302da 0x6126819b06fa))) (q (q (w 0x15b40e783ab076d 0x2ec0f882c28203 0xc0b681008337 0x93414e80010336) (w 0x7c434482250162 0x2ec058824d053a 0xa6c09182b68003 0x97c19a83190442)) (q (w 0x7bc14983a3040e 0xe642eb83c50392 0x2ec0e080b10002 0x2c607c85208003) (w 0x614177859304c9 0x178a07cc0010176 0xa7c0eb82d300f6 0x1ee05d800101f2))))) (q (q (q (q (w 0x1ec2cd82cb0205 0x1ee05d80f90002 0xb4c0098297018d 0x414f80bb03ae) (w 0x5f400140c781f2 0x7c42c9816a8203 0x3e400080c705de 0xe2a03dc07b0176)) (q (w 0xfb40e381870552 0x12ec05e86430882 0x2f61cc85470ace 0xbf4058827500b1) (w 0xa5433582d680b3 0x16dc22783ed0186 0x93c02c40b1888a 0xaa41c380b1040e))) (q (q (w 0x97c12e82cd0572 0x133c0ea80bd05e6 0x403d8399053e 0x133c0f782dd0176) (w 0x1ec05d8399053e 0x3dc25c40598002 0x1642aa82cd094a 0x2ec2cd800100f6)) (q (w 0x166000807b0592 0xa7c267848105e5 0x1ec05d80590732 0x1ec164859b0002) (w 0xbc2000c0bb0002 0xc2a02cc2170432 0x14e4007800d0012 0x5b4344810080f7)))) (q (q (q (w 0x1641ea853900f6 0x83c10683f3070e 0x106a000c1c10002 0x6bc1e740b181ce) (w 0xa7c33782d28177 0x9bc1f040bd884e 0x39e08a8424818f 0x3de37681e7018d)) (q (w 0x186a07cc5a708c1 0x1baa080c1170142 0x48e34b8035007a 0x2f20b5c10103ce) (w 0xa7c16682f104ba 0x3d428640bd84da 0xffc2f1419b8a0a 0x417a819b02d6))) (q (q (w 0x109c19e40bd817a 0x6be05e82070a76 0x14ec17881770329 0x66a0e0c0bd040e) (w 0x3d426e41c78002 0x66605e84e30332 0x18f407e83c10c61 0x71c178825d0332)) (q (w 0x81c29d81af0382 0x5b428640bd817a 0xb4405e41af8006 0x5b426d40bd85ea) (w 0xf3c19681088383 0xfa43018475038a 0x92416a843d0b6e 0xe5402b410986a6)))))) (q (q (q (q (q (w 0x17ec2d9846308ea 0x72613a835308be 0x14340e482d90389 0x145428c81090512) (w 0x1424289851b0a0a 0x1a7a084c31305ba 0x7c608a81cf867e 0x9bc06380c50831)) (q (w 0x4240f381f1018b 0x14ec094843a83e3 0x2cc2f1412983e2 0xacc30d41f18026) (w 0x4a40b581f0842f 0xbd405e8109084e 0x9d42bd41098002 0x118c0fb836e8253))) (q (q (w 0x118a0b5c2750bf6 0x4ac1b780310826 0x43c22a840102e2 0x7740b5862b068a) (w 0x9240e1835304ea 0x146c28285150a1a 0x132428485130a1e 0x5a2018c1570626)) (q (w 0x8ac08a82b70032 0x640f380c48033 0x79c09681cc8033 0x3c200cc019070a) (w 0x4b40aa80c582ea 0xaec12f826103ce 0xb741be80310032 0x8ac08a83268033)))) (q (q (q (w 0x9bc37580c682d3 0x640b480f6818f 0x41be82dd0062 0x6617a8109017a) (w 0x9ac13482490251 0x3de03880f08063 0x5bc00c801304c9 0x1bb437b80f88033)) (q (w 0xb4095410983c6 0x115414784010b8a 0x43c29d843b02d2 0x724315834505fe) (w 0x1464286824906a6 0x1424289851b0a2a 0x55c189837d05ba 0x45419f8324805b))) (q (q (w 0xb40f180c70456 0xb408481ae805b 0x6400080bd084e 0x4040e5410985ea) (w 0xb40d781e30212 0x2f417a8001084e 0x73c0b4402d8032 0x7040f180c7022a)) (q (w 0xb428584270aaa 0x6405e82f50002 0x1b0c079848a805b 0x99a084c1c303aa) (w 0x17a415c82fb08c6 0x3bc2c785eb093e 0x42400185090126 0x1454286824906a6))))) (q (q (q (q (w 0x24e28485130a36 0x24c084c6710205 0x19c40ac409385ba 0x24c285810f8aaa) (w 0xbd40008019005a 0x1a3c2d14019817a 0x400c820704ee 0x24e1d984ec805b)) (q (w 0x24a08ac16d06f1 0x1444286819b073e 0x4a609c80108127 0x2dc23a83ef03a1) (w 0xd4c1248067079e 0xe3c0cf84e503ce 0x3b4292412b8c2a 0xb3407280ed8166))) (q (q (w 0x1384213858d0256 0x6401680010126 0x2f616e82f5017a 0x48c068812903a5) (w 0x3da068c18d0c26 0xc5430d80170036 0xf3431280d10566 0xbd40168093017a)) (q (w 0xbc4130825d0002 0x42400c82070a76 0x6417a80010126 0x43c0b74019805a) (w 0x401680190a16 0x67413b401985ea 0x168a016c0010032 0x1b1a049c019033a)))) (q (q (q (w 0x1b6a05ec29b0546 0x2f417880d184ae 0xb4049801901cb 0x67400083f8805b) (w 0xa8c35440938032 0xaec151861481ef 0x346068842705e2 0xb400083f90332)) (q (w 0x342084c019033a 0xbd4084809305a2 0x24e00c819d005a 0x24c00c80e5038d) (w 0x6cc08a850c8033 0x6340f1841681a3 0x640d9810b01a2 0xbd4000802d0126))) (q (q (w 0xb6000809a8033 0x24e00080e90965 0x166c15d83d70de5 0xb41cc809305de) (w 0x428684ed0032 0x24e07a84f6805b 0x7ac06380610db9 0x4c07a84088137)) (q (w 0x61401680f10136 0x186204dc5df0032 0x64016809b03ca 0x4c0b985f281a3) (w 0xb404d81e501a2 0xa7c07b409b8032 0x3440f484ce81a3 0x5342f840d18732))))))) (q (q (q (q (q (w 0x4c0f4812d0746 0x6404d802d01a2 0x49c37c80a281a3 0x75c26786150536) (w 0x6dc0a3822f08ae 0x1acc12f82bb0bae 0xb406886b503ca 0x34600c809b0732)) (q (w 0x51c35485f10025 0xe640f582bb07ee 0xfdc0ff40e585de 0xbb40f580df01ca) (w 0x26c1cc80d105de 0xb52016c019005a 0x1a5a04dc2490b62 0x4201ec035007a))) (q (q (w 0x4c36f81bf0216 0x6541a1810102ee 0x34612e80bd031a 0x19b206fc18d0dbd) (w 0x27c06440e5831a 0x62406f80f901ca 0xf4064409f8202 0xf3431e8617006a)) (q (w 0xbcc068809f040e 0x71c05e801903ae 0x4c0df403d805a 0x48c309801f013f) (w 0x71c0c6803d03d6 0xb200fc02d0032 0x7c0e38019088e 0xa5c077849e803f)))) (q (q (q (w 0x64286816d0006 0xf6000802d003e 0xf400c8311003d 0x37c20c401f805a) (w 0x1b1c14784d50202 0x111c103403d8732 0xe8a01ec4d5007a 0x191c15d825f03de)) (q (w 0x7c1cc803d038e 0x108a00cc019005a 0x24006800f0c4a 0xe642a0820f041a) (w 0x8342838059070e 0x60008019041e 0x661d683b10b11 0x7e0d686130cf9))) (q (q (w 0x612016c6a307f5 0x83c183403d83ce 0x2f617481da80b3 0x3460b186a102c9) (w 0x15aa00cc1830031 0x6429680df81ea 0x12b4077856a8033 0x199c00140198032)) (q (w 0x6cc150856b02da 0x14fc083801909fe 0x6cc2b5816d0006 0x14b41b4801909fe) (w 0xc240b9868681cb 0x39413d81130cf6 0x14b40b6800306d2 0x3962b5801909fe))))) (q (q (q (q (w 0xd940d880ef0959 0x160c0bd853f04f6 0x13fc0b6800301ca 0x3de296856b0032) (w 0x3dc07cc1b30401 0xc072858302f6 0x6427f852d02da 0x1e200cc0df0ad6)) (q (w 0x19da06fc0ad05be 0x17c36e40e58016 0x2060c5808081ef 0x1e2080c16d0a49) (w 0x10ca083c149029e 0x1bd2084c177095e 0xd8c33a410b8662 0x15941d7856a821f))) (q (q (w 0xd2412a8040822b 0x49e0bb85f28247 0x1da094c1e30d85 0x17c203bc061004a) (w 0x4ae09681e102e6 0x9c2093c63f024d 0x11220a7c151029a 0x4a400941578606)) (q (w 0x125425f84ab0a56 0x3cc07480ef01ea 0xebc00c41298ad2 0x5be01d84c482b3) (w 0x3ac132817f0401 0x2420b8c1a3013a 0x3c20bdc0db0026 0x17fc2cf418380de)))) (w 0x11c11f413f827e 0x4ec1a54047800a 0x8040bc80948277 0x2561b8815b0362))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1990877),(1,1425454),(9,1425561),(12,1982578),(15,7158160957199395111050),(22,102816082608267),(23,282281160255261593010564563010),(24,827016490425324027076103684110),(26,1094478076094898330),(28,96768768655499),(30,12886450363),(31,12953542801),(32,129758144512204),(35,792717107032866955),(42,10470162528),(43,111225787599529900205940815),(44,16376553667),(50,11678122127),(51,309520072839559989372977274906),(53,792719855811936392),(54,14026924169),(59,7674638264415126954119),(61,1597632),(62,990895282651816076),(64,842274297670353043),(66,116009685147786),(73,12214345782),(74,106115154436193),(75,1558304301049856011),(77,32342160285473544417697806),(79,136352328261806),(84,136351656935521),(88,12886179992),(89,12886147169),(92,11585393033590585540658),(93,114856808354456192248676430),(94,4612095886679368613917),(96,8965991418767879520390),(98,12886352047),(99,73449401725068867697614982),(101,12483526811),(102,16644489294),(104,1035927981665935530),(111,4482892896340643333590559902236808),(112,136355549462640),(114,873795096478441611),(115,1040428282691068039),(117,1245328),(118,12886147097),(120,1573008),(123,102816082436235),(124,136902151168176),(125,10201727041),(126,8966153550553824026798),(128,12885426223),(129,12953297048),(130,19949416053143155257720838),(131,114361894051976),(132,132506721837198),(133,136905372786883),(134,116010826014868),(135,139104395952285),(138,16242229344),(144,1058442681200550027),(145,129758144512209),(147,9187564043224166654127),(148,16107659376),(149,106665581437103),(153,12550643851),(157,1062978719843836079),(158,1581213),(159,129207784398987),(167,130307900006575),(171,1094503917570834570),(172,1982567),(173,10470228065),(174,12886179937),(180,127008761045127),(181,898782251622495135888577142845),(182,794671),(183,14027415695),(184,12282388631),(189,544757697290766380673826701452),(190,106115489980568),(192,8965959893569615552647),(193,864787895008985224),(194,1573020),(203,8929260061856649109678),(225,4685546137609459657245335354990652),(226,109412398870107956041179215),(236,1080992561818869856),(252,129758144512189),(254,58034896359533268515733601),(258,133606435250378),(259,15705358563),(264,139104530219221),(265,15436030048),(267,1094490720478617766),(275,127008761258150),(278,126457260597382),(280,16644571256),(281,136901480038553),(282,133605831155925),(283,134156727894233),(284,128108541304966),(285,12886147168),(288,1099011914909302966),(293,8117436688325892325524),(296,15705137290),(300,129207784546474),(306,1573016),(311,846779546028187787),(316,10470228064),(318,1085484072456175761),(319,1278104),(321,14295900304),(322,16107839632),(323,15906234534),(325,1139523416203935892),(328,9187582046078072463510),(339,1121528812595069073),(341,16644882528),(349,136903761952962),(350,12766200846878434131994),(351,136904701657289),(352,1425564),(359,138551351017569),(380,139103993299146),(381,1121523865061171353),(384,126457864577158),(386,136905506963669),(389,864771402066083937),(390,12953551019),(405,1089974476467519658),(407,7158160955549590634634),(409,9150666051479267631279),(423,15772434619),(438,1278096),(440,12953444509),(459,106115490054319),(462,139103993299101),(464,8486475166888049926291),(477,16912711804),(478,102816284008587),(483,106114617294987),(486,133605830877331),(495,9150666051479267909830),(497,130303940485286),(499,9150449852304847995030),(500,3481969),(501,1117024664487215299),(502,3547451),(504,9187523502581048852632),(505,133603750527158),(510,136355146809450),(514,15705047146),(518,1062978716488294539),(519,132506655146185),(524,124804368777350),(527,1080944184179867760),(528,1053922586415644778),(537,132502896590990),(539,11745411214),(541,9298276039463033012434),(548,129207784259722),(550,12953297041),(553,16980345009),(557,139103993348271),(560,12550815898),(562,37783212016548400826384464),(563,120956816408724),(564,13577312604388730871887),(567,873796744135131270),(568,16980541660),(571,8966135548799832473746),(579,133605830647955),(609,136351656935452),(611,8523413684433464967302),(625,15436529760),(627,936854287421636744),(629,1099011915513610422),(634,16644489306),(665,80273610948686),(666,80273610948698),(670,133605831123122),(673,1134987379708313724),(709,138555109589116),(711,12322934001327489499150),(713,119310703411353),(715,132506990543019),(716,119311240405195),(717,1139532215182966941),(718,584374197285134641396436189324),(721,16644882614),(723,8965991420966902775942),(724,132506923163787),(726,136904768422041),(731,3383643),(732,7158129430352400441490),(735,3121499),(737,80273610948704),(740,1581240),(741,16980345025),(743,12953551023),(745,1040432131183337622),(748,106115422945458),(751,136352328237120),(753,16644489312),(754,1139547611231699122),(756,3383631),(760,7158183480145401471146),(761,873801694353686703),(762,1117025214578606256),(763,16912711773),(765,3383659),(766,1135043461848514738),(767,129207784136843),(768,129207784038539),(769,3481963),(770,12685009038),(774,1116998273120755879),(777,100617260753031),(778,9187577558973267247304),(780,1116998823077920920),(782,1094477526070542490),(786,1094498968359362743),(789,13356005721448725102666),(793,8523269556600267137170),(794,132506923581615),(795,13691871370),(799,136905372786877),(800,139104395854013),(804,133605830836371),(805,116560246309013),(807,111612913737874),(810,9150666051479267770566),(811,134704335896755),(813,1139547611231781084),(816,12765709907790410670109),(817,9039854957905986379926),(818,9298276039462093471922),(828,34156139369251542462447686),(829,1117024664487215270),(831,12765628834200420999194),(832,1657421977235554384),(837,128103306305670),(840,139104395952315),(841,139104127246514),(842,12483518599),(843,1094478076094898346),(851,129207784317098),(853,103366643802259),(855,139104395731128),(856,7181434955),(864,102266796662923),(865,106115489980561),(866,138555110088899),(869,1630397080600928330),(870,1139547611231649980),(872,14020088509750865256508),(876,1094503917571121322),(878,102816082436238),(880,134702188167317),(881,8486475166888049688710),(890,15571148995),(892,10470252679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x84a07cc17301f1 0x5cc0a181630226 0x7fc04a80f90ada 0x91c05e409582e6) (w 0x2f61a58349024a 0x5b4009810304f1 0x6aa04ac0950006 0x6c0c040f982e2)) (q (w 0xd40a1861c824b 0x3e607c81a6806b 0x3b20b6c399070d 0x3407240a5814a) (w 0x3b60a7813a81cb 0xe82085c10b024d 0xb8c0e140898112 0x4ee15a81aa824f))) (q (q (w 0x53e0b9860503fd 0x128a0b8c05f078d 0x254080853901fe 0x3ea0bcc0130006) (w 0xc04a81010026 0xddc1cd817904fa 0x18fc0cb81510292 0xd34162859881f7)) (q (w 0x11a0bcc237040e 0x50c0bc4047806e 0x65c0a8814906ee 0x3ee07d83c90c7e) (w 0x4040ac80ff0951 0x4c0018115012a 0x3ee07d863f01fa 0x16641a68207046d)))) (q (q (q (w 0xdd41df81430c7e 0x3f60a8814906ee 0xa0c1c5805f0181 0xddc02c80fd0532) (w 0x5440a48375077e 0x50c21981630222 0x18a060c14901f6 0x3fe00780fd84fa)) (q (w 0x40615b81a50719 0x82c1a6820d040e 0xe6c18080ff0022 0x198a07fc1110792) (w 0x81c1e481010566 0x30418080ff0b52 0x10cc0b181110c7e 0x54407d83770286))) (q (q (w 0x21431240c18292 0x2040d483bd0832 0x58c08880c1031a 0x20607d81490286) (w 0x1b32042c0950309 0x17f2060c65b02a2 0x3b422d81570d82 0xc0c31a83330262)) (q (w 0x3a41b884bc81f7 0x1a9c0b240ff880a 0x48c2cb41018c02 0x10208ac25906b2) (w 0x36c160415986b6 0x18dc0a885ff01f6 0xc14000820502a6 0x1041468387054a))))) (q (q (q (q (w 0xac27340fb843e 0x5940c98013012a 0x11240028601027e 0xa040a9814d028e) (w 0x3ec044821f0082 0xd6c11a821d0a7a 0x2c2044c21f0082 0xc142d140b181ae)) (q (w 0x74010843681af 0x4c04e82b7045a 0x35c04a82ab0166 0xa341828235043a) (w 0xe40bb867a803b 0x8641e681130022 0x740098169060a 0x20c0dd80ae81af))) (q (q (w 0x14f411a80d708ee 0xa341c382a5060a 0xcc06e40fb8166 0x9fa09fc0cf0196) (w 0xc1400081bd0496 0x11dc2438387054a 0x5de14680fb012a 0x17a405c803109e9)) (q (w 0xf4423f847507da 0x1b402983770776 0x2b40a781d502a2 0x88c1b680950d86) (w 0xdc42fb801302e6 0x20c15b81770026 0x8d407d809508ee 0x14f40c383050422)))) (q (q (q (w 0xa341c382a5071e 0x2542f140318112 0x178c06b823a80db 0xc6182803100da) (w 0xc40c683050bc5 0x4cc261406d8a7a 0x1b4423a85b70cc2 0x177a05cc3fd019a)) (q (w 0x31c0b984c303be 0x162c05c81d50be2 0x13d42d38139031a 0xe3c182821902d2) (w 0x74044828d070e 0x84429e8031031a 0x78c30c401d80da 0x2260c680b302b6))) (q (q (w 0xc4036801d0026 0xada00ec53d060a 0x8841c1822907be 0xada018c00108e2) (w 0x1bd402c806d877e 0xe1a05cc20d0412 0x4cc0ad406d80da 0x28c04480b90b4e)) (q (w 0x2b2044c191031a 0x1b8407b80a38052 0xc842d382b50266 0xb3415f80130dea) (w 0x1b8401480b4815b 0xa6009813301ee 0xd4c13a82e308c9 0x14d42998543083e)))))) (q (q (q (q (q (w 0xca41e080290842 0xe1c0b6838f015a 0x3b416682bf0322 0xa604480130216) (w 0x4cc07b864b0145 0xa410682b30b4e 0x4c00e82bf059a 0x5342f940298112)) (q (w 0x43421d81e907ba 0xb4095864b0c1a 0x74000800d0266 0x1a4432a402d8026) (w 0x169c10a82090d8a 0xa40448001005a 0x4cc07b80548053 0x64401485c30026))) (q (q (w 0x170c099827e805b 0xa6014802d0322 0x12ec075844d0149 0x3aa016c4a701c6) (w 0x56c0f380dd009a 0x64400e80910002 0xa40b48013005a 0xb3c02b81288053)) (q (w 0x2ea02ac4050652 0x154c17182d70b7e 0x3d415e40578a8a 0x15c02a84630b6e) (w 0x179419883c10bb2 0x118405b8389071e 0xe3414482b10642 0x7a434983dc80ab)))) (q (q (q (w 0x17fc09a815680af 0x180c36581cc8113 0xb6c2fb843d03ce 0x7642b3824900ce) (w 0x15542a3856f0ad2 0xe9c198808900aa 0xc8423080b700ae 0xe2414482b1071e)) (q (w 0x740008029071a 0x53414282628053 0x4bc01985b902ea 0x1a5432780cf098e) (w 0x15606281648067 0x3c201dc03b078e 0xa14131815103f6 0xec021815f00be))) (q (q (w 0xc9c002804b098e 0x10e06a815a8077 0x42025c0eb009e 0xcc0b486330076) (w 0xacc1c483c10352 0xcc400e82bf0442 0xa3c15883270642 0x4014838d041a)) (q (w 0x4c048804a8077 0xf040d480330076 0xafc11082b30712 0xac41908331003a) (w 0xa41c6820d051e 0x5ec25d403b8002 0x2f412d81310286 0x12e10286d906be))))) (q (q (q (q (w 0xdac0e28273005d 0xb9c21e83e90c06 0x159c358806705b6 0x15a4061804b03b2) (w 0x15542a3850d0ade 0xcc01d85630a6e 0xf0411081a904a6 0xdf415f85e50662)) (q (w 0xa4189801d0002 0xa3c1598289041a 0xc841948389071e 0x6a2017c38d0562) (w 0xce04a85d3013e 0x2a201dc0c30cfd 0x1a040b2404b821e 0x10f400183e90c66))) (q (q (w 0x26c16a805300ba 0x2fc08240038492 0xb6c1a2805b00ba 0x17ec2c780970076) (w 0x118c10185e90b6e 0xf741a884690cf2 0xc17284c303e6 0x92402580e104ea)) (q (w 0x178c27a83fd019a 0xcc1948289041a 0xacc1588321064e 0xd740fc83dc8007) (w 0xa3c01785fd0006 0x2c2001c001071a 0x406e402f82a2 0x119a019c0850092)))) (q (q (q (w 0x52401dc0eb008e 0x7404880850066 0x4c10681170022 0xa3c0c983270226) (w 0x401480030562 0x6941f580308067 0x11e1b183670cf6 0xf74025c1f30109)) (q (w 0x11e0008399008e 0xc8c19383c10275 0xab418e83ca809f 0x16e036832080a7) (w 0x13c0d281a100a6 0x11c1d3404f870e 0xe1c001801d009e 0x1abc0c240478066))) (q (q (w 0x8841cc828b0cf6 0xf72027c3f3044e 0x13c0dd836703de 0x7400082270442) (w 0x11dc03f848707e6 0xe640018029008e 0x1812027c033070e 0xf7408c864101fa)) (q (w 0x176207822106c2 0xd9c1ee81ef0309 0x13c02e80310516 0xe1c00e80010732) (w 0x121c005800707e6 0x11c23b808300fe 0xc600180290066 0x6e40be81ed04fd))))))) (q (q (q (q (q (q (w 0x119c0c2404f8232 0x14c000804f05f6 0x2c2027c2ad063a 0x2bc0b18143061a) (w 0x421b806302ea 0x9fc02880d480a7 0xf0400080530026 0x16c156804f0646)) (q (w 0xc421d82bf0442 0x2c243807f0106 0x11c1f98477000e 0xa40018033070e) (w 0x18040c14003803a 0x51c0a981fb0892 0x90c0208151029a 0xf04001833b0436))) (q (q (w 0x4c4068402989d6 0xc40a086a68063 0x24402140338006 0x7400080070d2a) (w 0x1cc07540438026 0x86c02180690056 0x51c27181230082 0x4d40a08137028a)) (q (w 0xfc2015c0130006 0x3415d815103fe 0x112412c834b0d4e 0xa401980130056) (w 0x2c2014c0030b46 0x40a18137019e 0xd3c0098091012a 0xae00e8029079a)))) (q (q (q (w 0x11241a585ff005d 0x400980910056 0xa404a83cd003a 0x4c408084488053) (w 0x6342d140298052 0xa408a81588057 0xbe09f80b08053 0x42019c2170c49)) (q (w 0x119a020c2090076 0x402080438d2a 0xadc1e6801d0122 0x10ec1e181b5030a) (w 0xcc04a801d070e 0x119c04240418356 0x11e0008039019e 0x194042804d00f1))) (q (q (w 0xec04240238046 0x24402380230022 0x18540da8243047a 0xc00e8001078a) (w 0xaa410681ab079a 0xcc02086570562 0x9142ce4023835a 0x54027c285008f)) (q (w 0x9440088061028a 0xe40b3816307c6 0x8c0df83390026 0x10410682a90562) (w 0xa4001801d0002 0x560d583cd012a 0x6fc2fa83e30025 0x82414880588047))))) (q (q (q (q (w 0xa9c0784039841a 0x7400a80230072 0x560d580950006 0x2540008091005d) (w 0xdc06740238292 0x8c0628012806f 0xf3404a801d002a 0x25401740158066)) (q (w 0x12406784668047 0x85401d846e8073 0x8c04081490676 0x24401980030002) (w 0xe340d183cb079a 0x74159843b055e 0x61400a80a1013a 0xacc1c64015812a))) (q (q (w 0x17c0784023834a 0x164008812f00aa 0x4c0888095079a 0x8e415b4033802a) (w 0x8cc16685ad0706 0x44401983a7036a 0x8c001801d0026 0xdc3024023802a)) (q (w 0x170a019c0dd08ce 0xca01dc05f0616 0x10c08e40338072 0x5400180010066) (w 0x740118091010a 0x5140c14023879a 0x49400b81410067 0x4cc0f380110d2e)))) (q (q (q (w 0xef408e4039812a 0x83401c80c90df2 0x8c0c68625006a 0x5600183cd002a) (w 0x8e09586dd01e1 0x52c0a68175009d 0x11c0378284806b 0xd40688147028a)) (q (w 0x34201ac0010212 0x18141e083970066 0x1c23b82a9006a 0x9440118241074e) (w 0x5c00d8021000a 0x5408d811f0012 0x31400e80030052 0xaa401a83c1072e))) (q (q (w 0x9041d3800708ee 0x8400282510046 0x740148009002e 0x46c08f801b0c0a) (w 0xda002c003002a 0x50c0fd4007890e 0x4c0db817302c6 0x140c2827f0013)) (q (w 0x7400a8241074e 0xe9c0048103002f 0x1400e80150482 0x36c03f838c8013) (w 0x58c01d8143051e 0x40ba804d00c2 0x1421b80f1000e 0x1922002c009002e)))))) (q (q (q (q (q (w 0x3c200dc09100fe 0x8f403840218012 0xaa41f8868b0676 0x1a54243800708ee) (w 0x1400980090006 0x7412083a7054e 0x84026801507e6 0x4c00d8467002e)) (q (w 0x740008017000a 0x2cc01f80ea800b 0x5400184e30013 0x5cc0624017800a) (w 0x5c009812d01a2 0x1600a8003000a 0x5612083990b45 0x61200bc1f30309))) (q (q (w 0x254003802181b2 0x1a5406d8084800f 0x594009811d0036 0x54c0a38003003a) (w 0x402583dd029a 0x54c0034023800a 0x4002804b07ba 0x8c00983e6800f)) (q (w 0x51c04a800702ca 0x30402583dd029a 0xba003c0050002 0x12c003809d0036) (w 0x740008095079a 0x140018015000a 0x1400080c0800f 0x540158056802b)))) (q (q (q (w 0x40018005000e 0x49c0b5862a8007 0x162c06683fd0492 0x162ef80e109ea) (w 0x83c2f9812b0189 0x2401640078006 0xf2003c0070026 0x1992003c00703c2)) (q (w 0xc2004c2a9058e 0x113425b40158606 0x151c07980e9091e 0x12e409384be8037) (w 0x6c2f180e901fe 0x3440b1831b06ea 0x9fc00981b7002a 0x7fc0ea814302a2))) (q (q (w 0xdb41dd85c902fe 0x172c04a8003027a 0x16e4010401b8002 0x164c18f82b70132) (w 0x51c0a9828706fe 0x5c1ee83db06ce 0x81c009801b041e 0x422980010006)) (q (w 0x3640728418802f 0x614073804d00fa 0x314103800101e2 0x76001801b0026) (w 0x119a002c0050bc5 0xadc04c80a70b72 0xb342d683c506fe 0x4c001820f0002))))) (q (q (q (q (w 0xc6c18f8375000a 0x50c0a881f502c6 0x81c00b80c5003a 0x6c003800305fe) (w 0x31400a40058026 0x6c0018013000a 0x82002c01b04ca 0x3140b181450286)) (q (w 0x174c21b818f006e 0x27400980010226 0x2410e86e2802b 0x63c1c58233074e) (w 0x99400a809d051e 0x26003801b000a 0x3c200bc1750241 0xcbc0b1401d8036))) (q (q (w 0x63c00e8175002e 0x541038131041e 0x1400d82650026 0x72011c0070006) (w 0x184c0048419002e 0x5410380130046 0x1c00d800504ca 0x2ac08340098006)) (q (w 0x5bc00880630116 0x184c0a48605081a 0xdfc06583dd0352 0xbe41ce835d0702) (w 0x54103800908e2 0x141328013013a 0x83c00080070036 0x9403540018006)))) (q (q (q (w 0x400c400380c2 0x1609e815a8003 0x362003c37d0655 0x13da004c07d019e) (w 0x13da008c49d01de 0x561b884b101d2 0x4c00a809309dd 0x5e1d880118022)) (q (w 0x7f200cc3a90001 0x6d4057401b80c2 0x8c400882cd013a 0x23c00083a90762) (w 0xc2a00ec15d0166 0x2cc03a8077008a 0x6e078801b02ba 0x4404a807b003d))) (q (q (w 0x6d408980f88023 0x25400b401f8026 0x7c2b6402384ca 0xec41d4856509ee) (w 0x7e0008023075e 0xa011c6ab0025 0x614078830b02ea 0xc3400340038026)) (q (w 0x7c0008003012a 0xfc1b640078046 0x4c003826f030a 0x4c2e780c4800f) (w 0x961d482308047 0x173c078804d0309 0x7417840298026 0x26406f80270b36)))))))) (q (q (q (w 0x24078808d0046 0xc00780070052 0x7c00985cf030a 0x5841d88010801f) (w 0x97c12e815500ea 0x34c0048087001e 0x4001808d0052 0x4c2e780f1030a)) (q (w 0x1e0118007003e 0x974013808f0441 0x6c0c180d30042 0x2c022805f01ca) (w 0x3c40118007001a 0x4c00f85cf030a 0x1c0a18164800f 0x5d400980f100be))) (q (q (w 0x92004c01301e2 0x5c41b6400b859a 0x1c009800903da 0x2541d88014800f) (w 0x2c05740098026 0x1c0018099011a 0x400f8009030a 0x8c40da80168007)) (w 0x400480030032 0x7c00282648003 0x2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h55 h59 h61 h84 h86 h95 h107 h111 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3525,(R u1 Z9 1)⟩,⟨(R u65 Z443 65),(R (R Z2058 u103 103) u112 112),Z3881,(R u65 Z443 65)⟩,⟨(R u16 Z797 16),Z2512,Z4048,(R u16 Z797 16)⟩,⟨(R u86 Z1223 86),Z2947,Z4161,(R u86 Z1223 86)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3637,(R u65 Z130 65)⟩,⟨(R u107 Z558 107),(R u98 Z2157 98),Z3925,(R u107 Z558 107)⟩,⟨(R u18 Z971 18),(R (R Z2641 u119 119) u123 123),(R Z4067 u103 103),(R u18 Z971 18)⟩,⟨Z1369,(R (R Z3013 u90 90) u114 114),Z1369,Z1369⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),Z3741,(R u65 Z239 65)⟩,⟨(R u15 Z633 15),Z2241,Z3958,(R u15 Z633 15)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2721 u55 55) u61 61),Z4100,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1447,Z3112,Z1447,Z1447⟩⟩,⟨⟨Z332,(R u98 Z1949 98),Z3823,Z332⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2331,Z4028,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1167,Z2793,(R Z4132 u109 109),Z1167⟩,⟨(R u86 Z1528 86),Z3323,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1689 65) 98),Z3542,(R u65 Z27 65)⟩,⟨(R u65 Z452 65),Z2064,Z3901,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2539 u81 81) u114 114),(R Z4053 u103 103),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1259,(R (R Z2960 u123 123) u125 125),Z4165,Z1259⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u107 Z1780 107),Z3680,(R (R Z190 u66 66) u84 84)⟩,⟨Z599,(R u111 (R u107 Z2197 107) 111),Z3934,Z599⟩,⟨Z1043,Z2647,Z4074,Z1043⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u59 Z3019 59) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u86 Z281 86),Z1866,Z3761,(R u86 Z281 86)⟩,⟨(R (R Z666 u79 79) u109 109),(R u107 Z2257 107),Z3985,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2747 u119 119) u125 125),(R Z4108 u103 103),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1983 u47 47) u55 55),Z3830,(R (R Z352 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2339,Z4032,(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2859,(R Z4137 u112 112),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u86 Z1535 86),Z3335,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u34 Z1720 34),Z3591,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z509 u66 66) u90 90),Z2117,(R Z3909 u112 112),(R (R Z509 u66 66) u90 90)⟩,⟨Z960,(R u34 (R u18 Z2561 18) 34),Z4059,Z960⟩,⟨Z1280,Z2966,Z1280,Z1280⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1802 34),Z3697,(R u1 Z211 1)⟩,⟨Z615,(R u111 (R u107 Z2207 107) 111),Z3944,Z615⟩,⟨(R u86 Z1053 86),Z2678,Z4078,(R u86 Z1053 86)⟩,⟨Z1426,(R u63 (R u59 Z3031 59) 63),Z1426,Z1426⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1904 u103 103) u109 109),Z3765,(R u86 Z293 86)⟩,⟨Z707,Z2269,Z4018,Z707⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2753,(R Z4112 u103 103),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z401 u80 80),Z2016,Z3866,(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R Z2376 u109 109) u112 112),Z4037,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1200,(R (R Z2884 u55 55) u64 64),Z4153,Z1200⟩,⟨Z1542,Z3462,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1732 98),Z3613,(R u65 Z125 65)⟩,⟨(R u107 Z542 107),(R u98 Z2145 98),Z3918,(R u107 Z542 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2623,Z4063,(R (R Z964 u81 81) u84 84)⟩,⟨(R u18 Z1293 18),Z2992,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1828 98),Z3733,(R u65 Z232 65)⟩,⟨(R u15 Z621 15),Z2223,(R Z3951 u109 109),(R u15 Z621 15)⟩,⟨Z1063,(R (R Z2695 u84 84) u114 114),(R Z4086 u112 112),Z1063⟩,⟨(R (R Z1441 u84 84) u90 90),(R u59 Z3074 59),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨Z310,(R u98 Z1937 98),Z3801,Z310⟩,⟨(R Z721 u80 80),(R (R Z2300 u47 47) u61 61),(R Z4022 u103 103),(R Z721 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2782,(R Z4128 u109 109),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1507,(R (R Z3225 u125 125) u128 128),Z1507,Z1507⟩⟩,⟨⟨(R Z405 u80 80),Z2021,Z3875,(R Z405 u80 80)⟩,⟨(R u16 Z793 16),Z2446,Z4044,(R u16 Z793 16)⟩,⟨Z1216,(R (R Z2910 u119 119) u128 128),Z4157,Z1216⟩,⟨(R (R Z1628 u31 31) u64 64),Z3489,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),Z3536,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z446 65),(R (R Z2059 u103 103) u112 112),Z3895,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2525,Z4049,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1224 86),Z2948,Z4162,(R u86 Z1224 86)⟩⟩,⟨⟨Z139,Z1746,Z3639,Z139⟩,⟨(R Z559 u79 79),(R u98 Z2160 98),Z3927,(R Z559 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z2642 u119 119) u123 123),(R Z4069 u109 109),(R u18 Z983 18)⟩,⟨Z1370,(R (R Z3015 u90 90) u114 114),Z1370,Z1370⟩⟩,⟨⟨Z244,(R u98 Z1841 98),Z3756,Z244⟩,⟨(R u15 Z634 15),Z2242,Z3959,(R u15 Z634 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2722 u55 55) u61 61),Z4102,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1455,Z3113,Z1455,Z1455⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1955,Z3826,(R (R Z348 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2332,Z4029,(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u86 Z2794 86),(R Z4133 u112 112),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1529,Z3325,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1692 65) 98),Z3543,(R u65 Z28 65)⟩,⟨Z455,(R Z2088 u43 43),Z3902,Z455⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 (R u18 Z2551 18) 34),(R Z4055 u109 109),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1273,(R (R Z2961 u123 123) u125 125),Z4167,Z1273⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u107 Z1792 107),Z3682,(R (R Z191 u66 66) u84 84)⟩,⟨Z605,(R u107 Z2198 107),Z3936,Z605⟩,⟨(R Z1044 u22 22),Z2664,Z4075,(R Z1044 u22 22)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u59 Z3023 59) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u86 Z283 86),Z1872,Z3762,(R u86 Z283 86)⟩,⟨(R (R Z667 u79 79) u109 109),(R u107 Z2258 107),Z3987,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2748 u119 119) u125 125),(R Z4109 u103 103),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z1984 u47 47) u55 55),Z3831,(R u16 Z361 16)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2345,Z4033,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1182,(R (R Z2880 u55 55) u64 64),(R Z4138 u112 112),Z1182⟩,⟨Z1536,Z3337,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R Z1729 u2 2) 34),Z3594,(R u1 Z101 1)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z2119 34),Z3913,(R (R Z510 u66 66) u90 90)⟩,⟨Z961,Z2594,Z4060,Z961⟩,⟨(R (R Z1282 u81 81) u90 90),Z2977,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1813 34),Z3703,(R u65 Z225 65)⟩,⟨(R Z616 u80 80),(R u111 (R u107 Z2209 107) 111),Z3945,(R Z616 u80 80)⟩,⟨(R u86 Z1057 86),Z2679,(R Z4080 u103 103),(R u86 Z1057 86)⟩,⟨Z1427,(R u63 (R u59 Z3036 59) 63),Z1427,Z1427⟩⟩,⟨⟨Z300,Z1905,Z3773,Z300⟩,⟨(R Z718 u80 80),(R Z2275 u112 112),Z4019,(R Z718 u80 80)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2755,(R Z4113 u103 103),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z402,Z2017,Z3868,Z402⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R Z2377 u109 109) u112 112),(R Z4038 u103 103),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u86 Z1210 86),(R (R Z2906 u119 119) u128 128),Z4154,(R u86 Z1210 86)⟩,⟨(R u86 Z1546 86),Z3464,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1735 98),Z3614,(R u65 Z126 65)⟩,⟨(R u107 Z547 107),(R u98 Z2148 98),Z3922,(R u107 Z547 107)⟩,⟨(R (R Z965 u81 81) u84 84),Z2624,Z4064,(R (R Z965 u81 81) u84 84)⟩,⟨Z1341,Z2994,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),Z3735,(R u65 Z233 65)⟩,⟨(R u15 Z622 15),Z2235,(R Z3952 u112 112),(R u15 Z622 15)⟩,⟨Z1064,(R (R Z2696 u84 84) u114 114),Z4094,Z1064⟩,⟨(R (R Z1442 u84 84) u90 90),(R u59 Z3079 59),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1938 98),Z3803,(R u15 Z318 15)⟩,⟨Z722,(R (R Z2302 u47 47) u61 61),(R Z4024 u109 109),Z722⟩,⟨(R (R Z1154 u31 31) u55 55),(R u86 Z2783 86),(R Z4129 u109 109),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1510,(R (R Z3226 u125 125) u128 128),Z1510,Z1510⟩⟩,⟨⟨(R u1 Z424 1),Z2031,Z3877,(R u1 Z424 1)⟩,⟨(R u16 Z794 16),(R u16 Z2453 16),Z4045,(R u16 Z794 16)⟩,⟨Z1217,(R Z2911 u128 128),Z4158,Z1217⟩,⟨(R (R Z1654 u95 95) u128 128),Z3496,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1668 1) 34),Z3538,(R u65 Z24 65)⟩,⟨(R u65 Z447 65),(R (R Z2061 u103 103) u112 112),Z3896,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2537 u81 81) u114 114),Z4050,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1228,Z2958,Z4163,Z1228⟩⟩,⟨⟨Z172,Z1752,Z3644,Z172⟩,⟨Z565,(R u98 Z2163 98),(R Z3930 u109 109),Z565⟩,⟨Z1023,(R (R Z2645 u119 119) u123 123),(R Z4070 u112 112),Z1023⟩,⟨Z1381,(R (R Z3016 u90 90) u114 114),Z1381,Z1381⟩⟩,⟨⟨Z275,Z1850,Z3758,Z275⟩,⟨Z650,(R u107 Z2252 107),Z3960,Z650⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2724 u55 55) u61 61),(R (R Z4104 u103 103) u109 109),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3118 u123 123) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1979 u47 47) u55 55),Z3827,(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2333,Z4030,(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u86 Z2795 86),(R Z4135 u112 112),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1530,Z3327,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1694 65) 98),Z3553,(R u65 Z30 65)⟩,⟨Z486,(R u107 Z2093 107),Z3903,Z486⟩,⟨Z917,(R u34 (R u18 Z2557 18) 34),(R Z4056 u112 112),Z917⟩,⟨Z1274,(R (R Z2964 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨Z194,(R Z1795 u103 103),Z3684,Z194⟩,⟨(R Z613 u80 80),(R u111 (R u107 Z2201 107) 111),Z3937,(R Z613 u80 80)⟩,⟨(R u86 Z1051 86),Z2665,Z4076,(R u86 Z1051 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3025 59) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u86 Z287 86),Z1888,Z3763,(R u86 Z287 86)⟩,⟨(R (R Z668 u79 79) u109 109),(R u107 Z2259 107),Z4013,(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2750 u119 119) u125 125),(R Z4110 u103 103),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3177,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z386,Z2011,Z3832,Z386⟩,⟨(R u16 (R u15 Z783 15) 16),Z2374,Z4034,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1190,(R (R Z2881 u55 55) u64 64),(R Z4139 u112 112),Z1190⟩,⟨(R u86 Z1540 86),Z3339,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1730 98),Z3595,(R u65 Z115 65)⟩,⟨Z512,(R u34 Z2125 34),Z3914,Z512⟩,⟨Z962,(R u59 Z2596 59),Z4061,Z962⟩,⟨(R (R Z1285 u81 81) u90 90),Z2978,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1826 98),Z3704,(R u65 Z227 65)⟩,⟨(R Z617 u80 80),(R u111 (R u107 Z2214 107) 111),Z3946,(R Z617 u80 80)⟩,⟨(R u86 Z1058 86),Z2681,(R Z4084 u109 109),(R u86 Z1058 86)⟩,⟨Z1430,Z3071,Z1430,Z1430⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1932 98),Z3774,(R u15 Z308 15)⟩,⟨(R Z719 u80 80),(R (R Z2297 u47 47) u61 61),Z4020,(R Z719 u80 80)⟩,⟨(R u86 Z1126 86),Z2761,(R (R Z4124 u109 109) u112 112),(R u86 Z1126 86)⟩,⟨Z1500,Z3222,Z1500,Z1500⟩⟩,⟨⟨(R Z403 u80 80),Z2019,Z3873,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R Z2378 u109 109) u112 112),(R Z4040 u109 109),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u86 Z1211 86),(R (R Z2907 u119 119) u128 128),Z4155,(R u86 Z1211 86)⟩,⟨(R Z1549 u90 90),Z3467,(R Z1549 u90 90),(R Z1549 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1736 98),Z3632,(R u65 Z127 65)⟩,⟨(R u107 Z548 107),(R u98 Z2151 98),Z3923,(R u107 Z548 107)⟩,⟨(R (R Z966 u81 81) u84 84),Z2630,Z4065,(R (R Z966 u81 81) u84 84)⟩,⟨(R u59 Z1357 59),Z2997,(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),Z3738,(R u65 Z237 65)⟩,⟨Z628,Z2236,Z3956,Z628⟩,⟨Z1065,(R (R Z2697 u84 84) u114 114),Z4096,Z1065⟩,⟨(R (R Z1444 u84 84) u90 90),Z3085,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R u98 Z1942 98),Z3806,(R u15 Z320 15)⟩,⟨(R Z723 u80 80),Z2329,(R Z4025 u112 112),(R Z723 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u86 Z2788 86),(R Z4130 u109 109),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1513,(R (R Z3227 u125 125) u128 128),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z437 65),Z2053,Z3878,(R u65 Z437 65)⟩,⟨(R u16 Z795 16),(R (R Z2456 u47 47) u64 64),Z4046,(R u16 Z795 16)⟩,⟨Z1218,Z2912,Z4159,Z1218⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3500,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1669 1) 34),Z3540,(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R Z2062 u103 103) u112 112),Z3900,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2538 u81 81) u114 114),Z4052,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,(R (R Z2959 u123 123) u125 125),Z4164,Z1235⟩⟩,⟨⟨Z185,(R Z1770 u43 43),Z3651,Z185⟩,⟨Z594,Z2166,(R Z3931 u112 112),Z594⟩,⟨Z1038,(R (R Z2646 u119 119) u123 123),Z4073,Z1038⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3017 u90 90) u114 114),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u86 Z276 86),Z1852,Z3759,(R u86 Z276 86)⟩,⟨Z652,(R u107 Z2253 107),Z3981,Z652⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2726 u55 55) u61 61),(R (R Z4105 u103 103) u112 112),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1982 u47 47) u55 55),Z3829,(R (R Z351 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2335,Z4031,(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u86 Z2799 86),(R Z4136 u112 112),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u86 Z1534 86),Z3328,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1695 65) 98),Z3589,(R u65 Z32 65)⟩,⟨Z498,(R u107 Z2106 107),(R Z3906 u103 103),Z498⟩,⟨Z941,(R u34 (R u18 Z2560 18) 34),Z4057,Z941⟩,⟨Z1277,Z2965,Z1277,Z1277⟩⟩,⟨⟨(R u1 Z205 1),Z1799,Z3686,(R u1 Z205 1)⟩,⟨(R Z614 u80 80),(R u111 (R u107 Z2203 107) 111),Z3943,(R Z614 u80 80)⟩,⟨(R u86 Z1052 86),Z2671,Z4077,(R u86 Z1052 86)⟩,⟨Z1394,(R u63 (R u59 Z3029 59) 63),Z1394,Z1394⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1900 u103 103) u109 109),Z3764,(R u86 Z289 86)⟩,⟨(R (R Z670 u79 79) u109 109),Z2265,Z4017,(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2752 u119 119) u125 125),(R Z4111 u103 103),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3198 u61 61) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z400 u80 80),Z2013,Z3848,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2375,Z4035,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1191,(R (R Z2883 u55 55) u64 64),(R Z4140 u112 112),Z1191⟩,⟨(R u86 Z1541 86),Z3341,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1731 98),Z3596,(R u65 Z117 65)⟩,⟨Z541,(R u34 Z2131 34),Z3917,Z541⟩,⟨Z963,(R u59 Z2602 59),Z4062,Z963⟩,⟨(R (R Z1286 u81 81) u90 90),Z2989,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1827 98),Z3706,(R u65 Z231 65)⟩,⟨Z618,(R (R u107 Z2220 107) u123 123),(R Z3949 u103 103),Z618⟩,⟨(R u86 Z1059 86),Z2690,(R Z4085 u112 112),(R u86 Z1059 86)⟩,⟨Z1439,(R u59 Z3073 59),Z1439,Z1439⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1936 98),Z3800,(R u15 Z309 15)⟩,⟨(R Z720 u80 80),(R (R Z2299 u47 47) u61 61),Z4021,(R Z720 u80 80)⟩,⟨Z1129,Z2781,(R Z4127 u109 109),Z1129⟩,⟨Z1504,(R (R Z3224 u125 125) u128 128),Z1504,Z1504⟩⟩,⟨⟨(R Z404 u80 80),Z2020,Z3874,(R Z404 u80 80)⟩,⟨(R u16 Z790 16),(R (R Z2379 u109 109) u112 112),(R Z4041 u112 112),(R u16 Z790 16)⟩,⟨(R u86 Z1212 86),(R (R Z2909 u119 119) u128 128),Z4156,(R u86 Z1212 86)⟩,⟨(R u16 Z1620 16),Z3488,(R u16 Z1620 16),(R u16 Z1620 16)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1739 98),Z3633,(R u65 Z128 65)⟩,⟨(R u107 Z554 107),(R u98 Z2154 98),Z3924,(R u107 Z554 107)⟩,⟨(R (R Z967 u81 81) u84 84),Z2636,Z4066,(R (R Z967 u81 81) u84 84)⟩,⟨(R u59 Z1361 59),Z3003,(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1838 98),Z3739,(R u65 Z238 65)⟩,⟨(R u15 Z631 15),Z2240,Z3957,(R u15 Z631 15)⟩,⟨Z1069,(R (R Z2699 u84 84) u114 114),Z4098,Z1069⟩,⟨(R (R Z1446 u84 84) u90 90),Z3111,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨Z329,(R u98 Z1948 98),Z3808,Z329⟩,⟨(R u16 (R u15 Z726 15) 16),Z2330,Z4026,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1161,(R u86 Z2789 86),(R Z4131 u109 109),Z1161⟩,⟨Z1516,Z3319,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z440 65),Z2056,Z3879,(R u65 Z440 65)⟩,⟨(R u16 Z796 16),Z2488,Z4047,(R u16 Z796 16)⟩,⟨(R u86 Z1222 86),Z2946,Z4160,(R u86 Z1222 86)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3524,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
