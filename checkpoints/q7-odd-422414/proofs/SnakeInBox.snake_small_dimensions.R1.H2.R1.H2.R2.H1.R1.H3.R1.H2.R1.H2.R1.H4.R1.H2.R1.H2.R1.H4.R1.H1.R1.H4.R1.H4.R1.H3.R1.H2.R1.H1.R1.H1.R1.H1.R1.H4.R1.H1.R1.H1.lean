import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2400950 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 14564270233) (lf 113259361976336)) (node (lf 1187857) (lf 9150449853405433495704) (lf 66528037642313) (lf 16643981347)) (node (lf 1286173) (lf 118211393167559) (lf 1990771) (lf 15704342595)) (node (lf 12416524425) (lf 62127843434513) (lf 8255332443) (lf 12416524425))) (node (node (lf 10134610055) (lf 12685090997) (lf 16980353229) (lf 10201096216)) (node (lf 14161191059) (lf 106115557138589) (lf 549498535348355114) (lf 133052584837166)) (node (lf 18143888220177) (lf 14564335817) (lf 66528306159701) (lf 136353267253326)) (node (lf 11879686315) (lf 63228026216531) (lf 139104597410012) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 101167352135846) (lf 106994141352965631956762658) (lf 105563585773596)) (node (lf 10268893331) (lf 2398355985748246003744) (lf 139104396091565) (lf 138550679928886)) (node (lf 1482915) (lf 1053954476615417994) (lf 1135043461982617780) (lf 16912449626)) (node (lf 97318524477583) (lf 1761367) (lf 8658067569) (lf 97318524477583))) (node (node (lf 918828891648401546) (lf 106115288719529) (lf 15638257891) (lf 1335354)) (node (lf 101715094462613) (lf 1663171) (lf 1080992568866095278) (lf 117660629778496)) (node (lf 127005875298439) (lf 423382350740144198) (lf 4722911483303528431672) (lf 138554572243056)) (node (lf 97318524526737) (lf 66526426882121) (lf 3342661) (lf 97318524526737)))) (node (node (node (lf 1597575) (lf 63225610002451) (lf 4501428942933745877066) (lf 128652524994576)) (node (lf 114908697059465) (lf 4501284810151336230938) (lf 136904835915945) (lf 100067235512366)) (node (lf 121508719730837) (lf 127008023109831) (lf 4501537042520552914994) (lf 16241279043)) (node (lf 1400875) (lf 14027448521) (lf 8255135803) (lf 1400875))) (node (node (lf 13355901063) (lf 16443220149) (lf 1135028616360984732) (lf 10201284632)) (node (lf 12013756563) (lf 139101174472861) (lf 1941613) (lf 105565330604086)) (node (lf 1297071879269580816) (lf 14564270217) (lf 68727597867061) (lf 126458199326806)) (node (lf 12685025453) (lf 133605092909203) (lf 1139544861982818492) (lf 12685025453))) (node (node (lf 9597722763) (lf 1515577) (lf 1089999767919411362) (lf 10469720092)) (node (lf 100615582834823) (lf 4722659250934043246624) (lf 1135037413930401964) (lf 13825065018)) (node (lf 98967590600866) (lf 7315628109) (lf 8121147447) (lf 16912449637)) (node (lf 792729753094504590) (lf 4353854987594686316566) (lf 8657969217) (lf 792729753094504590))) (node (node (lf 43433863553039) (lf 136901614297257) (lf 128108608413863) (lf 13825761358)) (node (lf 119309428007061) (lf 1646787) (lf 576522881959002160) (lf 131954281152576)) (node (lf 8486322024707295297670) (lf 114912858300615) (lf 136905641107641) (lf 8486322024707295297670)) (node (lf 132504104607919) (lf 136903762043093) (lf 3342691) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 819754100241744018) (lf 1810525) (lf 138548129792016)) (node (lf 792713258540826760) (lf 35738222026805) (lf 136904835670185) (lf 13087653934)) (node (lf 990895282651873420) (lf 8486466154191170060422) (lf 133605898215603) (lf 16913031292)) (node (lf 32438747488267) (lf 14027432081) (lf 4722929499901061333052) (lf 32438747488267))) (node (node (lf 22541666230281) (lf 4353710855362368127014) (lf 14832836817) (lf 131951596797976)) (node (lf 29139004497941) (lf 1135011022027194524) (lf 68727060930637) (lf 117659958689846)) (node (lf 811043) (lf 50033081294923) (lf 139104664576213) (lf 136353804124246)) (node (lf 15906349229) (lf 14564368595) (lf 1056831) (lf 15906349229))) (node (node (lf 11476885643) (lf 31339772715033) (lf 958565) (lf 133051376877596)) (node (lf 12282159239) (lf 12953551032) (lf 1974479) (lf 15435874362)) (node (lf 56628540203047) (lf 14832771277) (lf 7986798679) (lf 136354877866086)) (node (lf 35737416622097) (lf 118211661586583) (lf 3326241) (lf 35737416622097))) (node (node (lf 11745239183) (lf 106115288604825) (lf 15503777959) (lf 1335386)) (node (lf 972878684850667668) (lf 1745097) (lf 16175177905) (lf 13825065027)) (node (lf 7046897705) (lf 14027448463) (lf 136905573990584) (lf 7046897705)) (node (lf 106114751733905) (lf 14564384921) (lf 9663963152) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 7852236853) (lf 68725718556701) (lf 95667712540696)) (node (lf 936845489248239752) (lf 68723570860085) (lf 1925227) (lf 11677769774)) (node (lf 1261718) (lf 14027399367) (lf 1099011914909499570) (lf 126457662455886)) (node (lf 783720904639398026) (lf 132505178546321) (lf 139104664527069) (lf 783720904639398026))) (node (node (lf 110512261177481) (lf 101717107957927) (lf 1769680) (lf 10940022812)) (node (lf 954862087250813074) (lf 4228341815) (lf 132507057873101) (lf 128655075131446)) (node (lf 1859747) (lf 129206509478091) (lf 136905641074869) (lf 15704342618)) (node (lf 279249568330498062) (lf 16443449557) (lf 974911) (lf 279249568330498062))) (node (node (lf 95118293049483) (lf 66524279021593) (lf 531481937547378758) (lf 11678277678)) (node (lf 7896026202252887867526) (lf 614467) (lf 1925295) (lf 16643981370)) (node (lf 100616656707719) (lf 14832738445) (lf 66528440393833) (lf 136355146301546)) (node (lf 62125695672337) (lf 972895731106496662) (lf 3162407) (lf 62125695672337))) (node (node (lf 11745222791) (lf 7084382990303170461848) (lf 62129454243913) (lf 15704809578)) (node (lf 50031738724379) (lf 56630151028807) (lf 132507057856721) (lf 737347)) (node (lf 15637749927) (lf 936862535504150670) (lf 8389615723) (lf 15637749927)) (node (lf 7084346957107568115856) (lf 16711885013) (lf 9664151568) (lf 7084346957107568115856))))) (node (node (node (node (lf 1138823) (lf 32439150206995) (lf 16711884953) (lf 117657408552976)) (node (lf 44532435656719) (lf 9150449853405299277976) (lf 66528037642281) (lf 16644333688)) (node (lf 103914386186389) (lf 113812943986823) (lf 65428794531891) (lf 15705071722)) (node (lf 15637881001) (lf 62127843418129) (lf 8255332411) (lf 15637881001))) (node (node (lf 11208351879) (lf 12416622741) (lf 14832738461) (lf 13087473688)) (node (lf 10403111059) (lf 139101174472885) (lf 549497984988561450) (lf 136351119769646)) (node (lf 35736342732825) (lf 15638077641) (lf 68727329415253) (lf 138552290541646)) (node (lf 12684992683) (lf 63227757748243) (lf 139104597409980) (lf 12684992683))) (node (node (lf 1138699) (lf 101167352135830) (lf 133606435250403) (lf 13087506460)) (node (lf 10268893319) (lf 4722659250934311747632) (lf 132507057627309) (lf 12885426234)) (node (lf 1417385) (lf 1053955576127045770) (lf 8121147507) (lf 15435874405)) (node (lf 11879702695) (lf 4353854988144777773126) (lf 8658067521) (lf 11879702695))) (node (node (lf 918828892453707914) (lf 106115288719513) (lf 128108608643271) (lf 12886237248)) (node (lf 119307280507029) (lf 1728707) (lf 1974385) (lf 12885639232)) (node (lf 6715398561535624495238) (lf 423382350740144142) (lf 4722911483302723125304) (lf 136355683172466)) (node (lf 106114751783081) (lf 66526426882073) (lf 3162443) (lf 106114751783081)))) (node (node (node (lf 1204363) (lf 100617462112403) (lf 4501428942933745877018) (lf 131951059927056)) (node (lf 114910844559503) (lf 4501284810151336165402) (lf 136905372803273) (lf 11677417518)) (node (lf 846763051944411276) (lf 127008023044231) (lf 134706483716307) (lf 16241942642)) (node (lf 32438747504683) (lf 16174948559) (lf 2072701) (lf 32438747504683))) (node (node (lf 13356032135) (lf 1499191) (lf 6376087639) (lf 10201374744)) (node (lf 14161240211) (lf 139100905906333) (lf 68727060930667) (lf 12214362166)) (node (lf 319523) (lf 15638012041) (lf 139104933028083) (lf 128657222615126)) (node (lf 11879686285) (lf 963886882651390098) (lf 1056891) (lf 11879686285))) (node (node (lf 10403029131) (lf 31339772813337) (lf 827491) (lf 126454307012636)) (node (lf 12282159251) (lf 106115557171377) (lf 1135039063399170220) (lf 14362001466)) (node (lf 1368103) (lf 14027432139) (lf 7986896999) (lf 128658296356966)) (node (lf 1450033) (lf 119311441748167) (lf 3162371) (lf 1450033))) (node (node (lf 43433863536647) (lf 136901614297241) (lf 15504007367) (lf 14362001443)) (node (lf 119309428007049) (lf 1679555) (lf 576522881958805552) (lf 133053792796736)) (node (lf 1384489) (lf 14027448523) (lf 136904835801273) (lf 1384489)) (node (lf 106114751766673) (lf 119311441764505) (lf 3187075) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 1089970077883973778) (lf 68725718605909) (lf 85772107743256)) (node (lf 936828446616682632) (lf 35738222026797) (lf 1080992019110232232) (lf 113261375242286)) (node (lf 990895282651824268) (lf 8486466157489704943750) (lf 134156727894226) (lf 117661569302606)) (node (lf 58827831894059) (lf 132505178579089) (lf 4722929499901061201980) (lf 58827831894059))) (node (node (lf 40133852274697) (lf 4353710855362368126998) (lf 14765719760) (lf 133051108442136)) (node (lf 46731190542357) (lf 4362592315) (lf 68727060930605) (lf 12214550582)) (node (lf 1368227) (lf 58829979639883) (lf 139104664576181) (lf 138552827412566)) (node (lf 15906218125) (lf 14832804051) (lf 1007711) (lf 15906218125))) (node (node (lf 13624369291) (lf 66524279136281) (lf 1892455) (lf 136349911810076)) (node (lf 14429642887) (lf 12953551024) (lf 1974447) (lf 15704342586)) (node (lf 56628540137479) (lf 15906513101) (lf 7986798647) (lf 138553901154406)) (node (lf 62126769446959) (lf 118761685926086) (lf 3178789) (lf 62126769446959))) (node (node (lf 13892722831) (lf 136902151184553) (lf 1044962122311188646) (lf 15435874339)) (node (lf 972878684850667656) (lf 1745101) (lf 16175145169) (lf 13826023502)) (node (lf 11879653543) (lf 13893198023) (lf 136904768684216) (lf 11879653543)) (node (lf 132504104607913) (lf 136903762043081) (lf 10939924496) (lf 132504104607913)))) (node (node (node (lf 10134560903) (lf 12416622771) (lf 68725718491165) (lf 100065759117336)) (node (lf 1204243) (lf 68723570860077) (lf 59930564976683) (lf 126455514972206)) (node (lf 1261710) (lf 14564270279) (lf 133605831098546) (lf 128656685744206)) (node (lf 1053936882281627786) (lf 16174948497) (lf 139104664527037) (lf 1053936882281627786))) (node (node (lf 110512261243017) (lf 101717107957911) (lf 14765719760) (lf 95667980976156)) (node (lf 954862087519248530) (lf 4228341807) (lf 139104127639757) (lf 131953610063926)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 1135043461982863540) (lf 16107044954)) (node (lf 279249568330465294) (lf 14564368533) (lf 778303) (lf 279249568330465294))) (node (node (lf 112710479093899) (lf 106115288719541) (lf 531481937547378726) (lf 12214255651)) (node (lf 1253401) (lf 680003) (lf 1892559) (lf 16912449594)) (node (lf 127005875314855) (lf 1695823) (lf 66528306077753) (lf 138554169589866)) (node (lf 62126769446953) (lf 118761685827734) (lf 3350935) (lf 62126769446953))) (node (node (lf 13892706439) (lf 9150449853405433594024) (lf 62129454243881) (lf 16107462768)) (node (lf 10537361555) (lf 56630687948871) (lf 132507057660081) (lf 1597530)) (node (lf 12416589993) (lf 1712209) (lf 8389615707) (lf 12416589993)) (node (lf 8855301943827497320616) (lf 14564368537) (lf 105562780467216) (lf 8855301943827497320616))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 136903761928345) (lf 9664413712)) (node (lf 114908697059469) (lf 33539064487979) (lf 136905372803303) (lf 16912449571)) (node (lf 121506572230805) (lf 127008023060679) (lf 4501537042520553046098) (lf 16107044931)) (node (lf 15637749897) (lf 62127843385361) (lf 8255266907) (lf 15637749897))) (node (node (lf 13355835527) (lf 16443187381) (lf 16980353181) (lf 113259898847256)) (node (lf 12013723795) (lf 106115557073053) (lf 15906726115) (lf 138550143057966)) (node (lf 35736342732817) (lf 14027399305) (lf 68727329415221) (lf 14362034262)) (node (lf 11611234445) (lf 133605092925651) (lf 139104597278908) (lf 11611234445))) (node (node (lf 5033287691) (lf 101167352037526) (lf 1053968771877191842) (lf 113260167282716)) (node (lf 12282175639) (lf 4722659250934311747616) (lf 139104127393965) (lf 548922)) (node (lf 1482921) (lf 1679437) (lf 8121147495) (lf 16107044965)) (node (lf 11879702671) (lf 4353854988144777773078) (lf 8658034801) (lf 11879702671))) (node (node (lf 1171471) (lf 136902151184567) (lf 128108608643239) (lf 1597603)) (node (lf 101715094462601) (lf 1859779) (lf 62129722695729) (lf 126456722931776)) (node (lf 8486285992611741450374) (lf 423382350740111374) (lf 136905641238745) (lf 138554706460786)) (node (lf 97318524493969) (lf 66526426767385) (lf 3318163) (lf 97318524493969)))) (node (node (node (lf 1335435) (lf 133602945179827) (lf 4501428942933745811482) (lf 133050571571216)) (node (lf 114910844559501) (lf 4501284809600976371738) (lf 136905372803241) (lf 105564793733166)) (node (lf 990878240020267148) (lf 7896134315035445444742) (lf 134706483716275) (lf 16643981379)) (node (lf 58827026571307) (lf 14027448465) (lf 68727329366077) (lf 58827026571307))) (node (node (lf 7305658333200028598407) (lf 65424767508519) (lf 6376087631) (lf 126454038577176)) (node (lf 14161436819) (lf 864795044384964764) (lf 62129722712109) (lf 13087719478)) (node (lf 352291) (lf 8560262142083443769480) (lf 136905641320661) (lf 131955757547606)) (node (lf 15906250925) (lf 1089987672217763986) (lf 1056887) (lf 15906250925))) (node (node (lf 10403045515) (lf 35737953558553) (lf 860261) (lf 128653330300956)) (node (lf 14429642899) (lf 106115490054320) (lf 1974507) (lf 737338)) (node (lf 30239724216359) (lf 14832738507) (lf 7986896983) (lf 131956831289446)) (node (lf 62125695688749) (lf 119311441748119) (lf 3187075) (lf 62125695688749))) (node (node (lf 9731956875) (lf 106115288703129) (lf 15504007335) (lf 14362632278)) (node (lf 828746454143238280) (lf 1745091) (lf 576522881690370096) (lf 136352327729216)) (node (lf 3825541159) (lf 14027448519) (lf 136905574121688) (lf 3825541159)) (node (lf 132504104607917) (lf 14564384969) (lf 83572547584016) (lf 132504104607917)))) (node (node (node (lf 873787397950750854) (lf 1482805) (lf 68725718605901) (lf 10200834072)) (node (lf 936845489248256140) (lf 35738222026781) (lf 1117020816129196200) (lf 117659421818926)) (node (lf 10403111055) (lf 1646665) (lf 134156727894194) (lf 13825163342)) (node (lf 58827026554891) (lf 16174948553) (lf 4722929499900524331068) (lf 58827026554891))) (node (node (lf 84122371432583) (lf 4353710855362368028694) (lf 1802456) (lf 136349643374616)) (node (lf 86321931657363) (lf 4362592311) (lf 62129722466349) (lf 12214640694)) (node (lf 1400995) (lf 50033081278475) (lf 139104933028053) (lf 827482)) (node (lf 1433647) (lf 16443416787) (lf 1007679) (lf 1433647))) (node (node (lf 95117487743115) (lf 66524816023593) (lf 65427989127267) (lf 138548935098396)) (node (lf 14429905047) (lf 12953518256) (lf 1925351) (lf 16107044922)) (node (lf 88859811120682653817520134) (lf 14027432077) (lf 7986667575) (lf 131957099724906)) (node (lf 62125695688721) (lf 972895731106496662) (lf 3309861) (lf 62125695688721))) (node (node (lf 11745222795) (lf 136902151184537) (lf 1908841) (lf 15436374118)) (node (lf 972878684850651272) (lf 116561924391106) (lf 16175145137) (lf 14362001475)) (node (lf 12416524455) (lf 13893197967) (lf 1121530463204868280) (lf 12416524455)) (node (lf 132503030800529) (lf 119311441666201) (lf 95667175669776) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 12685058227) (lf 16980353237) (lf 10201022488)) (node (lf 10134659219) (lf 68723570860061) (lf 549498535348551754) (lf 128654538260526)) (node (lf 1228942) (lf 15638012103) (lf 2007157) (lf 131955220676686)) (node (lf 1053937981793255562) (lf 8855378520966094717072) (lf 139104664395965) (lf 1053937981793255562))) (node (node (lf 756688309946753158) (lf 101717107859607) (lf 1859683) (lf 100066027552796)) (node (lf 1237015) (lf 4228309039) (lf 139104127639725) (lf 133053121708086)) (node (lf 1384611) (lf 1053955576194228418) (lf 1117027414004367540) (lf 16241279066)) (node (lf 279249018239107086) (lf 16443482325) (lf 576527830432333886) (lf 279249018239107086))) (node (node (lf 95118293082253) (lf 101717107974297) (lf 531481937547149350) (lf 12215148598)) (node (lf 3246879176145877778452) (lf 811075) (lf 1892527) (lf 13087801408)) (node (lf 100617059360903) (lf 44535523139655) (lf 4722911483303528562776) (lf 133057014022256)) (node (lf 62126769446929) (lf 118211594469526) (lf 3178821) (lf 62126769446929))) (node (node (lf 13892968591) (lf 9150449853405433594008) (lf 66527500755017) (lf 16241279011)) (node (lf 10537361547) (lf 47834057990151) (lf 132506789224625) (lf 15435874371)) (node (lf 11879653513) (lf 62127843434573) (lf 8389615675) (lf 11879653513)) (node (lf 8855234388183685070992) (lf 136903762026649) (lf 9664225296) (lf 8855234388183685070992))))) (node (node (node (node (lf 1335431) (lf 63225878470707) (lf 9150562459341049888920) (lf 126453501706256)) (node (lf 97316511015049) (lf 4501284810151336230954) (lf 136904835915977) (lf 16912769148)) (node (lf 121508719730843) (lf 118210990497927) (lf 4501537042520553046066) (lf 16107724912)) (node (lf 8560118009301034123400) (lf 14027448525) (lf 8255266875) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 12685058197) (lf 139103053717661) (lf 117657945423896)) (node (lf 14161207443) (lf 139101174472877) (lf 1062978719843958954) (lf 12214288438)) (node (lf 35736342700049) (lf 15638143177) (lf 68727597867093) (lf 14362124374)) (node (lf 15906218155) (lf 118211795902611) (lf 139104060407996) (lf 15906218155))) (node (node (lf 5033385995) (lf 100617260679318) (lf 1089997568896155810) (lf 117658213859356)) (node (lf 14429659287) (lf 4722659250934311682080) (lf 1080994218401956012) (lf 1597498)) (node (lf 1482925) (lf 6241755211) (lf 8121147479) (lf 16643981413)) (node (lf 11745419407) (lf 4353854988144777674774) (lf 8658034753) (lf 11745419407))) (node (node (lf 25839664226311) (lf 101717107875993) (lf 15638257863) (lf 13825064995)) (node (lf 119309428007063) (lf 11953940565911115726914) (lf 576522881959002192) (lf 128655746220096)) (node (lf 8486322021408760414342) (lf 423381800648753166) (lf 136905641238713) (lf 138555109113976)) (node (lf 106114751783057) (lf 14564384981) (lf 3162467) (lf 106114751783057)))) (node (node (node (lf 1597579) (lf 133602945163411) (lf 4501428942383386017818) (lf 136349106503696)) (node (lf 114910844559497) (lf 1548349) (lf 132506789159081) (lf 11677491246)) (node (lf 990895282651873428) (lf 8486430125394151096454) (lf 134706483585203) (lf 16644595832)) (node (lf 58827831877675) (lf 16174948557) (lf 4722929499901061333084) (lf 58827831877675))) (node (node (lf 13745036271623) (lf 65424633258023) (lf 6376054863) (lf 128653061865496)) (node (lf 15944596496403) (lf 1135012671898681516) (lf 68726792478765) (lf 113261912113206)) (node (lf 417827) (lf 1663051) (lf 136905641320629) (lf 133055269191766)) (node (lf 12684992653) (lf 1744981) (lf 1056863) (lf 12684992653))) (node (node (lf 11476787339) (lf 66524816023607) (lf 893029) (lf 131951865233436)) (node (lf 118209782145171) (lf 106115490054320) (lf 1974503) (lf 827450)) (node (lf 30239724199943) (lf 13758980237) (lf 7986896951) (lf 133056342933606)) (node (lf 62125695688745) (lf 119311441649815) (lf 3350935) (lf 62125695688745))) (node (node (lf 9731956871) (lf 136902151184565) (lf 127008828350631) (lf 737315)) (node (lf 972861642219094152) (lf 1679561) (lf 16175177937) (lf 138551351017536)) (node (lf 7046832169) (lf 114912858267791) (lf 136905574121656) (lf 7046832169)) (node (lf 132503030833297) (lf 16711885015) (lf 85771570872336) (lf 132503030833297)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 68725718605853) (lf 10939990040)) (node (lf 936845489248256136) (lf 68723839311931) (lf 1117024664621220008) (lf 11677679662)) (node (lf 10335993998) (lf 7047028807) (lf 134156727763122) (lf 13825253454)) (node (lf 96218878664843) (lf 14027399313) (lf 4612235521360850026556) (lf 96218878664843))) (node (node (lf 92919001391241) (lf 4353710854812276670486) (lf 1802448) (lf 138548666662936)) (node (lf 117108525703317) (lf 4362592303) (lf 139104396091627) (lf 126456051843126)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 139104933028021) (lf 15435874394)) (node (lf 279249568330498086) (lf 14832836821) (lf 974943) (lf 279249568330498086))) (node (node (lf 112709673787531) (lf 66524816023577) (lf 65427989127207) (lf 11677319203)) (node (lf 118209782145159) (lf 581699) (lf 1925327) (lf 16241279034)) (node (lf 100617059377319) (lf 15906611405) (lf 2039929) (lf 133056611369066)) (node (lf 62126769446957) (lf 118761685926038) (lf 3326245) (lf 62126769446957))) (node (node (lf 13892706443) (lf 136901614182553) (lf 66528037642343) (lf 15704342563)) (node (lf 1269787) (lf 1630279) (lf 16174948529) (lf 14362894422)) (node (lf 11342766217) (lf 13893165199) (lf 8389615731) (lf 11342766217)) (node (lf 132504104607889) (lf 136903762043033) (lf 100065222246416) (lf 132504104607889)))) (node (node (node (lf 13355786375) (lf 16443154611) (lf 14832803997) (lf 105563317338136)) (node (lf 10403094675) (lf 68723839311901) (lf 549498535348551722) (lf 131953073193006)) (node (lf 10335993998) (lf 13490512009) (lf 68727597867123) (lf 133054732320846)) (node (lf 4094042157) (lf 1728595) (lf 139104127525053) (lf 4094042157))) (node (node (lf 900812294115631238) (lf 100617327796375) (lf 63229100089443) (lf 10469457948)) (node (lf 47832447000599) (lf 1581121) (lf 139104396091597) (lf 136351656640566)) (node (lf 1417379) (lf 927853687049044106) (lf 1135041812513849524) (lf 16643981402)) (node (lf 11879702699) (lf 14832803989) (lf 8658067577) (lf 11879702699))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 531481387455791142) (lf 475171)) (node (lf 3246879176145877778440) (lf 1630403) (lf 1695919) (lf 113262583201856)) (node (lf 127005875364007) (lf 44535523139599) (lf 4722911483303528562744) (lf 136355548954736)) (node (lf 106114751783085) (lf 1777753) (lf 3293509) (lf 106114751783085))) (node (node (lf 7600842263877932630150) (lf 9150418326558640242840) (lf 66527500754985) (lf 16241680498)) (node (lf 85772310036618) (lf 56630687883271) (lf 1085497268139327664) (lf 15436636262)) (node (lf 15637815465) (lf 62127843434569) (lf 8255332459) (lf 15637815465)) (node (lf 1466419) (lf 16711885001) (lf 13087408144) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da60ea81dd0d19 0x1da42fa81d30bf5 0xb5c16e84588ed3 0x4ac098845a8ed7) (w 0x1dbe19082f48edb 0xb223b8c54508b1 0x774164477383a2 0x1dde1fa82f48eeb)) (q (w 0x1de623b85450ab9 0x90a3bdc5890b79 0x93c118477d82ea 0x52c22d477f856a) (w 0x92412147818482 0x1e161a5876e8f07 0x13b23c3c151036d 0x74c164478986f6))) (q (q (w 0x1e3614a864e8f17 0x1b323c7c2bb0d19 0x1a9a3c8c5850b0e 0x1ca23c9c2b3056a) (w 0x1cc23cac5450a8e 0x1e563ca87510aa2 0x1e5e35185470d29 0x1e662a385550d7d)) (q (w 0x1e6439885490d61 0x15142a486b68f33 0x1afc2a987508f37 0x64c0dc479b8f36) (w 0xadc159868a8f3b 0x1e8606a811e8f3f 0x15023d1c2970585 0x74c0db47a5844a)))) (q (q (q (w 0xa642c847a78576 0x13a23d4c5bf0a52 0x1023d5c1cf0906 0xc841ed47ad803a) (w 0x11dc22e47af8632 0x11dc2b147b18a8a 0x1ed62a285bf0f67 0x168a3dbc21b0421)) (q (w 0xb120d3c1a3034e 0x14ac28b47b9852e 0x1ef613681488f77 0x10e23dfc40301e9) (w 0xe2c21c47c18802 0x1f16063811c8f87 0x1ac23e3c0c70231 0x1f2608c80c5018e))) (q (q (w 0x1f2e37b866d0029 0x1f36344807d0d5d 0x1ab432e80750029 0xfd407747cf8d12) (w 0xacc16343f5818e 0x1f4e0f982d48fa3 0x1b6a3eac3950871 0x523ebc6cd0af6)) (q (w 0x1cca338c6fb0ce2 0x523ecc7410856 0x523edc6870e22 0x523eec6dd0cc6) (w 0x3f43efc6c70cc2 0x6a415847e181f6 0x17823f1c2d105aa 0x1f962eb82e70b9e))))) (q (q (q (q (w 0x108420e838905e9 0x10da3f3c4350872 0xbd421087e9870e 0x1fae3f3840107f6) (w 0x1fb6210841d05e9 0xa9c2d381ad05a5 0x1ef613887bc8fdf 0x1c923bbc3eb0eed)) (q (w 0x1c4a3f8c42d085e 0x10ac21686f70fd6 0x19c403b87148fe7 0x1fde12482348feb) (w 0x1fe636f84df0d19 0x1b7c3fdc38705e9 0x1ac421586b28ffb 0x1ccc2a387668fff))) (q (q (w 0x200e1a985a09003 0x1aba402c2f50a7a 0x52403c7210a92 0x3b232ec6ad0cba) (w 0xb4a404c263018a 0x2036153880b83be 0x1b84358824f0e61 0x20460af8246901f)) (q (w 0x1b6a409c26b0485 0x205636386c90fd6 0x1b0240bc0770235 0x206635686af0fd6) (w 0x1a2a40dc1df0291 0x1a9c3de82bd03be 0x15dc2c947bd8cc2 0x207e3368148903b)))) (q (q (q (w 0x522410c5dd05cd 0xa9c16946878d0e 0x1ef436d81491047 0x198613682710cc2) (w 0x209636585470db1 0x209e1f884030f31 0x173e09d85cf0bad 0x4622ebc0750235)) (q (w 0x14ac2b848298182 0x206a416c4031057 0x1dc3ee481b83c6 0x1dc03a8692905f) (w 0x4cc09b82469063 0x20be41786de9067 0x20d616f82e307b9 0x90c02680a90029))) (q (q (w 0x20de06a811d0232 0x1bb241cc52b0a29 0x10ca41dc5c30b7e 0x122c3f682f5071e) (w 0x20f62b885730a6a 0x1cc241fc3a10815 0x9d43df48418b8e 0x1c8c1c587608f7f)) (q (w 0xe5437987ec9087 0x14ac2b648458716 0x17142e486ec908f 0x212e1c784369093) (w 0x1bbc37482f50fda 0x5fc0a4484d8dba 0x6a42b885730452 0x21461a68436909f)))))) (q (q (q (q (q (w 0xa9c429c1ed05a5 0x18dc2e0863090ab 0x4cc09b824090af 0xb54201884f10b3) (w 0x2ea427c26305a2 0x42611383bf0212 0x90242dc2df0621 0x206c0e1885d843a)) (q (w 0x162439c485f90b2 0x4223c8c7910da6 0x3cc21a8861813a 0x217440d486381ea) (w 0x2ea40dc85902be 0xeec113809f0206 0x31440488630232 0x1cda404c26305a2))) (q (q (w 0x195242cc74f0742 0x192a42ec297052a 0x1b5a431c6d1052a 0x1a92432c651052a) (w 0x52433c63b053e 0x52434c6590d22 0x2ea435c8351066 0x21b604f83bf020a)) (q (w 0x19a637986690029 0x592437c3a707ad 0x152c39748718266 0xd4c26548738aa2) (w 0x21d628f85608997 0xb1243bc0bf0469 0x64c1454879853e 0x9f243ec29d10f7)))) (q (q (q (w 0x9fa13ec281028a 0x1582140c143028e 0x81c144487f87c6 0x220e255849e9103) (w 0x2216255847709cd 0x9ee0a1814704f5 0xf520fcc17b03f1 0x1cda443c2df05c6)) (q (w 0x163a444c6b302a2 0x884158488b8956 0x223e0ea84ea911b 0x224606980cd0029) (w 0xa2a442c5af1109 0xa742ca4893853a 0x225e0c981bc912b 0x17ac2e548998b76))) (q (q (w 0x4ec00085d31137 0x6360c68195113b 0x20cac29d1039 0x522e5c5cd0b96) (w 0x21ea2e6c0d10196 0x165244fc5bb0b66 0x94c11a48a18956 0x229612682349147)) (q (w 0x18d2453c1ff0465 0x128a454c24d049e 0xac416748ab887e 0x1b640c986a2915b) (w 0x22c60a88234915f 0x16ec2d982070519 0x22d60a881bc9167 0x111a45bc29d0b25))))) (q (q (q (q (w 0x1ec08e44478272 0x16bc14a82c49173 0x81c11848bb8b76 0x144027811a8463) (w 0x22f60ea81b8809f 0x14f245fc5bb1169 0x5440dd48c18772 0x231610382329187)) (q (w 0x22ca463c1511131 0x8a429e48b38326 0x131a464c5a70b42 0xef42d344fb89f6) (w 0x233628e85609197 0x1c8a2f1c5eb0bc5 0x1f443448cf8a3e 0xca404c48d180f6))) (q (q (w 0x16ec2d7877491a7 0x235e0e584ea91ab 0x236634f81d10c15 0x236246dc3e30ac5) (w 0x236246ec1b503a6 0x16bc3d948d98ed2 0x10ac37148df8b6e 0x11d42b648e18dc2)) (q (w 0x239612986ec91c7 0x239e26f84db02d1 0xf5c18083e705e9 0xdcc1ee48e987ba) (w 0x47c02980150156 0x35433186dd06ea 0x10b437148eb91c2 0x23ac477c6df11db)))) (q (q (q (w 0xfb418083da91d7 0x10cc1b483da91e3 0x23a417a83b10766 0x1e1421b436991e2) (w 0xec41f682f5069a 0x238401583db07ba 0x23ae36e88eb004e 0xd6c1bc87af0ff9)) (q (w 0xec401188eb0dba 0x238401583db07ba 0x13aa475c8ef004e 0xddc08f48f38956) (w 0x35447686df07ba 0x1df443848f591c2 0x20bc03e80a90efb 0x23d408e80d50dbe))) (q (q (w 0x1b7c47583dd0612 0x23d647080d511da 0x23d4055882f0239 0x238406a88ed11d6) (w 0x5d426d816491ef 0x20bc03e80ad0486 0x35447a88f7023e 0x1b7c47588e10cc6)) (q (w 0xe243fe48eb91da 0x19023fec6df0dba 0x11dc2af48f5853a 0x23e61db82f491ef) (w 0xde247dc4df02d1 0x20ba47ec0230056 0xf6a417c6df00f6 0x1b7c47380270056))))))) (q (q (q (q (q (q (w 0x198c1f386e3085a 0x23ea47fc8eb11c2 0x1b7c3fe84db11fa 0x23b447f88eb0cc6) (w 0x15cc3d886ec91f7 0xc7426981750dd2 0xc3c0b481670636 0x1b7423883730dca)) (q (w 0x23ec475814b0cc6 0x1b7a015c02b05ee 0x23ac33188ed11ce 0xdce12988de82d3) (w 0xfbc3d8c61f0dda 0x1b9437483df07e2 0x238426d84d107b6 0x9c01588eb0d52))) (q (q (w 0x224a015c8ef02d2 0xbd20b4c5bb0b66 0xee421a48938772 0xce619c88ee91cf) (w 0x23ae1f383ed05e9 0x23ee02986dd067d 0x1b8c21583690dc1 0xce636e833911f6)) (q (w 0x92412982450d51 0x14c36e834286d3 0x1b9446f86e88687 0x1bb41b484db09a2) (w 0xf7c1f883ef0c3e 0xd341a586e10866 0xd0c37183410856 0x14c01586dd0672)))) (q (q (q (w 0x16ec2db88a28673 0x228e1ff82f48687 0xce61ba8339023d 0x23ba1bac1430505) (w 0x23ac1ed43398672 0x231e03488c691df 0x23ee1bc838711dd 0xfc41f787b10d51)) (q (w 0x10cc12386e907be 0x1ff426d86e509a2 0x20bc01580ad074e 0xce421586e111f6) (w 0x1b8c21686df0dba 0x1b8c21586e107ba 0xe9e1d982f48673 0x1bb437783690f69))) (q (q (w 0xfc41f784210c3e 0xf6c37483df11d6 0x1b7c26d86e509a2 0x23b419c802b0dba) (w 0x89429f402b91c2 0x5a219cc56d0ae6 0xddc36f41698326 0x47401586e3085a)) (q (w 0x1ec60a8845a8057 0x8ca284c2070a11 0x11d42b948ed8492 0x11dc27448fb8492) (w 0xd0e0a8834291fb 0xf3c475833b06f1 0x1b7444886df0872 0x334216882f0cc6))))) (q (q (q (q (w 0x124a331c02b0dc6 0x22462b685710306 0x136c37283430dda 0x2f41e983b50ff2) (w 0x31c30f80d50d52 0x1ff41f383890056 0x10b436f86630716 0x5fc2b9402b8dc6)) (q (w 0x13b2480c17b11ff 0xdb401549038396 0x1b8c21686df0cc6 0x198e21e849c8057) (w 0x139a015c02b11c1 0xe243fd48e18956 0x223e255888e8ff7 0xde2482c5bb0f39))) (q (q (w 0x1c3a483c38d00e6 0xfbc35686230686 0x1bfc05e80d5018e 0xb7c26d883507a6) (w 0x10ac37b84df10d2 0x2400780130df6 0x19c421587ca9213 0x24360ba88709217)) (q (w 0x2a43bec77d048d 0x52487c0cb0232 0x19d230bc6230c2e 0xb8c48449118686) (w 0x244e1d983d29213 0x10e421a836d0ff6 0x54488868307de 0x21a430b865d1212)))) (q (q (q (w 0x10b433484db09be 0x31c06a80bd0ce2 0xe1c1d34911819a 0xde421a89158712) (w 0xf4a1e8c3d1079a 0x245e21c836d86da 0xf3c1f387fb06f1 0x46c02983d1122e)) (q (w 0x1ce21e8c00f00ee 0x237c39b84d50f3a 0x10b42dd806903aa 0x201248dc2531233) (w 0x169c11482110a36 0x22143a088058b42 0x136422287370e72 0x1cfc48d869709ba))) (q (q (w 0x1acc31486cd0c0a 0xd4c1bd842d0e76 0x2014391491b85ea 0x1c64222871b110a) (w 0xd4c1bd84dd09b2 0x145a402c72105ea 0x16dc2d78211119a 0xb5411082d2923b)) (q (w 0x5140a381fd123f 0x247648e87209243 0x248448e88c50e3d 0x1c8438e8253100a) (w 0x246c36486af0c4a 0x3c00685bb0b6e 0x2f42188391071e 0xf7c06680c701aa)))))) (q (q (q (q (q (w 0xf9c1e882f507de 0x20161f68911001e 0x136439b88850e71 0xe0448c869709ba) (w 0x1040494885885a 0x2466036809503e2 0x1a5c39c88c70e6d 0x1cec26984cd099e)) (q (w 0x1772442c42d110a 0x617380011136 0x2cc0578033005e 0x1b32019c0dd01be) (w 0x1d041298605110a 0x10b435986290e7e 0xce09080328167 0x1804390864504a6))) (q (q (w 0x1bc438b86af0c4a 0xd6448c80b30cce 0x201421b87ed0846 0xf9c1f682f5068a) (w 0x35405e83df07de 0xf44021800f018e 0x22cc36440b39222 0x1abc38d86930e3e)) (q (w 0x1cf445986cc8bbb 0x10b435987390d2e 0x1b408d80f70bba 0x11ac1de839d0a26) (w 0xbd426a84dd099e 0xf4c18c8351061e 0x3540598439086a 0x2ce48883d1001e)))) (q (q (q (w 0x1edc108821d05a1 0x137426c844488d7 0x804102889c8bbb 0x199e23b87b0840b) (w 0x241439c84d50e6e 0x177434b806903aa 0x1b342358515087a 0x1bc621686b30b6e)) (q (w 0x1c5e2ce82290a81 0xa04112817b0291 0x1ec638b82d305a2 0x42a378c5570de2) (w 0x52407e8059054a 0x14bc13984290172 0x342b685730a56 0x1c84216873e80b3))) (q (q (w 0x22162ee8514900b 0xa0413f81fd0436 0x226e16982d102f6 0x2216490821d1109) (w 0x22762ee846b0a29 0xa2a333c5b70ccd 0x2414032811b01ee 0x1c6426a871b0326)) (q (w 0x1a4c0ea86c90cce 0x16cc35786010e3a 0x1bc439d46678b76 0x10f4333842d0c0a) (w 0xa3c44e846b0a2a 0x16440287b11136 0xbd41cb8323072a 0x10d41d98351075a))))) (q (q (q (q (w 0xf4405983cd0872 0x334488800d001e 0x10d202cc0d5018e 0xf461eb80b38766) (w 0x199e41a88eb05ea 0x2ac09ec13d0029 0xb4c1ee822104fe 0x13740e2830f05aa)) (q (w 0xe4421a807f07e2 0xdc43d7866706a2 0x19a21b8c04d106a 0x652378c671085a) (w 0x1d04324889b8a3e 0x22762d7873d0d9a 0x1c8c322889b0d91 0x145c44e842d0e3e))) (q (q (w 0x4405580a90f62 0x199c3f684230de2 0x13441a85af100a 0xfc421b83b70822) (w 0x4641b8843907da 0x19ea333c059023a 0x1974341867506e6 0xf7405580150c2e)) (q (w 0x199c26d84d106ee 0xdc421c83df07e2 0x47408c804d106a 0x71c438437180b2) (w 0x9841ee824708e2 0x20cc41b80ab0152 0x464026883510d6 0x2ac3784373823a)))) (q (q (q (w 0xfbc1ed83d706ee 0x464026837306e2 0x9fa02cc059023a 0xdc616982d102f6) (w 0x46a1b9c39505e9 0xa94089466780da 0x914130814901fe 0x1acc21686ae8f63)) (q (w 0x135444f87389067 0x1cec36688df0e6e 0x227c38d48378d2e 0x1b2446f871909aa) (w 0x20dc216871d0d26 0x18942168628906f 0x227621e85149137 0xa3c40280f7106d))) (q (q (w 0x1ec41b8883304a6 0xd541c789210172 0xf7c08c8003086e 0x23ac1d883ef100a) (w 0x8c03783dd1136 0x14003800900f2 0x1ec01283db07e2 0x1ec602c80d3023a)) (q (w 0x1ec441bc42301fd 0x46401283db11d6 0x1400480d3023a 0x10d202cc0590006) (w 0x101c3d8c43906a2 0x1c4a44fc2ef05e6 0x22ce3f887150856 0x22cc03b807b1215)))))))) (q (q (q (q (q (q (q (w 0x10e418d8378918f 0x131c2d049058712 0xe1c488c2f50772 0x1f643f687e70fde) (w 0x2414188837902d2 0x14c07e86cb0c8e 0x46c07b8909002a 0x135c395866d118e)) (q (w 0x134426d84df0d2a 0x1cc20b4c0591166 0xde43fd834307f2 0x2142336c8b31212) (w 0xdae26b834106d6 0x15c40c189050925 0xd0c1de87310ada 0xde433687fb086a))) (q (q (w 0x30c3ff862706d6 0x5a4001802901a2 0x137c26d86950e52 0x2f4459890909a2) (w 0x5a602c88c7023a 0xe343ec888f0c09 0x16bc21c87e706f6 0x134439d84df0d2e)) (q (w 0x24240b4842b0e72 0xd0e02c88b309ae 0x754336c47709d9 0xe341fc86050e7e) (w 0x1a5c2d7837b0ff6 0x1cdc268873b09be 0x242426d81690856 0xd0e1a180591166)))) (q (q (q (w 0x14c482831106f1 0xdac1bc43118ce2 0xd0c18880030052 0x46c08e81690856) (w 0x22cc48484db118e 0x19444c416980b2 0x1ce4051811d0d9a 0x1a5c39b815109ae)) (q (w 0x136c002890f0ffe 0x16445984df02d2 0xd0e0ea81ba8623 0x46c03280730c0a) (w 0x1cec39b81510622 0x1ffc26885bb0d2e 0x5a426d8005121e 0xc4602c88b309be))) (q (q (w 0x19403983430c05 0x134439685bb0236 0x10ac34a872902a2 0x1448787ff0622) (w 0x22cc26f816909b6 0x19444b485180b2 0x2144051811d0d96 0x1cac34a872902a2)) (q (w 0x135c2dd83110856 0x136c002890f0ffe 0x16445984df02d2 0x46c051811c80b3) (w 0x10dc3c2843482d3 0x1e1613082d08623 0x902428c1490562 0x5960a2825b02ca))))) (q (q (q (q (w 0xb423f2c7e50275 0x226616a888f8352 0x1caa463c3810cd9 0x14742c9487b90f6) (w 0x10dc1908434920b 0x247614785a69237 0xbd4491c3b90b41 0x7f2492c38f09de)) (q (w 0xb542b7889902fe 0x1a4c2178694924f 0x24ae29585a09253 0x1b32496c3230871) (w 0x191a497c6cb0856 0xb22498c72501f2 0x1cda499c5bb0b5e 0x1a5a49ac7290856))) (q (q (w 0x18a249bc6950856 0x165249cc6270856 0x16bc255893b882e 0x10ac39d493d8b66) (w 0xe417a493f8e5a 0x250618d830c8073 0x144a4a1c0770239 0xa543e84945877a)) (q (w 0x12441f9856c928f 0x15b40c185709293 0x82e10582429297 0x16f24a6c391086d) (w 0x96406f494f8a86 0x162441f40318062 0xcc419a8000907f 0xcd622185128663)))) (q (q (q (w 0x21e24a8c3ef07ad 0x143c29e48798b86 0x171c1624953843e 0x13261ab84c892ab) (w 0x12724abc5c90b79 0x1024acc5790956 0xbd218fc01f063e 0x228a4adc40107f6)) (q (w 0xe3c1b948a387f2 0x257619984a286e7 0x26404a80190081 0x258618483dc92bf) (w 0x1a6c4b1c5450b79 0x259e2bd869692cb 0x25a630c80bf078d 0x145a4b5c0bd078d))) (q (q (w 0xdec1b048a7914e 0x1a7c25b86a492db 0x21c24b7c5c50b7e 0xaa4168497182e6) (w 0x25d617d83c692e7 0x5660ac82670489 0x16f22f0c5e105cd 0x6cc08949778afa)) (q (w 0x1de63bc869e8367 0x1a7c4bcc4770ee1 0x1dc08f497b8d36 0x25fe2bd85bc92fb) (w 0x158a4c0c4f90ad9 0x1294289498384a6 0x261e1de8434930b 0x26164c289898772)))))) (q (q (q (q (q (w 0x1a6a4c5c43d08b1 0xbec1b047798ef2 0x263e15c868a931b 0x264614e80f90511) (w 0xf5a4c9c37b09cd 0x1a4a4cac3d30052 0x26664bd899785f6 0xb524cdc2490abd)) (q (w 0xf7c21a499d8306 0x265418783d2933f 0x268e2a885bc9343 0x10ca4d2c3ef1121) (w 0xd4c21b49a787de 0xbd44d5c3571353 0x21c24c2c9850d22 0x26b61208243004e))) (q (q (w 0xf0a4d7c3b51121 0xd4c21949b185f6 0xfbc17a89b386ae 0xf7c1e149b5874a) (w 0xe7c1ab83530866 0x26de26b89290d2a 0x26e617a88a3135d 0x154426b8997136d)) (q (w 0x26144da89b90d2a 0x10ca4cbc69b0d22 0x228c1da83b31302 0x1a444cb84b905ea) (w 0x260c34444b9930a 0x260e1ab84369303 0x10ca4cbc32f0811 0x1a4417a83b10766)))) (q (q (q (w 0x11dc4c989851356 0x1a8c4b784a90d3e 0x12e6266869b0972 0x14524b7c2610481) (w 0x12e24c2c52f041a 0x12142b644b989aa 0x26ae1da856c9327 0x1a324dac0f70815)) (q (w 0x154c2de49b78f3e 0xfbc26b89a09377 0x1fb449549bd8d22 0x26fe34885c10d4a) (w 0x10e44b4c40312d1 0x270617d855106a2 0x15444e089690869 0xf7c3d8496985f6))) (q (q (w 0x1a5417a869b12d2 0x135c49486930d12 0x24aa4b4c9bd0d22 0x124a4e0c6a50842) (w 0xdec21b417982f2 0x1a7c4df85bc9387 0x15ec34d85510972 0x14bc1068516938b)) (q (w 0x99444c8850938f 0x271c32c879f0d1a 0x2412428c58b0846 0x9941688927051e) (w 0x10dc1c8879f0d1a 0x12e434f89bf10a2 0x3f405c810c90a3 0x5cc12285cd0196))))) (q (q (q (q (w 0x99416a889903fa 0xe441aa879f0d1a 0x18ec21a84370806 0x27144288411082e) (w 0x25a44e382f50cb2 0x1a5434884d71252 0x270434b857b137a 0x173625c869105ea)) (q (w 0x1502173c5df05cd 0x177e289851b043e 0x177c21e897b0d45 0x3544c048518b16) (w 0x171442882f707ba 0x1a7c35184770a8a 0xf7c1f886190d36 0x173434884d71342))) (q (q (w 0x1dc617d877090a3 0x1a8c23b84d70d26 0x177c21e869b0d3e 0x214434a85cd0b16) (w 0x15142e2855c90a3 0x267c351892788ee 0x1a943f685a10a3a 0x1a4434d84b910a2)) (q (w 0x26822e6c69f0b9a 0x170c2de485187de 0x173626685cc92d3 0x1a4445184cd1121) (w 0x26062e6852d05e6 0x10324cfc2fb08b1 0x17324dec58901f2 0x12c427349c19312)))) (q (q (q (w 0x17361f385cc938b 0x26624bdc2fb12f5 0x10f434d84d7099a 0x1a8c2e686950a26) (w 0x1dc22e6c9c11302 0x268434f869508ee 0x1a4426b84cd0d26 0x10f44c086a30d36)) (q (w 0x17362e689c10a26 0x16823b8c3e71341 0x26662988981883a 0x1e224e0c5bf0d4a) (w 0xedc21c47898396 0x1a224e4c437138f 0x1fb42d049cb931e 0x273e0d18198939b))) (q (q (w 0x17324e8c30907a5 0x25ec34a45cd89aa 0x1a4c34d83a512f7 0x13342e6843d09ae) (w 0x13344bd869a93a7 0x1a5a4bdc4d70d26 0x1a5c2168119136a 0x10e41e684d70d26)) (q (w 0x25ec1a88411073e 0x274c17a86970af6 0x12e428589cd0d4a 0x26d62e6843d0d22) (w 0x4724e9c5c10b79 0x275e08c89d5809a 0x47401182471395 0x144432c8691002a))))))) (q (q (q (q (q (q (w 0x16f42e683cd0752 0x26d434d8545086a 0x25ec26b8693085a 0x1a942e086970af6) (w 0x1a4425c850b139a 0x173421e84cd0d3e 0x10d41e689d693b3 0x173421e897b13b2)) (q (w 0x15444d8497b936a 0x26941ef86951252 0x142c4bd86a31122 0x1a4c34d85cd073e) (w 0x1de2494c4cd09ae 0xec4059497b87be 0x4624dac5cd0167 0x276e05389d98156))) (q (q (w 0x173434889b50756 0x277612b8954936b 0x12e4253834d0621 0x26d41d282f51252) (w 0x4624efc6910b9a 0xf344f0c9d701fe 0x108c1d487b113c7 0x279634883a505ea)) (q (w 0xfbc4f3c7790d45 0x27944da49e987be 0x273c08949e58b9a 0x27844eb80b906aa) (w 0x1a344a68921086e 0xfc42de86590f3e 0x15ec2a287b1079a 0x27344d286a50d46)))) (q (q (q (w 0x1a5c216869b0a1e 0x1a441d282f50752 0x273e17b83648cb3 0x27724f5c24d0591) (w 0x27a421a49dd8246 0x279432c85150a3a 0x173425c89b513be 0x24a426b8693099a)) (q (w 0x26fc2e286a28b9b 0x133434f85cd0cb3 0x9942b844b98972 0x111e17284468b9b) (w 0x11123d6c1770f59 0x4dc10944458272 0x58e09981628427 0x11221d5c2e30755))) (q (q (w 0xb7c18944498272 0xc3616f830c8627 0x6621d6c2e30759 0x4d40cd4199826a) (w 0xcfe170833e8337 0xc3a0b3c13302cd 0x4dc108430f85be 0x67609a819c8423)) (q (w 0xcf21a0c2e10681 0x4dc3db433d85c2 0x236615f88d88f6f 0x1772468c07711a1) (w 0xb7c4a045dd8272 0x1c5e1de87169253 0xcda3d4c57d0f51 0x4ac0aa433785b2))))) (q (q (q (q (w 0x4c6098844082ab 0x562220c2630d4d 0x17143d540c98192 0x1e8e15987a282b3) (w 0x11aa3d5c2630f79 0xb84188446b826e 0x1ef6165881a8623 0x21f21b4c25706d1)) (q (w 0x5040b2481b8afa 0x21f620f843482cb 0x8da330c2630cc1 0x20d447449418572) (w 0x4b6096818c91d3 0x24920c6c2d90661 0x15ec20442d98862 0x24962aa85bc8663))) (q (q (w 0x4ea442c1411109 0x175409d45d38ba6 0x17562f585e68277 0xb9a2ecc5eb0bb1) (w 0x176c2e842e78bca 0x4ce09980148ba3 0x520a0c1410029 0x4d400a41398272)) (q (w 0x4de09b8014826b 0x5209fc13f0029 0x19fc00a45db8cea 0x179e33d80148bcb) (w 0x522f5c6390029 0x19e400a46398d06 0x562f980148ceb 0x522003c0070291)))) (q (q (q (w 0x440a4400d801a 0x52633281488023 0x4c622582dd0261 0x254a16ec2e50889) (w 0xb9409c45f3876a 0x13ee1a984fa8273 0x17922edc6ff0bb5 0x1c1c2f345e58e16)) (q (w 0x17ae32185ea8bcf 0x19d231cc70f0c71 0x17fc00a46658e06 0x19d62e187a2802b) (w 0x217a33cc5490efd 0xaec40d467b8596 0xdae170836a8cff 0x20fa16cc39505b1))) (q (q (w 0x8a444246838856 0x1e8e4b186a28eff 0x263225cc4d50971 0x20fe349881b8666) (w 0x1a4422289890a25 0x2734352485f8972 0x11dc27384a90956 0x1a8c25c869d0d22)) (q (w 0x1a4c268869f1372 0xed425c869d1036 0x1a4417a83a50d2a 0x13bc34f48858d36) (w 0x15b24a9c9c10b8a 0x1a8c4dc896389e6 0x10cc1bd888512a6 0xe941d883b5126e)))))) (q (q (q (q (q (w 0x1a4417a885f0766 0xe2c41f485f8d2e 0x994344483f86f6 0x1a22442c2b90d1a) (w 0x1eda4a9c2b901aa 0x111428949898476 0x21c24c6c4b90d22 0x2b428a49b5803a)) (q (w 0xe3c41b84369373 0x275c08c88d109c2 0xeac3d883cd023a 0xbcc34884451372) (w 0x23460118246906f 0x12e442f88371319 0x340038136906f 0x144c4dc83aa931b))) (q (q (w 0x16f24dfc3ef1373 0xccc20449c18b0a 0x10b4268869293bf 0x1a5449b89a293cb) (w 0x1ec442f49a387de 0xe3c1c384e093d3 0x10844f7c43713db 0xbcc34884450bbe)) (q (w 0x1f8a4f8c4b910be 0x27bc2b4868d0846 0x14ac29787b10f3e 0x27bc4d189e893df) (w 0x1a5c2c2885f0d36 0x20dc4f884b90d3a 0x904068897093df 0x1a2416a89f18486)))) (q (q (q (w 0x1a2c3cf82b90d1a 0x27d6486824693e7 0x27de00280a70ef9 0x1a443f687a513e5) (w 0x15a44f949f9886e 0x12e44f689e913f2 0x27bc287885f05e6 0xa5c3e849ed906e)) (q (w 0x25ec4f289c093df 0x1a5c34d86a30a8a 0x20dc28e84b90d3a 0x27a44d189e913da) (w 0x1a5c2c2869b13da 0x212a4bdc4b90d3a 0x1714352869f0842 0x212e42f86a30b7e))) (q (q (w 0xa2c206849b0b2d 0x18ec07c829d0b0a 0x147434e84110846 0x1a2c35285b10b5e) (w 0x170434f838f086e 0x12e4425852b0d4a 0xccc207449b90be 0x20dc24d897a8b2f)) (q (w 0x196434f449b8d2e 0x251241bc353071e 0xed428d484b8766 0xccc4ac485f8a2a) (w 0x133c349869f128b 0x1a9434b869d09b6 0x2744349497b887a 0x10744bd884a9347))))) (q (q (q (q (w 0x27963f7891092f7 0x25644f4c4cf0d3d 0x127425489810d4a 0x27b61998585087a) (w 0x27b24f9c2f706c1 0x25ec34e869711ce 0x12e424d869105ea 0x1a744ac869e93db)) (q (w 0x27e626d869292b3 0x144a4f6c49b13da 0xbd44bd89ed11ce 0x27b625c849b0d22) (w 0x25ec4f683b10869 0x12e424d869105ea 0x16940d884c692f7 0x1a5a4fdc98113db))) (q (q (w 0x24ea4fec693085a 0xa408e493b853a 0x16f24ffc929004a 0x14b44c94a018f2e) (w 0x46c024810c9407 0xa941694a0581fa 0x28263d8897a940f 0x2e2505c0a70755)) (q (w 0x434088809d044e 0x108c4a64a0d8232 0x12ac49d868a941f 0x1652508c69d0b0a) (w 0xa7c1634a13853e 0x12e4508869e942b 0x63c0b785ce9423 0x1ea427584e70bd2)))) (q (q (q (w 0x256434581310942 0x140432b86990d46 0x12ac2c2849b08a6 0x5be25c869d0d3e) (w 0x1c13988d705a9 0x248405c8113054a 0x1da409389ee91af 0x1a2c43488d70d1a)) (q (w 0x186450680fd01f6 0x5bc2fa869f0806 0x270c507843706aa 0xbcc508863b0846) (w 0x1a7c2558a0912f6 0x27e425c869d0666 0x15242de416f8936 0x5bc267849a91af))) (q (q (w 0x44003886882df 0xe7c28b4959801a 0x198e25486629387 0x1fc00c8809136d) (w 0x272c062811d13ae 0x136c21084370722 0xbcc2038a08936f 0x26de24d897b136e)) (q (w 0x26dc4d4c9a91255 0x28024dbc97b0842 0x26dc25c869d0b0a 0x10844d4816f0d4a) (w 0x26a64bd816f0d4a 0x5841ee850f048d 0x4744eb807f0616 0xd4c4e689cb01aa))))))))) (q (q (q (q (q (q (q (q (w 0x126c26d86910722 0x3fa4dbc421086e 0x275c03f89cb800a 0xaa406a811d0232) (w 0x1da409382c69403 0x235c3448a010d1a 0xa3c3d883f10c32 0xe1c2fa85a70d3e)) (q (w 0x16141c88353071e 0x1a8c21084b90d3a 0x5bc35289a9136e 0x1a94210843712f6) (w 0x269a25cc97b02de 0x26a425c892b06a6 0x25ec0b786a50842 0x12e60ff889c82df))) (q (q (w 0x227610780cb0485 0x1e0a46bc4ab1275 0x161c2de478383fe 0x255614789549353) (w 0x27e20b7c16f0d2d 0xf724dbc697085a 0x26dc0b74a018616 0xfe4501416f8936)) (q (w 0x28261c58436936f 0x126c1ab865913d1 0x20dc21b816f12f6 0x3d20b7c16f12f6) (w 0x18644cd82d5011e 0x10fc282449b87c6 0x20de28f85430cb3 0x135c1ce849b0ef1)))) (q (q (q (w 0x1a6c34f84770a86 0x16041d088370d3a 0x268224dc69b0a3e 0xedc24d8695122e) (w 0x107435283b3077e 0x1a8434882f50d2e 0x219c2c9449b82de 0x107c208849b0d1a)) (q (w 0x1a8428f86970b02 0xbd420e86a502de 0xa3c169449b8d22 0x1a72433c1cb106f) (w 0x268434a84cd107e 0x1a4c216869b0d22 0x126c1d983b70716 0x1a4417a86970d46))) (q (q (w 0x1a444e382f48937 0x222c34e449b8936 0x16044cdc4d512f7 0x1a8c20886a50a3e) (w 0x1a5c34f816f0d42 0x126c34882f5083a 0x24dc21689a2938f 0x133c4e349a38d2e)) (q (w 0xedc448449b8936 0x1a4417a89c7877a 0xccc1984a118936 0x136c34e86930663) (w 0xf4a50bc3a109aa 0x1a92233c69508ce 0x28442b68467142e 0xecc20e83b70822))))) (q (q (q (q (w 0x1a4417a8697077a 0x119e24d816f0d42 0x119c49b89a31349 0xbd41de83b3076e) (w 0x267a233c49b0d22 0x1a7434989a3887e 0x28462a584cd09a2 0x284434a84d110a1)) (q (w 0x5bc350856d08ea 0x119c4c9869b0766 0x1a4417a83bd076e 0x9cc4ac44678936) (w 0x254c345449b84de 0x1a2c3cf888492a7 0x284607c840a910b 0x21a606880cb10d1))) (q (q (w 0xf6a50bc4670869 0x150c4d84a1981aa 0x120c0cf87e49437 0x13ac2c887a90902) (w 0x266c20a868b09ce 0x2794352851f0956 0x286c34d84d50d3a 0x195c34786990d26)) (q (w 0xf7c34f8581075e 0xdec1d0869105ea 0x1a9428f8778833f 0x67c26b84db13ca) (w 0x119c0b786a1086e 0xbd41f3869507be 0x150c2b0419f8d22 0x1a6c50d86928caf)))) (q (q (q (w 0x6c448884d509ae 0x147c35285a50b42 0x67c34682570cae 0x18641dc83df08ce) (w 0xf9c34a83a107f6 0x5bc350869105ea 0x195e2c0894e833f 0x67e50b819f0d45)) (q (w 0x133c34e883f0d35 0xf9c34a8437099a 0x119c34882f5142e 0xe844d8419f833e) (w 0x1a6626a869a8d1f 0xf0a3bcc06f0239 0x10fc24e483f873e 0x266e12482c89223))) (q (q (w 0x16420cfc19f0d2d 0xf9c49b49b18956 0x1a4417a819f086a 0xccc1b0419f88ce) (w 0x65620b819488cf 0x1f924f2c0bd0239 0xb52259c4b30962 0x156e124855b1206)) (q (w 0xb5416881a903f9 0x15742ad85629207 0x67c1fc8a168ab7 0x26aa0cfc69105ea) (w 0x15342de49ab89e6 0x27b64f685a0942f 0x14742b84a1b8a6a 0x24f614f893c943b)))))) (q (q (q (q (q (w 0x67a50fc3f90869 0x2b44fb4a218f62 0x16f2511c3ad13ef 0x195c3514a258b02) (w 0x16042044a278d42 0x44404f80b89453 0xf72516c1131457 0x5f40fe4a2f85ee)) (q (w 0x98c16882d50352 0x941ee4a319012 0x28d64ef869c9467 0x277a000c2fd0001) (w 0xccc4884a37873e 0x244625484b70d3a 0x244251cc0c707ad 0xe7c20449118b02))) (q (q (w 0x23241db89229477 0x28f615482d29247 0xf6c1e980a70759 0x29061cf840a947f) (w 0xf6a521c1f705a5 0x9741214a45818e 0x14c41d28512948f 0x292e29985149493)) (q (w 0x11419b4a4d841a 0x2802022c36506c2 0xd1c24e433781ae 0xc141e943478692) (w 0x280628e8926893b 0xf6a527c2490589 0xc1c17a4a518616 0x294e0548242860f)))) (q (q (q (w 0xb0a52ac373086d 0x149c259825503b6 0x9562ca85930a52 0x3d252bc3df0ac5) (w 0x218616880f310c2 0x10d24e2c37d1389 0x28fa52cca5507ce 0x29761788a5b8632)) (q (w 0x297e1788305147d 0x232217ec2fd0319 0x289434b4a61897e 0x1a8c350854314c7) (w 0x1a7426a896494cb 0x259634b86a31382 0x1a5c4b285890d15 0xfb41828a1892cb))) (q (q (w 0x15243cb869b0d12 0x5bc35189650a8a 0x27405d479794ca 0xd8a04ec0f301ea) (w 0x3dc14449658666 0x299e0fb82d494cb 0x16f2534c0d314a1 0x29b634d8a6b8a96)) (q (w 0x11602285e31041 0x16822f1c265059d 0x86c1094821897e 0x584537c247048a) (w 0x1944e74a7181a2 0xbd24e7c11f07b6 0x29421f4c3f307d2 0xff417a4a7381ae))))) (q (q (q (q (w 0x9d416a43fd880a 0x29d61de8338880b 0x1dba53bc4851326 0xce23b7c3b706a2) (w 0xce253cc2f10916 0x9d42b94a7b890e 0x5d411e816294fb 0x58e1ed8473004e)) (q (w 0x29fe29b825f0add 0x111a540c1630ae5 0x152c34c4a8389aa 0x2a1e1918338950b) (w 0x29ac3504a8985e2 0x2a2e114853e94d7 0x15ca546ca630d41 0x15345124a8f84d2))) (q (q (w 0xbc4179819e944b 0x160454285bc9523 0x27ca542c6970d42 0x29ec51049f386f6) (w 0x1a52510ca910f2e 0x29ee17b82fb147e 0x29ec22c84750671 0x288434d854b087e)) (q (w 0x1e5c542869d0d42 0x27cc51f43399522 0x2a342a68695134e 0x1a8434884870fda) (w 0x1a5c542869d0666 0x27ce3cb83391522 0x1fb417b896d134d 0x153434a8a5f02c6)))) (q (q (q (w 0x1a844f98573151a 0x1a7419986910892 0xce43cb8697150a 0x1a8434b858114da) (w 0x25b62a5868e8673 0x27ce1f78a250d29 0x1a5c35083390f2e 0x1a664b686988673)) (q (w 0x130e26181ef09fd 0x44a510c1b10b49 0x20fc2894a258356 0x1a5450c8688907f) (w 0x24b250cc5510aa6 0xce43cb816f07fe 0x1a6c1ff8a1894db 0x10e250cc16f09aa))) (q (q (w 0xffc50c8a7b8632 0x25ec3cb833902de 0x29b42b6851d0d4a 0x1e5c19c816f07fe) (w 0x259e35289670b7a 0x25ee11d89bb0d11 0xffc4b387d50d3d 0x259e3cb833902de)) (q (w 0x10443cb83ff0869 0x259e4b3833902de 0x14ac50cc92d0ad9 0x1e5c19c816f07fe) (w 0x5fc249433992ce 0x259e1d083c28f2f 0x224229cc5390ae1 0x168a536c2f10a6a))))))) (q (q (q (q (q (q (w 0x286c17a4a85897a 0x2a36191856c9437 0x2a4e17a84bb1191 0x2a561788301147d) (w 0x256240ec51f1039 0x173a54bc2a70546 0xb420ebc1d703b6 0xd3447c41db84ca)) (q (w 0xea406783d69533 0x2a760f989589537 0x46a54fc3a907ad 0x8741084aa180a6) (w 0x2a96243856c9547 0x2582553c3b10759 0x2982554c0ab0146 0x9a42b74a6185e6))) (q (q (w 0x4c42514aab8912 0x147429589e6955b 0x2abe17984c693cf 0x2912558c3a10789) (w 0x1e542de4a458eee 0x2ad606581189567 0x14042a68a950d29 0x259e2a68966952b)) (q (w 0x1a6a55bc4170b25 0x1a742bc84db14d6 0x1a9419c869309ae 0x5bc1ff843894d7) (w 0x1a4454887fb14d6 0x1a6c3d183390d26 0x135c34e857909b6 0x29ae35283390d26)))) (q (q (q (w 0x289a549c7ed1525 0x27ce34b86a113e6 0x1a843f68a9514c5 0x2a443fd89f30866) (w 0x29ac19c86930d22 0x289e2cc856c93e7 0x136c22289e71371 0x1a441ef83ed09ae)) (q (w 0x29ac54883390d26 0x23c24f3c9f302de 0x15c44dc851512f6 0x5bc5358a910a56) (w 0x111434d89e713e6 0x1a742c2869109b6 0x1a5c19c869309ae 0x1a7434d85850f46))) (q (q (w 0xce434984d709b6 0xce434984d10d2e 0x1e8e54b82d08673 0x1a824bdc5370b49) (w 0xef417a468f8d1e 0x27ce07c868293cf 0x10e421b83ff0fd9 0x29ae29985a294c7)) (q (w 0x264c34d89110b41 0xdcc20e86930a6a 0xe540b786a10d22 0x5bc34786949223) (w 0x16b41ef83ff07de 0x1a6c21c85bf0d46 0xce42e0869f099e 0x1a943488a628d1f))))) (q (q (q (q (w 0xe845144a958d1e 0x2a7255dc3331573 0x14cc2cc84ff03da 0x1a5455d86a11372) (w 0x10743f683ed064e 0x1a7422284370822 0x1a3434f84cf099a 0x2a5435185c70b8a)) (q (w 0xce434786a50d22 0x111621c86970d26 0x13cc1fc89870ad9 0x16fc34f86a306e6) (w 0x1a3e19c86910b82 0x1a7234cc6990d41 0x18ec07c86990b2e 0x169c1d082a90d16))) (q (q (w 0x228c1f783530d2a 0x17142e486a30d1a 0xb640b7869f0d42 0x1a441ef83210ede) (w 0x1a3c35283390b56 0x5bc2958a8c8d33 0x1a4c34c8434930f 0x129a54ac4450d2e)) (q (w 0x16ac26a8447132e 0x28d434b86a10742 0x126c1d082d30342 0x15cc34a85990b3a) (w 0x1fb41918a5d0ada 0x261c3508a950822 0x244434f85c90d1a 0x1a3c35285ab0d22)))) (q (q (q (w 0x1a4c19c84450d32 0x107421a449b8d2e 0x171434f891186e6 0x1a9434c849b0d46) (w 0x1a4434984450d1e 0x1a7a222c6970672 0x11142e0849b89a2 0x1fa2347c3390d4a)) (q (w 0x1a661ff88a30fda 0x1fa634784450d22 0x1fa435185c50935 0x11143f384450672) (w 0x228a19cc6910d1e 0x9cc2b94445870e 0x1a3e0d685a28937 0x15c416883bd1515))) (q (q (w 0x14fe1dc853e8fd3 0x8a42b749878ade 0x9140658212932f 0x31408e4a358482) (w 0x14a429384b2952b 0x2aee23a84ec953b 0x1ae255ec57b0d65 0x3ec32e4abf8b0a)) (q (w 0x2b0e1f883da9583 0x12ca562c2570d7d 0x2b02563c4810906 0x15e44504ac181fa) (w 0x2b260e982c69143 0x2b2e211841f05e9 0x2b36008800d0cb9 0x2582567c41d0b4d)))))) (q (q (q (q (q (w 0x1c56649618752 0xee41d88512959b 0x2b4e1d883aa95a3 0x2b5618d802910b5) (w 0x101a505c3b11415 0xe3421b4ad79236 0x2b6e13882d495b3 0x281a56ec26d05a1)) (q (w 0xaec2de4a0783d6 0x2b8615082d095bf 0x24c04a817d063d 0xa941508acc863f) (w 0x44404f811295c7 0x614195895e95cb 0x6b42d34ae78132 0x15345584ae98352))) (q (q (w 0x2bae26a86b89563 0x17da576c0f90cfd 0x1032577c6bb0702 0x9c45664af18666) (w 0x64c24f4af384da 0x2bde0a581ba95eb 0x1e2a53aca750ad9 0x7742764af984ae)) (q (w 0x2bf612682c495f7 0x2bfe14a85bb0b5e 0xf6a119c24d0465 0x29409b4b01954e) (w 0x144c10f82109607 0x10fc22f4b058a36 0x2c2618d830e960f 0x4ea585c3dd07ae)))) (q (q (q (w 0x16ec11941d983b2 0x7744f742338b6e 0x2c3e0af8244961b 0x2c462dd85af13d5) (w 0x22962db85bb1149 0x251a57fc12315fd 0x49c46a4947824a 0x744093893291ab)) (q (w 0x91412d82129267 0x5ec1684b13848e 0x46258bc1fd162b 0x33430b4b19819a) (w 0xc1417a4b1b8c4e 0x5d41098242963b 0x2c7e5378871028a 0x17e2590c1d30fa1))) (q (q (w 0x74c4f54b2383aa 0x2c9e0a8845c964b 0x2a2a594c0690375 0x64c1434a8b8b3a) (w 0xf5c0128b089657 0x8c5374b0987ba 0x32c3e54b2d963e 0x2c06c4b2f81a2)) (q (w 0x2cbc08f4b318006 0x2cd62d787d09667 0x2c0a59bc3e3124d 0x2ce6122824101a2) (w 0x22b60a181731159 0x9040688871028a 0xa641434b3b8486 0x2c42100c2b90402))))) (q (q (q (q (w 0x107c3fd4299824e 0x19c259ec4391623 0x10e259fc0c10186 0x3c405b8b418ff6) (w 0x10da05bcb3f0df6 0xfec4ad87fb0846 0x285205bc6fb016e 0x1d0405b8649024a)) (q (w 0x16bc14c86290fd6 0x10ac37d88b30b76 0x1cc59f811c816f 0x24e405f88a4942b) (w 0x22cc05b8605142a 0x134449f40b78856 0x2de45980b703a6 0x2dc452c0590dc5))) (q (q (w 0x27c08c40b78856 0x54426d89349687 0x46205bc8b3016e 0x32c1218b458152) (w 0x2d26013811c968f 0x2ce45a3867100f6 0x1bec45980b70d66 0x1a643f340b78856)) (q (w 0x344065890a8d33 0x22ee09288ba9217 0x2a405b81b513e9 0x10ac3f887f50232) (w 0x22cc485811d00f6 0x1cf428f874093eb 0x22cc26d89f49697 0x24bc45d864893eb)))) (q (q (q (w 0x46403d87f501f6 0x1fc645987f1023a 0x1fc459f82991271 0x2dc124842b03a2) (w 0xa6601589f50ffe 0xd6418fc31f06f1 0x10dc13e88a3069a 0x1cc1c68a150872)) (q (w 0x1bec45982990c0a 0x1644fa80b70856 0x10d42228436816f 0x172c25a85d284fb) (w 0xbc05880af09d6 0xcc06f80dd0706 0x216c1bc402f8b5e 0xc45183ff0676))) (q (q (w 0x26e2019c8b300ee 0x238a057c52b1302 0xdec3fd84ed077a 0xf8c39f827d0872) (w 0x10ac37d85af07be 0x19bc39a802f1166 0x1dc4f280430df2 0x48421588b3016e)) (q (w 0xef42b8402f83aa 0x10e2058c7fb088a 0x9f426d80b10066 0x95c45240339166) (w 0xbc12480330e7e 0xbe05b842b0df6 0x75449785af128d 0xce45984d1127e)))))))) (q (q (q (q (q (q (q (w 0x99439f83e30061 0xcc37189030856 0xbc0b5811d1662 0x24fc0da80810242) (w 0x1dc4f280db09a2 0xbe21588b3016e 0xbc302838d063d 0x36c08d80530096)) (q (w 0x22cc05b80770856 0xc618d885a805f 0x24bc33f84d70e71 0x1fac3a0811b01ee) (w 0x18a445986fb00ee 0xbe05b842b005e 0x1924019c0fd0235 0x22cc05b8077005e))) (q (q (w 0x137c49b402f8856 0x21e2017c8b3005e 0x141a058c24d0b76 0x2a8c2d140b7887e) (w 0xfa44dc40dd8976 0x144c05680dd05c6 0x376568852b0a2a 0x37406fc7b70ae1)) (q (w 0x14ac28a8513015a 0x17241c08afa81bb 0xc7e17d83648533 0x26fa19dc38109d9) (w 0x2fc11b438395a2 0x172e2e48760896b 0x145428980ad01bd 0xd9a1c1c38301bf)))) (q (q (q (w 0x1c2f247f185f6 0x77c00347f5801a 0x77c4c6485b83c6 0x68c0cd48a583c6) (w 0x3400387de9177 0xae4497c01111c7 0x9c41318937959a 0x1c33849bf84da)) (q (w 0xae43ef49e5801a 0x285603c811c93eb 0x27d432e4afb8186 0x1b3415c86b293eb) (w 0x263e15e898e967f 0x263c22082bb0d11 0x13740b34b4d84c6 0x16d420641678392))) (q (q (w 0xccc5754b4f8b76 0x1ae446b86ba96a3 0x18f436084d909a6 0xa942da85b10882) (w 0xb4c5a68263054e 0x1b4c1998b4e8883 0x46420b80f709b2 0x304330863f0d92)) (q (w 0x1d422089f50572 0x2cfc57d816700fa 0x98c15281a3169a 0x11064df82d304e2) (w 0xaec57981df0d11 0x11043d582630572 0x19861d983ac8883 0x22823d5c38111e5))))) (q (q (q (q (w 0x14f246bc29f082e 0x26fe2d385a3077a 0x1f7259fc5b11141 0x16c447b4b4d8022) (w 0x345a64b4f8b72 0x16c43d54b4d800e 0x145442f87a48f57 0x2d5603c87dc96a7)) (q (w 0x1b8a5abc0230239 0x1e40a04b598666 0x2a41234b5b80ea 0x2d5603a8b5496bb) (w 0x2d7e08c811d0156 0x1b823c7c78f0d85 0x2ad25b0c6e30742 0x1b825b1c2470152))) (q (q (w 0x1b9a5b2c6e505f6 0x146c3754b6789b2 0xecc1d54b69873e 0x232e465853c96d7) (w 0x2db6370881b0dc5 0x2d72510ca210b41 0x2bec08e87dd038e 0x31415d868d13ae)) (q (w 0x110436182b90d52 0xae435480c50232 0x2d3a220c4410d86 0x1e408f4b4f8a3e) (w 0x3043e7811a96df 0xadc08c80c50186 0x7225b8c441056a 0x11025b9c17b02ea)))) (q (q (q (w 0x232c29d4b758f26 0x232e54a8b748a77 0x1b4458487f10d95 0x19406285bb02be) (w 0xacc03e86c916ea 0x1b4c19982470882 0x2ac36486cd09b2 0x2dd4062807d0152)) (q (w 0x11041598b711196 0x232c03c80750fbe 0x2c223f8c4410566 0x1e7c22048cb866e) (w 0x137c18744418fe2 0xc6c054824702be 0x21ac05583dd07ae 0x11c43be47f181aa))) (q (q (w 0xf7405482470fe2 0x1fc606a886b0156 0x102a5b8c5dd0a29 0x1e3a5bac5bb0b6a) (w 0x27543f8478f8f3e 0xe041b247f181aa 0x2dde26e8b0a93ab 0x1fc606a87f10231)) (q (w 0xa0c0ae821b048d 0x66a5bcc4410f1e 0x1e3c03c81c909b2 0x50c130817b02ea) (w 0xa9447141758006 0xfb40b782d30576 0x108c0894b7b800a 0xaec47188eb0356)))))) (q (q (q (q (q (w 0x2dec16583ed02de 0xf6c1d280ff0172 0x46403c80251196 0x110458988b9023a) (w 0x96c0028003106a 0x3543f8817516f2 0x5d63f880d516ae 0x5d41328a150f1d)) (q (w 0x1aa20bac0d50fe2 0x1fc63c986c30572 0x232e03c807513e9 0x2b32589c175023a) (w 0x2c4a471c8e30572 0x7240cb89f501a6 0x9cc46588e303be 0x2c4e0ba87f104de))) (q (q (w 0x2d5e26e84df1615 0x334002811f0156 0x13744ec8b0896f3 0x2c4c0668b7900fa) (w 0x464055895093b3 0x2d265a481669627 0x2c4e46580cd1625 0x27d40ef819702cd)) (q (w 0x474066802711c6 0x9bc13989d91626 0x1a9a471c1750fe2 0x238c4c788850576) (w 0x231c357488582ea 0x17dc26e84df0d6e 0x72c0f481e70d76 0x27d40288b7302ce)))) (q (q (q (w 0x47408d80cd01a6 0x221435f87f10b62 0xae40ba82bb0d12 0x4640558b7691c7) (w 0x1e43e7807d019a 0x5d415d868911c6 0xb9c0ec47cf8572 0x173c2f4813083b3)) (q (w 0x17a607d8b188263 0x108c21b83550225 0x2dc4112827e91c7 0x46c028866116e6) (w 0x34c3db88cb0fbe 0xc643d783d3019a 0x10d43d88439073a 0x20436388850882))) (q (q (w 0x1a9c4c784df09a6 0x66a465c1750f9e 0x66e08d8b7300a2 0x232a4ecc3a91615) (w 0x9242dc85b114ae 0x1b6426e86d108ee 0x263c26986d5110a 0x22163e781750d4e)) (q (w 0x144465cb7302cd 0x46c06680d30fbe 0x17e40f38071023a 0x1f3c353898f110a) (w 0x523e7c1750fe2 0x221603c807100ea 0x21aa4fac0d316dd 0x9cc0034a5781aa))))) (q (q (q (q (w 0x1bc4354b1384de 0x1c7a58cc0d500da 0x147c30648cf919e 0xf7c2b04b6f8c22) (w 0x2dde26782dc96e7 0x1ec42144b79899a 0x168a5bec43516f7 0x16c42764b7f8a56)) (q (w 0x2e0e26a86b69703 0x131a5c2c0690bed 0x78c0a44b8786ae 0x2e2e1ef84389713) (w 0x2db24e1c51d1385 0xbc42144b6d8b76 0x2e3e48d8b8d85de 0x16425c8c27305a9))) (q (q (w 0x2e4e25585b50b62 0x2e1e2d18b870b49 0xbd25c5c37b1715 0x5e25cac391072e) (w 0x5e62b78571064e 0x169a5cbc1d311f9 0x16245084b998fda 0x13fc26784949423)) (q (w 0x2e761b984329737 0x2842462c0bf1189 0x9cc2b74b9f8742 0xe661cc82f49743) (w 0xc3a5d1c54b08b1 0x2e961d68a3f000a 0x125a470c5c111c1 0x15ac0c18ba7864e)))) (q (q (q (w 0x2eae24382f49753 0x9025d6c5c11361 0x11040784baf84ca 0x1b641f1861c9763) (w 0x1afc1f1861a9767 0x16742c986c0976b 0x2b340ef82d3051e 0x15b4139826f0a3a)) (q (w 0x16d42d883230ae6 0x2ede21c84350822 0x15b427984dd1121 0x1f4038839c89e7) (w 0xbd41de84f29773 0x1ec421c8435176e 0xacc35483df0d5a 0x13ce15c82bb0d12))) (q (q (w 0xe7224bc323092d 0xa8c5c68bb789be 0x6a40f38ae3159a 0xb4416a81e303d2) (w 0x1f3c3d88439086a 0x1a242798bb50d62 0xaec15983df0d52 0x70416a44f38572)) (q (w 0x3540ba811d048a 0x1c4269839c82eb 0x8f40e44bbb80fa 0x79c1ce4bbd85aa) (w 0x2efe0288bbd03d2 0x47408d8b2f09be 0xb525e0c1751776 0xf8c31c82650cf6))))))) (q (q (q (q (q (q (w 0x34426f8bbf0c2e 0x10e408e811b0196 0x18e25dfc3df0f62 0x2efa5e1c61707c6) (w 0xf7c3d884391776 0x7a40f38bb69777 0x13cc5e08bbb05a6 0x2ede1ef87b10872)) (q (w 0xb420cbc1971779 0x2ef612d8bbb8cf6 0x2f0a5dfc2650ae5 0x216c006881f0022) (w 0xb4416a81a9177a 0x3440ae802c9783 0x208c5c7402d80f2 0x2ad400880fb03be))) (q (q (w 0x4740ef81969047 0x1f2a0cbc075001a 0xb441181971786 0x5d45df8bc104b6) (w 0x2edc1918319064a 0xb627983df0872 0xb520bac1331671 0x2ede0f1882384c2)) (q (w 0x1b9a016c4f3005a 0x1f3c26c8b6d96da 0x32c5b14bc18dca 0x1fe426e8bc096c7) (w 0x2f061ef843906f6 0x1ec421a832313cd 0x2d7c1eb49e78872 0x279c2b94b5f81aa)))) (q (q (q (w 0xf8c3768bc38ae2 0x187c5e08b5f0dc2 0xacc1ef802d0dba 0x84a016c4f30576) (w 0x2d7e10f850f015a 0x105c14e8b3f0dcd 0x1b8c37784d90dd2 0xacc109852b09a6)) (q (w 0xbcc1ce4b3f843e 0xccc3ad4bc185e2 0x2f1e10f8240978b 0x7225e4c86b0f95) (w 0xf5a5e5c15703c6 0xb7428d4bcd8156 0x77c15382ce979f 0x107426385a897a3))) (q (q (w 0x3543d74bd385e6 0x2efc35183e30d2a 0x1ec421c82f50646 0x186434883df1522) (w 0x16c4279802d0f1e 0xc9401f402d8576 0x21840f181e709e7 0x27c5aa4bd585aa)) (q (w 0x31408e8bb10232 0x2f5421a4bd78fe2 0x110457d8bd70872 0xbd4192843897ab) (w 0x1a2454887b11012 0xf7c5ea878f0d22 0xae415d82b30b62 0x256c3ea402d805a))))) (q (q (q (q (w 0x9d41684bd585de 0x34008866497af 0x2f66139826f1626 0x2f6e1e9831d0ae5) (w 0x2f762dd85b50b2d 0x2f7e0f981ed1599 0x2f860f581f11599 0x2f8e21b83e70ff5)) (q (w 0x7f25f2c8eb0871 0x19725f3c373172a 0x11225f4c0c10186 0xb942ee444985ca) (w 0xbe1e0802e8bbb 0x282a27dc1ad09f5 0xef45454a0b879a 0x198605586609517))) (q (q (w 0x2bca597c0d5165d 0xb8454c4af384c6 0x2fa60628be89533 0x130a4f7c5c313dd) (w 0x170447944c38726 0x2636008898c91e7 0x2072100c57d0401 0x1704450481d8b7e)) (q (w 0x2ac62158ab09143 0x206a5f5c0c30ef1 0x15ec4c8481b885a 0x29761908a5c9323) (w 0x2cca4b6c42d12d9 0x161c57a4b338f42 0x2e5e2e28b9695eb 0x24ea1f9c3f317b5)))) (q (q (q (w 0x14538493b8afa 0x2c362e48b0c94e3 0x2462592c2b51649 0x16fc4a749198006) (w 0x2f6e2e18592929f 0x12ca5f6c5c109d9 0x10ac20744b3889e 0x2fbe2158408881f)) (q (w 0x2a72563c44d158d 0xadc0dc444f889e 0x27ae15a89ea953b 0x235a5f8c2b312ed) (w 0xadc3c548d78b92 0x2fce2c48ade8f17 0x26322adc5c50ab5 0x17044e2498d8292))) (q (q (w 0x259e2158966938b 0x253a592c5c91649 0x10b44e0494f8aee 0x2fc62e18bf09383) (w 0x2ae2583c54b160d 0x17243c5442b8856 0xd0602983408f17 0x150642f85410a29)) (q (w 0x29ba519c0211465 0xa7c5ed4ab982ba 0x207420c84b297eb 0x1066151863d0d82) (w 0x1ada5fbc4171039 0x1a242dd84dd063e 0x1f3c35882b90576 0x1943e681c505aa)))))) (q (q (q (q (q (w 0x1fc415c82bb0d12 0x72c41b859097f3 0x14ac36088f30956 0x145428e89270d7e) (w 0x177423586b70d72 0x134c35d84dd09b2 0x1a2401685b50b62 0x46c05182b90576)) (q (w 0x20de5fc87f1023a 0x1aac14782a10831 0x1b0220cc2150cb6 0x8942b085a30a3e) (w 0x120c20c82d10492 0xb42dc85b10902 0x106625482b90fe2 0x9c26c88bb0391))) (q (q (w 0x11043e780d91662 0x46c05182d505a6 0x1b0245dc7f1023a 0x23cc137856f0a6e) (w 0x136420c86b90d7e 0x24dc27588370d7a 0x13b423a81df03c6 0x134c35d88bb0396)) (q (w 0x1fc415d868917f2 0x66a20cc5b10572 0xc4e5419b89b2 0x2bba5fcc11f106f) (w 0x1abc45d81e703d2 0xaec34487f109be 0x1aea45dc4190572 0x1c42fb838109a6)))) (q (q (q (w 0x1a2420c88bb0f9a 0x10e215cc2b90576 0x6c427f8b9b064e 0x98413284d312b2) (w 0xaec16a82d3123e 0x1a8a20cc37b0572 0x16c412482650ac6 0xa8c16747cd8b72)) (q (w 0x228c2e648bb84b6 0x3c00987dc95df 0x2ff6269878e97f7 0x82a5ffc29d1039) (w 0x10645fe420b8196 0x30061a5833e8833 0x1f436f896d0dc5 0x8741214c03823e))) (q (q (w 0x98412d8958980b 0xb5416982a5180f 0x227c2148a549813 0x984132800f152e) (w 0xb4c062895310d2 0x3024548811d05aa 0xae415d85b109a6 0x14438486997fa)) (q (w 0xb545fe4c098426 0x1f3c18f86949817 0x134434d86931816 0x21a403284cf09a6) (w 0x106620c82bb0b76 0x912434c30f07b5 0x3ec55a4c0b8042 0x303e0af8178981b))))) (q (q (q (w 0x2752608c0ab0a35 0x52409949d585f6 0x99416a4c13801a 0x47260bc2b9182b) (w 0x300c3754c19838e 0x2d565aa820f0152 0x2f72601cc0f0489 0x3dc37586e30742)) (q (w 0x71c11c811f0a2a 0x136437385dd0572 0x1fe43c787cf0dc2 0x84a11cc2b30576) (w 0x2d5408f80a9107e 0x8e4370824705f6 0x16e460187cf04be 0x106415c802d0b76))) (q (w 0x1b942ee82bb0ff2 0xacc60b878f09ba 0x1b845aa811c8473 0xb412282470f9e) (w 0x1e3c26e86e50572 0x41fc2b3182e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136127403826747570550662301185919206703114),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(21,12885680192),(22,5973205051),(23,778327),(24,1035947225669755014),(25,10537255051),(28,7822338328240803946633),(34,144296340831194577297604566225009722835010),(39,1400971),(44,1581151),(78,65289816507438526236926088),(87,9335174031210750689494),(88,37782437037095381020942361),(89,1745107),(91,36876591452328371157786674),(100,100616656593031),(110,9335174031210683580598),(111,9187577560622266253494),(132,121508719665298),(150,2170465435547780508135207559380998),(152,282281160255261575416230772770),(153,873790146729820294),(154,873792345753075846),(155,873796743799586950),(156,124804368777350),(157,14905419600110310195234),(158,873791246241448070),(159,873793445264703622),(160,873797843311214726),(164,107214464712872),(170,10847144912192706764806),(172,544997684566941737),(177,574474002033400409435051335854),(178,69520355895311878990446726),(179,55012618834602977764950150),(180,1204366),(183,133604085973038),(186,7158165463545855164550),(188,9187577558973266985127),(198,2028466290842674116885172300431366),(202,38690238436167345779466269),(203,7121267470151487651979),(204,95669055742090),(205,833262149875081358),(206,128654538793098),(207,918844286824349742),(211,139104596893867),(217,8744747586222053105812),(235,123616834470152191827386402),(236,153824246902122092289668271055942659096593),(237,136902151209143),(252,7084382987553988771984),(256,562982392705753130),(258,16616688732438838669006218255830958086),(261,101167352160403),(264,100067639189650),(265,133052988022930),(280,35667554709024130099240998),(281,3505174138220519301142),(284,9187577523783525195835),(298,11693407061300033432589942695273096705749320957986),(317,1116998273120780461),(318,136903963304130),(320,1116994424628682904),(332,508963937799643153),(348,12214329403),(364,1139543211440218306),(366,15705358563),(371,14942313105852063088706),(382,16617195862012337906097615703833329682),(387,7933054826979652026503),(390,963883583378350214),(391,1035941177416278150),(392,14765686987),(393,1035945575865442438),(399,3800452665383265624078),(408,37782879889577884168896591),(410,1099011915513651410),(411,1040449725516931207),(412,95663820357678),(413,4722875446807444717585),(414,128656686547147),(415,113263389532298),(416,128656552321179),(417,4169243409676329164814),(419,549497984988717133),(436,7084297404314104045593),(437,13893197962),(438,972895731106586831),(440,9150454358654328406168),(441,132505379938498),(442,9150449853405299318936),(449,1121530463943147702),(460,8892285521561663324305),(467,995411529817456834),(469,117661972979858),(470,133055135768722),(488,118761685950614),(500,1121515618656944322),(505,1121514518809747640),(506,968384431072116872),(510,1121515617918664857),(514,136902151110809),(519,4501415429385480650778),(524,132502962823227),(533,517964540790104138),(544,12416393279),(546,1121515618254315714),(547,16242229475),(548,16242262243),(551,2535600817311215543840439949131810),(563,3948026620171965292614),(565,106115087360146),(587,1117024664621293736),(589,1121523865061171369),(590,1040450275608510665),(601,2535581007851665260734022372622370),(602,35666521691353802938302489),(604,134156726853683),(609,1085495067303846033),(612,1135037413930541228),(613,1135039063399211180),(633,941344690761965702),(637,130307833077937),(644,36876591452328369479704631),(668,1121515068766748853),(669,9150688575525389566132),(671,1135041812513890484),(672,9298276039463032750258),(685,58335135439958580807794768),(715,36876185524866361928048666),(741,1135039056150757441),(742,1121530462130938039),(743,15089887040847405711394),(744,3350817),(745,14315123789751604543522),(746,3187043),(747,11745312907),(748,3186983),(749,1035908187906162790),(750,1859759),(751,9298276039463033012434),(752,15052993570294320398402),(753,1121502422705299632),(754,1089951383434608754),(755,1080944184179867760),(756,14429692051),(757,702641815480746012),(761,136355885244595),(779,684627416971264024),(796,1116972981198831736),(811,4722911481652784619582),(812,36876591452328371157786706),(814,819735405792378934),(816,133055739748507),(817,1067477914444718154),(818,1053922586415644778),(819,10335953035),(820,927821796849270862),(822,4722911480553876881456),(824,80273610948698),(826,562985691509096496),(828,544971292731129894),(829,869298644213702831),(831,4612167936026263920666),(833,4243165518152532975642),(835,1135006073687965820),(839,1139544858761240749),(844,139104932716738),(888,927821796849270879),(907,136355885326525),(948,864786795631353905),(949,64878166204483),(950,64878166204451),(951,121510599205058),(952,69521167687175055829696706),(953,38688024583651682209234961),(954,38689795484596856347164689),(955,977399330331181209),(956,10067517575),(957,4722897959308828852283),(958,8486326530506415587462),(959,73451098852548546215190672),(960,55617340012309531570528354),(961,100615380738099),(962,106115490046121),(963,3800308532600855978026),(964,941349637490352232),(965,508942495779250208),(966,8855139778499468304443),(967,12886327359),(968,1917051),(969,12214345791),(970,136354878636151),(971,1080992019110232241),(972,136353804632183),(973,136354878374007),(974,3947882487389555646478),(975,11677474879),(976,118209782169742),(977,9334921797191863697454),(978,1135043461982617785),(979,4169256927072885227558),(980,563016481123033141),(981,37783101309046415134425105),(982,109962371203209),(983,118211527385238),(984,1769677),(985,38690090871220856651710520),(986,4612231016111619637304),(987,101717040849042),(988,38690238206454625577926688),(989,1139547611231568050),(990,8523265060698026549423),(991,1121502420356202632),(992,13960290457),(993,16175005903),(994,14429659278),(995,14429667481),(996,84672663699510),(997,963850593868234838),(998,477900774735605977203761209390),(999,14429921343),(1000,4722659249834732945440),(1001,132504104665257),(1002,16175005897),(1003,16912441402),(1004,138552827412575),(1005,1134987379708313724),(1006,864771402066083904),(1007,80273610948666),(1008,86322065752122),(1009,1135013221318951068),(1010,2028448957264014187371642338213922),(1011,139102718124226),(1012,76171514204262965718819000),(1013,139102114037913),(1014,139103053611202),(1015,139102986444973),(1016,12886392895),(1017,1139528363737342043),(1018,8929034874177625145458),(1019,6825826766117115576342),(1020,105558351282222),(1021,116562259992770),(1022,954878032853188672),(1023,117659958763574),(1024,1135043459901522039),(1025,1139544860908986573),(1026,136353267253343),(1027,1117005969500332110),(1028,106115154256008),(1029,106115489980589),(1030,139101174358189),(1031,9150548936445525671993),(1032,1040432131183337622),(1033,1121496924475826326),(1034,84120961663034),(1035,13892796555),(1036,819739253143093302),(1037,3948067152569081397327),(1038,563016481593065532),(1039,963869287847886934),(1040,1139544862318362829),(1041,106115154444457),(1042,136353804116026),(1043,119309226680439),(1044,10336018579),(1045,1139547611231617208),(1046,1139547611231355033),(1047,864771402401169472),(1048,78624410157102),(1049,113261912252470),(1050,14430003350),(1051,10470252679),(1052,1139547611231699122),(1053,136352327803005),(1054,9335174030109896622264),(1055,9187271273511305863227),(1056,1117010363989803073),(1057,1135022013384884302),(1058,1139543211708653646),(1059,1139547611231748312),(1060,136352327802993),(1061,133605831188693),(1062,7822320312739762667584),(1063,136902151168153),(1064,75264118741673954950840514),(1065,132504104698029),(1066,139104395731117),(1067,1135039057694302232),(1068,1089997560506671187),(1069,869293696008708231),(1070,1134992872366907451),(1071,133605831123122),(1072,8154433764214355206280),(1073,1035913683047817277),(1074,1089956879381569597),(1075,12952510513),(1076,69521204589668203077222534),(1077,7932924192900087103622),(1078,121508115734677),(1079,972895731307430035),(1080,1035923583082487942),(1081,133055269232743),(1082,38690238458686994794610744),(1083,35666521691354353029660697),(1084,4611978786491785805853),(1085,4746613722466715639444347703123994),(1086,14497259677),(1087,38690090871222504845148185),(1088,36876480528639309231087642),(1089,4612235519711515525162),(1090,96217066496016),(1091,118761685803158),(1092,1035927975893524519),(1093,38690238463189494776291420),(1094,1135011022362738844),(1095,106115221561517),(1096,9187577558973267247304),(1097,1103501219409232066),(1098,38690238463185095320100893),(1099,3947882487389488463886),(1100,12953518253),(1101,113259898986520),(1102,133603012305043),(1103,136353804820632),(1104,563012083009683516),(1105,136903761952962),(1106,58640023505268317957251218),(1107,604188189162971132675796426774),(1108,1116976274834137143),(1109,4501523526773063106602),(1110,76169447907695388718850204),(1111,1116988373153439787),(1112,35667111987164711735386134),(1113,14362984543),(1114,3800308532600788828174),(1115,38690238463189493366611997),(1116,13892763783),(1117,1139516820879220912),(1118,4169243409676597600270),(1119,3800457151388492054542),(1120,1117027414004408500),(1121,3800308532600855977998),(1122,292188609098676389906676637721),(1123,38690090848697359345778705),(1124,9335169527061367455956),(1125,55919534564749182701256838),(1126,9039481123398356762680),(1127,9298248997517256466510),(1128,824256598411174023),(1129,8006823787225169404044),(1130,4169392038360845066257),(1131,4612194984015260295197),(1132,1080959577744744497),(1133,38690090871215907775381529),(1134,1080943079768596527),(1135,4464621029226829250616),(1136,563012083009781840),(1137,112712559599764),(1138,9150449786876590481433),(1139,16443474133),(1140,968389382498779286),(1141,119311441690818),(1142,6825826766117115674646),(1143,968386083359834262),(1144,118211393167510),(1145,563012083009585200),(1146,7084252354570109820987),(1147,38690090871222506590363704),(1148,995414828352340162),(1149,136903694032953),(1150,4722911480554212614192),(1151,1121515066820534441),(1152,136903694622889),(1153,8855306451275415355536),(1154,9039481125597648486460),(1155,113813011087505),(1156,13893132383),(1157,963870935705796703),(1158,1035929630799093894),(1159,1035928531287302278),(1160,1139543211373109442),(1161,995414279334830278),(1162,995411530153058498),(1163,118761685926095),(1164,62871522186868501603516555),(1165,1802441),(1166,139104060407869),(1167,12953493680),(1168,1080970025589129360),(1169,9335169527061367455961),(1170,4722915973707069898807),(1171,544999334170386520),(1172,977398780709625990),(1173,1139547611231781084),(1174,15638134985),(1175,98967590600762),(1176,963856087936098331),(1177,3505174138770073788433),(1178,126458199326815),(1179,819754099772031039),(1180,117657945497624),(1181,4722929492202801815581),(1182,37783101309055213106634781),(1183,131955757547615),(1184,4353697344013394558998),(1185,13892763787),(1186,4612194984015730270287),(1187,4722659249284238778385),(1188,1121530462063894697),(1189,136905573990569),(1190,14765629585),(1191,563016481593081918),(1192,136903627784342),(1193,968369587530227758),(1194,6973414231155411451936),(1195,4501537040869876047934),(1196,810743601982406702),(1197,119310703411353),(1198,4501487493027436552234),(1199,62871522110316104501043340),(1200,8966158069548157419667),(1201,1121530463808848081),(1202,3948026620171965292558),(1203,517963990832963654),(1204,4612235522459421909054),(1205,5571448186699267104838),(1206,4243215057748501389391),(1207,869295345343209638),(1208,1035925232752582790),(1209,139101174431901),(1210,35667112131297494145032214),(1211,4722929497700561305659),(1212,544997684231815238),(1213,1139547609687883957),(1214,113809789468811),(1215,4722929497700561543230),(1216,139104597410005),(1217,15906504909),(1218,1121529913046130869),(1219,76171514204269013099806900),(1220,101716839293074),(1221,1022381993579307078),(1222,98968060395688),(1223,11677458487),(1224,4612095880082298912797),(1225,1121530463808970968),(1226,118761685926023),(1227,1121523863249158325),(1228,139104530301141),(1229,6825871803763126566944),(1230,128106058088617),(1231,4353900032388126924879),(1232,69521204589670402503540930),(1233,35667554911710855496917071),(1234,9187577558973267239112),(1235,136903963369680),(1236,4722897966455855759419),(1237,9187564034979104710865),(1238,8486331036855090659496),(1239,75264487744112722557165768),(1240,38690238463189494776291388),(1241,15906570445),(1242,1035923583082487945),(1243,1121529914053157077),(1244,1099011914909532372),(1245,4722915978655341985847),(1246,3468402267055859392541),(1247,9335169527061367193780),(1248,4722897966455654572094),(1249,133602609111123),(1250,563012082808250445),(1251,9187559539076595622088),(1252,1745104),(1253,85772309971079),(1254,1139544861982654658),(1255,65289927052778482837356623),(1256,1040450275608510671),(1257,4612235522460697215038),(1258,34155954856778657383456782),(1259,1228939),(1260,73450730012249808406995078),(1261,1728659),(1262,4464404833902377803801),(1263,36876185524866912287866959),(1264,10470211730),(1265,977399330800631954),(1266,810742502202163290),(1267,134705812537538),(1268,127005270868014),(1269,4722659247085215547417),(1270,9335151511563212128460),(1271,562985691509030944),(1272,8486331036855090684078),(1273,4243165518152532975645),(1274,118209245298823),(1275,1035943925054292115),(1276,127005270589486),(1277,76473561182725833756418252),(1278,113261375381550),(1279,119311374598343),(1280,1103448436743397464),(1281,9187573055923462799573),(1282,120956816359563),(1283,106114483200145),(1284,16175038671),(1285,14564352151),(1286,8117522241875204046988),(1287,13758603409),(1288,3468402267056396263453),(1289,38690238463185095320150045),(1290,11745280135),(1291,4722915985252411957310),(1292,136905573990601),(1293,626472924366164548418442690754),(1294,136903694680181),(1295,16711909589),(1296,139104597278893),(1297,8929260076152112210094),(1298,8117414166480538542228),(1299,9335174027911947329752),(1300,4243174525901812154442),(1301,544757697290793402271456731276),(1302,66498742345067553988214924),(1303,118211594076231),(1304,8855306450725659418768),(1305,118211594018951),(1306,1089972277175812262),(1307,63775338472162517446254671),(1308,118761685926041),(1309,7785075489943191248970),(1310,139101174366365),(1311,1089989871509602502),(1312,7785075489943191248922),(1313,132504104698001),(1314,968386083359834265),(1315,824258249557745814),(1316,1139544311555875029),(1317,1139544311555596466),(1318,1139544311555612853),(1319,6825871803763126665248),(1320,1040450275608019079),(1321,828762947153215635),(1322,132505916833986),(1323,968374534997622918),(1324,132505916858562),(1325,8929197027406663786697),(1326,133055337078985),(1327,1089998117913944265),(1328,9335169527061703000269),(1329,139104932724930),(1330,5719040136093387677746),(1331,132504104665233),(1332,127008090284167),(1333,1139544312226742453),(1334,9335174029561080512725),(1335,1089971726278901906),(1336,133056410607751),(1337,1040450275608289415),(1338,9298280542513307295960),(1339,76171514204273961841959128),(1340,9298280542513911234761),(1341,14497161415),(1342,1121523865061171353),(1343,1139547610493149365),(1344,616564265785070719723181228206),(1345,16242270435),(1346,1139544861915447469),(1347,76171514204260216671445193),(1348,9298280542512233455817),(1349,134706416558269),(1350,1121530462131069129),(1351,1121523865061089449),(1352,117109666349102),(1353,76473708765686171906408642),(1354,12282175630),(1355,9334921799940642766894),(1356,121510599155912),(1357,1094493471136735379),(1358,292760367212609550),(1359,1094493471136465043),(1360,13624262795),(1361,103916064104594),(1362,1121530463137759433),(1363,133055471313042),(1364,1040449725315375251),(1365,1121530463137489065),(1366,106994436554917855330123818),(1367,1080994218402029740),(1368,517963990832963606),(1369,74961887282221612415041598),(1370,12282183827),(1371,38690238463189493299511325),(1372,8929048386624566739079),(1373,1049409089505460272),(1374,100063947743286),(1375,1053942376617959478),(1376,819741454247182390),(1377,118210788794518),(1378,9150404751430072582169),(1379,2535600816102142132265419658395682),(1380,38689795484596856615723040),(1381,121509458231453),(1382,819754099772031030),(1383,139104060350652),(1384,133605831155925),(1385,119311374639250),(1386,1035947225669755031),(1387,9150575971789333758104),(1388,14765645969),(1389,106114684625049),(1390,106115490029721),(1391,4722915986901679169583),(1392,106115221594269),(1393,7121294492848293650486),(1394,990895282651816076),(1395,8597119583838369095820),(1396,139102986313901),(1397,127005807689782),(1398,4612167953619255418909),(1399,9187577539179641839799),(1400,36876185524866912287842330),(1401,869296444452053046),(1402,486447590205251631),(1403,752135225852944398),(1404,316949224232357621628863250457),(1405,11745304711),(1406,38688024583653881769361433),(1407,3505174140419878133785),(1408,8929192521607073153170),(1409,873796744135131270),(1410,1094498968359321746),(1411,517972787932479526),(1412,8486470663288824971407),(1413,8486470663288824971398),(1414,4612194960923368357905),(1415,1040432681274695830),(1416,995410430507106461),(1417,1121502422503882887),(1418,106115489996969),(1419,72542670466864250772357264),(1420,968374534997680271),(1421,5608490317826732245016),(1422,8523364152535621886146),(1423,73148498413213370851410054),(1424,38689795484595757036986400),(1425,648580472641036335),(1426,4169256924873861890073),(1427,4353900032386247614511),(1428,2914864813214439620625),(1429,36876185380734129878220847),(1430,73148498413213370851410063),(1431,100615448510550),(1432,963870386017198219),(1433,824243403734728790),(1434,3505174140969902538784),(1435,4464634545523806363673),(1436,873799495061913738),(1437,623991300155731475127288053916),(1438,995414278797803677),(1439,5050926639963559835988357913468957),(1440,118761484574914),(1441,10067550355),(1442,12013715603),(1443,12349530259),(1444,55012618834602977765154958),(1445,1135040155125456986),(1446,864790096045736000),(1447,37783396492999085888364600),(1448,8523215467219075555382),(1449,9298276039463032791218),(1450,31905184023030879308820523724328067136),(1451,968389380350853254),(1452,864749957629435968),(1453,873797845257437327),(1454,824250001677009043),(1455,16443400371),(1456,963875881091752000),(1457,12282282131),(1458,8486466149785069477952),(1459,105564861186112),(1460,8338793110309358428224),(1461,121510397894802),(1462,579420623000920990365491134527),(1463,9298248963432396005392),(1464,1099011912761753775),(1465,8006463455270622101560),(1466,414381199000592410),(1467,16175153379),(1468,1974499),(1469,1135028616629485724),(1470,138552962351260),(1471,1139547611231781052),(1472,508963937866735664),(1473,129204830912566),(1474,6715263404610951700495),(1475,9335151511563211866284),(1476,7195099482442733838508),(1477,729169),(1478,138553297805468),(1479,16913080476),(1480,136902151110825),(1481,4612208498113751015484),(1482,116562259886225),(1483,4464621031976145002543),(1484,1139540461520175292),(1485,74962293209714411527602344),(1486,1085488470972596418),(1487,34760085716187645504610333),(1488,1121530463204679849),(1489,517971138665267270),(1490,599232500218713724553526886600),(1491,1117024664621359272),(1492,131957033476281),(1493,9187528014428355788994),(1494,4612235521361185693756),(1495,1121502422369714342),(1496,972861642219094079),(1497,1116976276444995642),(1498,9150404799260976144438),(1499,106115154436265),(1500,8855378519866314449039),(1501,869295895434633391),(1502,869295345544601775),(1503,1121523865061171383),(1504,1080981022584717456),(1505,136903694762168),(1506,9298212923638247186507),(1507,1103483076057931942),(1508,6752183951195412414550),(1509,7121267467402373046414),(1510,972895727415115923),(1511,1094503367748239538),(1512,1139516820946280621),(1513,76473561182725833286451372),(1514,132504641618073),(1515,136902151209113),(1516,9187532497135450030186),(1517,4612235521359776063548),(1518,3948013104425213616154),(1519,8892199938323725557814),(1520,7121262966551994310710),(1521,990911229463224514),(1522,118211460300994),(1523,64080780052393803019288744),(1524,84122774093878),(1525,10268844167),(1526,563012082808258608),(1527,4501419935184466886730),(1528,563014830916116539),(1529,4722897959308828827695),(1530,4612235521359776063517),(1531,4612231017210325729309),(1532,85771974459527),(1533,107215269707840),(1534,16174809151),(1535,4612231017210392829981),(1536,114912791191690),(1537,75264635363083714307678358),(1538,851281496925184150),(1539,7121276478999942758446),(1540,73148498399705322359160999),(1541,828762947891355783),(1542,12282208403),(1543,75264635363083714307678375),(1544,1094498966211616915),(1545,6641602578041531416710),(1546,136902151168176),(1547,1121502421899010107),(1548,11745419414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400950,get4 s2400950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc59f80fd0c81 0xae40ae8bfb0152 0x103a59fc2b30f1e 0x1f3c370896d16d2) (w 0x1b8c1998b3f0486 0x20fc0e3811f01ee 0xae401685b50472 0x1b942ee82bb0ff2)) (q (w 0x1e3c26c86e709ba 0x1b8211cc2b3182e 0x8e405e80d512ea 0x1e3c3fc84dd0dca) (w 0xaec2dd85b9182e 0x8e615c82b3005a 0x1b9c15d8b590ff1 0x20fe159878f09b2))) (q (q (w 0x1bac1cf8a010a25 0x3dc371896d081e 0x1774376802d0b6a 0x1fe43c784dd0dca) (w 0x20fe41f82b30576 0xb42dd85b912d5 0x1e3c26e86e505f6 0x25ae15982bb0ff2)) (q (w 0x47c0e38b55048d 0xae4016883f12d6 0xacc3c784dd0dca 0xe7c2cb86e2907f) (w 0x57408f8b5701ee 0x1f3c06a8245038e 0x1364373883f0dc2 0xaec2dd85b50ff2)))) (q (q (q (w 0x165e159878f0572 0x8e420c82b30dd2 0x16e42d887b2907f 0x1e42f3496b805a) (w 0x72259fc11d13ae 0x2d5603a811b00a2 0x25d62dd85b912e9 0x34459786690bb6)) (q (w 0x2d5e15c802d017a 0xbb415387a50a25 0x1e409b898d05c6 0x2d5c1238a6f023a) (w 0x247c5b1826116aa 0x8e415c82d505a6 0x177426f84dd107e 0x2a6654c843696ab))) (q (q (w 0x1d9a105c20b0021 0xca5abc75308ee 0xb5441f4b5980ea 0x2da411e8c1896d3) (w 0x228211ec2b916aa 0x31408c4b55882e 0x10644b5869e96d3 0xaec11c823d0d46)) (q (w 0x2fee450869c92d7 0x67c48d841109aa 0x11043e7828f113e 0x25ac34d82d505a6) (w 0x106434f883f0b62 0x8e615d8239047a 0xb5416982a7180d 0x20fc15c82390d4a))))) (q (q (q (q (w 0xb5211cc2bb047a 0x8e641f82390492 0x8f611c81cb11e5 0x1a7411e838113f1) (w 0x168a11ec2bb09aa 0x92401685b9119a 0xae416882650d46 0xaec159868d0b62)) (q (w 0x6b42fa823d0d4a 0x1a3411c81a903d6 0x2bc211ec2bb0566 0x136c34b869301f2) (w 0x135448d869d0822 0x5cc31d8a3502de 0x16d454b82a312e6 0xb4415c82390b76))) (q (q (w 0x106615d82b30d1a 0x24a34bc46d0a29 0x1b434ec6670096 0xb441478bfa907f) (w 0x1a3460384190d4a 0x135415d82b90566 0x23360b98a348833 0x67c1758be7028a)) (q (w 0x104421b891b02de 0x2a4411e8c070832 0xacc34682390b62 0xaec4f482b90576) (w 0x8f60258918833f 0x1a3415c802d0f99 0x15ba016c2bb0566 0x87459d4419890a)))) (q (q (q (w 0x67c3d1c7a305a2 0x301c0f9895915c2 0x1a3415c823903da 0x1e8a3e6c2bb0566) (w 0x1e8e0a2825b15c2 0x135c23b833b0d25 0x26e42b782dd0d46 0x2a440b7891b0b3a)) (q (w 0x1a7c34d81cb0b62 0x254c0f885f502fe 0x5cc51a82d1048a 0x1a340cf87cd0f46) (w 0xaec15c82390566 0x5cc51a816f171e 0xacc346819f0f46 0x1a4e15d82b90472))) (q (q (w 0x1e8c349888f12b1 0x8e4159868d033e 0x20c2349c2bb0572 0x1a5408d806513aa) (w 0x91459c895301fa 0x25640f881730bea 0x16ec34982d10352 0x1e8c34f86910d36)) (q (w 0xacc346819f0f9a 0x17d615d82b90472 0x99435184770059 0xacc34682b90bea) (w 0x1f3434f819f0d36 0x72c5c0402d8576 0x574099419f8472 0x34400a45f59672)))))) (q (q (q (q (q (w 0x2d8a346c11d02d2 0x1a3634688850382 0x1f40e08b630cd1 0x344334407d80f2) (w 0x1f426f811d02d2 0x8e415c868d0702 0x3443ee407d805a 0x79c038811d0196)) (q (w 0x8e415c82b300fa 0xca421c407d805a 0x17ec0f280930082 0x31426f86df0702) (w 0xdec08d811d0096 0xae415980750006 0x65a0e0c02d0472 0x7040f182b9177a))) (q (q (w 0x1f611c802d00fa 0x4720cbc3a1081d 0x87c12141c180e2 0x303c120440f8ade) (w 0x1d8a346c20d0a5e 0x1b8a348c74f08ee 0x1692349c411173e 0x1f40cf46a3855a)) (q (w 0x3400885da833f 0x1e8e0f181df10b6 0x18e23e6c6e504b6 0x20c6003800d0022) (w 0x5ec0ef825b04ca 0x13645b687f8910b 0xb415d84dd0f9a 0xacc15c87cf00fa)))) (q (q (q (w 0x2d7408f42bb8472 0x70e06581c50386 0xaea3fcc07d1035 0xb411c82b9110a) (w 0x223e0658a528577 0xacc01684df0dbd 0x2c2c5af8c0e92a7 0x354121824502ba)) (q (w 0x576271802d0572 0x57437087f916cd 0xb4229895306b6 0x1b920aec2b30dc6) (w 0xb4159815d09ba 0x57615d82b30dda 0x82c2fa80090c71 0x1f2c59788348ff3))) (q (q (w 0x104421b49538012 0x3e44a983a116ea 0x1a3457085e50bd6 0x137c0a48671073a) (w 0x17d400482e905d6 0x138c15c87f90416 0x78c0ef81e70576 0x1a3611c802d02ba)) (q (w 0x2aec2b7822905a1 0x3403e81cb0b62 0x8e40f1868d03be 0x1f6016815d0576) (w 0xe7c1d085170ec5 0x3e43b3841716ea 0x194c114821d0546 0x1cfc15d8ae105a2))))) (q (q (q (q (w 0x3415c80d50e62 0x78c34681df00fa 0x1f611c802d02ba 0xb434680750239) (w 0x155c2cb407d80fa 0x113c2ca415d80fa 0x1f345dd42bb8b26 0x57415c82b309ba)) (q (w 0x67c23b8239005a 0x96c168407d80fa 0x70c06885e7001a 0x19ec0e281bf1796) (w 0xacc37481df0572 0xb4269807d0472 0xae426981c3167e 0xb603e802d0472))) (q (q (w 0x23aa03ec32b0081 0xe04479415d8846 0x6fe1c284b2833f 0x18e43ed851f0fe9) (w 0x70e003800d0022 0x1c00680110271 0xace00881328473 0x1d7215cc149001a)) (q (w 0x1cfa2cbc7610a3e 0x1ada33dc653082e 0x78c167468d89ba 0x2ed435847cd84e6) (w 0x25ae14f88a08ff3 0xcbc4eaca83094d 0x27e614788a093d3 0x14f2529c3e31561)))) (q (q (q (w 0x2a0e5c389bf155e 0x15ca548c0231815 0xcea54bc3230642 0x147c5c94aaf83aa) (w 0x2a0c0d689be9577 0x102c4e18592937f 0x2a0e4c38bbe9387 0xb5421a817d10c1)) (q (w 0x21de129887696bb 0x8e2283c5770a0d 0x15bc5d08b6784de 0x153c103850696db) (w 0x187c2558a128a0f 0x135c02c86310c5e 0x23ac211861309a2 0x1044311889b1272))) (q (q (w 0x10e2509c5b30b7e 0x2e0649c8b7587de 0x2e0431a8a130871 0x24e41f687e69427) (w 0x284c31b87ed0c46 0x245c49c4a138c46 0x284c3fd876f0766 0x2c6a509c89b0c46)) (q (w 0x185a5c0c3c101a6 0x9525c9c0cb01a2 0x4430b42558b7e 0x19925d0c007001a) (w 0x2ed6008800d000e 0x2ef600880070269 0x99413082390a81 0x3400386689797))))))) (q (q (q (q (q (q (w 0x5443574bfb8022 0xb41454c078e32 0x305e016868a9817 0x152c4d14c198672) (w 0x306e016879c9347 0x2ed205bc207016d 0x134c26689591656 0xa3c1038583005a)) (q (w 0x263441c87f5125e 0xa8c15380110472 0x904566495985a2 0x44003813312b2) (w 0xa9c0a4800d131a 0x15ba4acc2d10546 0x64c2504b2b8a56 0x161c1454c1d8b0e))) (q (q (w 0xb415e86a68517 0x22062c18880983f 0x2564610c1f31721 0x15b421885a092b3) (w 0x308c29a83729847 0x122c4e64c2389fe 0xb2c0a48c230ace 0x2564139826f054e)) (q (w 0xb4c27b84389847 0x256461185a30ad2 0x14d42cc8b9c9847 0x52425f88a30ada) (w 0x9bc1398c230982 0x1fb421d4c2592b2 0x228c612848b09f2 0x308c26084bf0292)))) (q (q (q (w 0x25664ac827304de 0x1d3a611c0690e3d 0x154c22e4c258aa6 0x64c35c4c2782a2) (w 0x12c0304c298d4e 0x8c2030c113021e 0x2594357410f805a 0x3400a42318d72)) (q (w 0x4400385da9857 0xa8c1684c2d801a 0x1fd600887f4985f 0xb0a144c02d0511) (w 0x147425c4c3183a6 0x12e62af867908b6 0x126a3d2c3b90f49 0xe842844c338912))) (q (q (w 0x153c2aa872e8a13 0x30de2018bc2986b 0x2261928089007d 0x237646e87690dd1) (w 0x1e7435c81510e95 0x172c161479d8376 0x5ec0fd4c398cea 0x17242e3875e83f7)) (q (w 0x2bd62558af49877 0x191c21186f712b5 0x79c1694c3d87e2 0xb8c17685de987f) (w 0xb43644c4185ca 0x31161dc84069887 0xdd2623c1eb05a5 0xdac1bc4375828e))))) (q (q (q (q (w 0xc0e3fd807b0606 0x302a1b5c5890819 0x3f43e54c498b12 0x11542744c4b95f6) (w 0x6e400b815488ab 0x3ec4144017836e 0x174c2ec801682ab 0x176623b8728802f)) (q (w 0x139a626c0710235 0x3f43334c4f889e 0x314e016897698a3 0xb1262ac4030ae1) (w 0xa5c2e18c57805a 0x220e2be888298b3 0x10e262dc02d0b79 0x107c5ca4c5d871a))) (q (q (w 0x318621c8c5f886a 0x26c2631ca0f12b6 0x55432349b18a3a 0x1f2c09381250c4e) (w 0x1c403c80750c06 0x1cb44d8872a82ab 0x1bdc26984d916e2 0x1b8414b85c30afa)) (q (w 0x217c1d549b18d96 0x147462a4c658a36 0x1364395843f0a0e 0x924407824d0c4e) (w 0x1ac439786e118b2 0xa22283c7290d96 0x81c0aa811b01ee 0xa5c2be86cb0d62)))) (q (q (q (w 0x1cbc37085070d96 0x191a283c9b109ba 0x49c09286271896 0x55408e811b0146) (w 0x554532811a9363 0x319e152881e9897 0x1cb2634c4d30e59 0x2e4463349d393a6)) (q (w 0x319a635c2d3123e 0x9bc2b84c678542 0xa744504c6d8a5e 0x31c6498828898df) (w 0x1cb439485c11375 0xb402c84d309ba 0x141c365857d0d62 0x31ce14e8b548a0f))) (q (q (w 0x256a63acb950871 0x2bf43134c77870e 0x46c03a8b0295fb 0x1bdc5328afb0232) (w 0x141c0ff857d005a 0x2bf436586e1052e 0xa5c2e186b1005a 0xb462586cb0dc2)) (q (w 0xa5c28381ff0afa 0x207a532c6cb0dc2 0xb440f181df0436 0x2945a24afd85a6) (w 0x2bf41508b038422 0x31c2532ca650a0e 0xa7428381ff0afa 0x141e53286cb0c8e)))))) (q (q (q (q (q (w 0x42a532c21d1605 0x16243924afd8356 0x312e47b87289607 0xb2263cc02d0ef5) (w 0x160c62d4c7b8b92 0x924416880e98fb 0x287e50f8a54905b 0x44a56bcad70869)) (q (w 0xb44404c7f8776 0x10dc1fd8b949103 0x81c6384c81886a 0x14ac2d24c838b06) (w 0x31a62e48c68990b 0x22cc39585531351 0x137426f84d90e52 0x31a435886cb005a))) (q (q (w 0x136426349a98dc2 0xb4444f82250b46 0x77c40f82a315ba 0x141c39981e903c6) (w 0x161c62d4c699352 0x227c5dc819a990f 0xa9c40f8adb09a6 0xb54169891b086e)) (q (w 0x26a42838733123e 0x81c397419b98d2 0x1ac42ee82891372 0x167414787250b12) (w 0x10943658931083a 0xb4c0cd85070e66 0x25ea0cdc9a918d2 0x78c0ef881f0546)))) (q (q (q (w 0x2ee6153881e92f7 0x25ec48f82d31722 0x66c4d485070e66 0x9cc248857492f7) (w 0xa8c153859d103e 0x15d637b87ed07fe 0xb440ef826f103d 0x25ec2ba87cd05a6)) (q (w 0x141c39989a90336 0x141e0e989ee8337 0x12ac2bac3331839 0x26a6267872c92f7) (w 0x74c33a4c698e52 0x19d411681b69913 0x1334396422d805a 0x1a5433a8c8b83a6))) (q (q (w 0x1b2c0cd87330dc2 0x13444594c8d901e 0x1e9c3968bf1191f 0x1cac0c9873302a2) (w 0x2fc60e989a88f4f 0x32343d387290cea 0x1a543588799101e 0x1b2c0cd87330dc2)) (q (w 0x93461b86268f4f 0x13fa646c6750492 0xd5c1ac8ae795ce 0x10e421b88a30806) (w 0x74439686030736 0x324637b81cb03a6 0x1bdc37087a7191a 0x1ccc0cd86950d62))))) (q (q (q (q (w 0xb414347a78d96 0xb42649c207191b 0x319c40f8c9584de 0x325e63581f303da) (w 0x1e6439885bf18a5 0x1e9c02c86cb0e66 0x326e0e7844e9933 0xb5464ec0bd0fed)) (q (w 0x6dc03281cb023a 0xb443d4c9f837a 0x274a43dc7330afa 0x15f401684cd00b2) (w 0x64c0168c9e93a7 0x5444e9872b193f 0x314c2e089a893a7 0x10e24d4c9d30e52))) (q (q (w 0x108c3fd8ca19146 0x9f44988ca3883e 0x13544d488b310f6 0x1ccc37b89d30e52) (w 0x26a60a88b2890f7 0x9f24e9c5c118a5 0x274c4598ca59946 0xa743238c970e5a)) (q (w 0x21ee39986f710f6 0x6bc301801b0121 0x5a444681d501b2 0x101416a8c69023a) (w 0x72c0328c6b05a6 0x64c01681b7037a 0x154c39484d50e56 0x1e9c3588c9910f6)))) (q (q (q (w 0x8bc0cd86950d96 0x1ccc2be802d050e 0x1ca426a872b0326 0x1ac464c887b0aa6) (w 0x66c34a86cb0f4e 0x10e421188a2845f 0xdec4794287886e 0x325c396828713a7)) (q (w 0xa7416986470396 0x1354395822f051e 0x326443d85530e52 0x66c34a86b10dee) (w 0x8be3d386cb0e66 0x1caa3d3c05918b5 0xb0a43dc72909aa 0x110c06e4c69805a))) (q (q (w 0x2ee61518bb898d7 0xbc4179884b1435 0x326629885a4992f 0xb0a653c5c718b5) (w 0x171c016872b1916 0x25c19487ec9953 0x1bdc0328439086e 0x1cb4301839b117e)) (q (w 0xb0c0e581d303a2 0x171c0168ca90326 0x295439648bf994e 0x14c40db86f703a6) (w 0x81c142872f0b4a 0x10941478151005a 0xa1645f82950c8e 0x19e245fc39b086d)))))))) (q (q (q (q (q (q (q (w 0xb0a142c151050a 0x1ca42e3802d17e2 0x1e64370880f050a 0x66c34a822f0e62) (w 0x21ea33cc6cb0d62 0x28244594285850a 0x169a43dc4250e5a 0x6cc2634a09884a)) (q (w 0xd4c4ad84070776 0x282421b891b086a 0x126437b887b09c6 0x191c1428c5b084a) (w 0x171c33c828f052a 0x1ac436586e1101e 0x1cc4117819b0d2a 0x133c39441b38f32))) (q (q (w 0x13343958c9f02a2 0x1ac43d385c50e5a 0x19e60f6872c850b 0x1b2c3cc82850e61) (w 0x6ce0d9819b0d2a 0x72c16982a91261 0x3dc08d80650376 0xa22142c289005a)) (q (w 0x109432347a7851e 0x21ee1478295190a 0x1ac4126882d0c4d 0xc8c3f6482d8dc2) (w 0x15b421a8a0994c6 0x180a5f8c52b0806 0x1bdc0938a630736 0x172439682c18582)))) (q (q (q (w 0x20b45f8862718d2 0x1b2c01686f710f6 0x1b840d98c91045e 0x2e2416c19b0d2a) (w 0xd4c57285a90a6e 0x100c1fc88e306aa 0x109414384351146 0x1bdc14782950c8e)) (q (w 0x2b963f6843490f7 0x189a5f8c40317aa 0x17243968bf10582 0x324401686f718d2) (w 0x31c2160c87b0d2a 0x189c2018435084a 0x81c43d82c1049a 0x1b2c370882d0e5e))) (q (q (w 0x6cc117819b0d62 0x20b613a8c548583 0x26e44518aa505b9 0x12f426287ed083a) (w 0x2ee440f8b7f190a 0x14ac37b826f04e6 0x31a616e89b897e3 0x321425d8bb90912)) (q (w 0xffc1fc8421139a 0x2fc44158b2b1146 0x6cc11786f70a56 0x15a421a4bf18582) (w 0x320a64fc5a518e3 0x320e39786b10552 0x112626a844908e5 0x327c3f683230632))))) (q (q (q (q (w 0x5443948c8305a2 0x298c10382850296 0xa1639786b10dee 0x52c0a884490e51) (w 0x1fb41918319021e 0xa1414782d1193e 0x1ac461a86f714c6 0xa3c440410f8e5e)) (q (w 0x9244b982d11262 0xb045f8872f021e 0x1a5435886cb0366 0x1b2c581822f0336) (w 0x66e199836a821f 0x6ce12f8269103d 0x26b2117c3930731 0x141c34a4285841a))) (q (q (w 0xe4e43985bc8583 0x168a1ccc43f1105 0x1cba441c2250442 0xb455949318a86) (w 0x2cac19387969607 0xc9c2b847979056 0x29fe53f85370926 0x2e5a5f8c4431499)) (q (w 0x325c4dc4b978952 0x325e29b8b869907 0x90264fc4dd1565 0x13a2653c21d0442) (w 0x12ec1ce4ca98ab2 0x10dc48d8c63096e 0x189c21285a70fd6 0xa3c14a82570c8e)))) (q (q (q (w 0xb437b87d10592 0x195a655cc8b0b8e 0x6cc41e4657805a 0x1bdc25f84c11146) (w 0x13345bb80ae8367 0x14ac37b8c82815f 0x320e0ab8a3496ef 0x109456b88e70b51)) (q (w 0x239e14782950c8e 0x2b5e39681d31669 0x32b601684cf1565 0x32be36585c30afa) (w 0x1b2c2e1857d1605 0x137459086949963 0x32c436582970b86 0x32be3708caf0e5a))) (q (q (w 0x137c2688ad70d29 0x1b2c14b8caf1166 0x27ba56bc7330dc2 0x324626986951922) (w 0x283c14388a318bd 0x27bc0ee8603195f 0x1cac255893b0c8e 0x1cb42e186f709b2)) (q (w 0x228c21a4cb19922 0x32c41604cb38722 0x1ccc3928c910e5a 0xb0656b86e10d96) (w 0x32b256bccb3086d 0x171c36587250b12 0xb464f4c918e62 0x1cc42e387250b12)))))) (q (q (q (q (q (w 0x32ae6558730993f 0x171c01684db1565 0x12a42ba4ab38e62 0x191c21285a7195b) (w 0x1c4c590828f052a 0x1a54655872b1566 0x171c648872d193e 0x162416086e10e62)) (q (w 0xe4a559c6cb0e4a 0x1cb45bb87290b92 0x134c2ee84dd09b2 0x1c942c4802d0727) (w 0x22ae455872e9643 0x1cac05783330326 0x13340d987130e52 0xb0408784d1099e))) (q (q (w 0x2dde36587250b12 0x298c56b83970fd9 0x172443d87d09923 0x2c8434a8b770e5a) (w 0xb0437086cb1566 0x2bc19988aa9643 0x6cc0c987130e52 0x1cb439584d1099e)) (q (w 0xe4c34a81d31916 0x1c942c48b211566 0x1b8408786cb005a 0x1a454e40af8582) (w 0x239c5cb87308367 0x1a543948b3510f6 0x22cc3f984df09b6 0x1b2c647872d0e4a)))) (q (q (q (w 0xb0605782c10dc2 0x74c34a84df1165 0x2bc1608c8f0e5a 0x49c31340af8dc2) (w 0x107c1b982868583 0x3f409186468727 0x46c6408b2f0c4e 0x26c40aa8603023a)) (q (w 0xb0430147f38dee 0x10d437b8ad70806 0x21ee1cb87c08583 0x7fc47185890f4d) (w 0x2a4412380e90e4a 0x49403f86470046 0x275c08e80f7070e 0x3143e4895b0c06))) (q (q (w 0x8ac36586f71902 0x2bc3f98435086e 0x1f2a3d3c10f0dc2 0x28146068b2f0ef2) (w 0x48c1dd86030c8e 0x1e9c3138407024e 0x43c48d84350582 0x3ba160c0af0dc2)) (q (w 0x41421c82f5064a 0x191c61e841f0846 0x30c439643bb8dee 0x243439884cf0b8e) (w 0x223c5b1824904d6 0x40414a80ff000a 0x4740aa86950776 0xb406287c913ae))))) (q (q (q (q (w 0x2bc087822b0d96 0x95439641558dc2 0x207439785df16f2 0xa5c18a82870e62) (w 0x1ccc17a83ab172a 0x10945078c0d083e 0x49c09186030c8e 0x1c942c481550c4e)) (q (w 0x1c9c37a82c10822 0x1b2c01686f70cd6 0x2be05786e1021e 0x9846338c47103d) (w 0x55608780af04b6 0xb4416a81f118cd 0x26b20aac0af02aa 0xb06132848503d2))) (q (q (w 0x98440f8bb9188d 0xeee08780af04b6 0xb4416a81f11771 0x19521ddc0af0776) (w 0x1ce234ac6510a3e 0x1cf22bcc5790af6 0x15343b145778aee 0x15ec4e147278a8e)) (q (w 0xb5c16d83c88f4f 0xb6e2bd857685af 0xb6c3b285810e81 0x15542a886b685b7) (w 0x22a4562861a8793 0x22a4472861e8aef 0x187c15b86188fe7 0x5240068bbc9153)))) (q (q (q (w 0x239629589b89157 0x239e2c085850ead 0x7be0f781f51319 0x24360a882fb160d) (w 0x26c638a85850e35 0x17ea0d9c1d10365 0x1d824e1c6df00d2 0xf62559c64f053e)) (q (w 0xbec5934ac5861e 0x1c5407c8644960f 0x2c9e2be87409643 0x16f259ac15b1469) (w 0x11342ae4b778f22 0x1524329445188a2 0x15fc39e4b978c7a 0x30aa2bfc8e70e72))) (q (q (w 0x912473c0070022 0x16245934bbd82ee 0x30ae4578758964f 0x1c7a61ec2490585) (w 0xaac5bf4c8b8a86 0x2b1c2764c8f897a 0x1c9c4988730958f 0x1d042c2875a8e4f)) (q (w 0xefc07749318af2 0x2afc3594c9f876e 0x3c00985da957f 0x1c6c255871c9957) (w 0x32ce3b7810c9963 0x1ac265ac2290ae1 0xf261e487290aa6 0x3400380110bd5))))))) (q (q (q (q (q (q (w 0x1ca42a6874e8d63 0xadc163487390e6 0x1c00885e6858f 0x1be43f24cb7801a) (w 0x26d237cc7350cde 0x14bc20c417782ee 0x1cd65de80f28833 0x22aa4dac52f0add)) (q (w 0x153c2f24bbd8342 0x2b34003800d0022 0x153c2a586b69973 0x32ec61286bc9977) (w 0x24bc2c38bb4984b 0x26340088c64997b 0x33063cd85bc997f 0x1b4436a88f70db1))) (q (q (w 0xa9c151823891ef 0x1b640c987589987 0x1cfc2a486b2998b 0x33262448cc2998f) (w 0x332e15382a31061 0x33360a382a3170d 0x24ba632c98d18c9 0x2bb439f4ccf98b6)) (q (w 0x1b643ac87670ca6 0x1b540c9875499a3 0x1b042a4876699a7 0x5140a381fc99ab) (w 0x2c8e59186d499af 0x306266cc54b0e95 0x2c9c3eb4cdb983e 0x2c9e4bb87608faf)))) (q (q (q (w 0x3376497857d0d0d 0x1c8266fccc70b79 0x14cc5c34ce18a8e 0x2af43604ce3828e) (w 0x16042c486d699cb 0x1b342c1873c99cf 0x162430e4ce799ce 0x15243af4ce98c52)) (q (w 0x154c3164ceb8d76 0x16243534ced8c36 0x8e46324cef8d66 0x444f24c658022) (w 0x33c617d874c93cb 0x311a578c58515e1 0x151c40f4cf3854e 0x1f4e13087d299eb))) (q (q (w 0x1d4a670cce10e25 0x1c9267bc7330aa2 0x191a67cc73f0a8e 0x1caa67dc6530a8e) (w 0x181267ec64715da 0x18141a1871500d2 0x151c67e43438e76 0x33e4400882519a2)) (q (w 0x33e64a787f499a3 0x33f639685470ebd 0x2e267fcca71469 0x4460858111077e) (w 0x20e2166c1eb0599 0x24c42de4d01931a 0x11c623883dc9a07 0x2f2a57ec2a515f9))))) (q (q (q (q (w 0xb325e5c25b131a 0xa8460942cd854a 0x1b62609c2cd05a2 0x1912682c6d10a8a) (w 0x33e44184d078cfe 0x15143a74cf98d0e 0x152c3b14d098a86 0x34362a1860e9a17)) (q (w 0x343e3b0894f0eb9 0x344636d81930eb5 0x1d6461583990ebd 0x1b643b387630ea2) (w 0x2cd60a28b348733 0x34266848d0b0ea1 0x16f2685cd0f0ebd 0x322c3904d0f9a12))) (q (q (w 0x344e2a5874c9917 0x1df268ac30907b5 0x1b2a68bc98d000e 0x1c1594b039606) (w 0x144a159c00d0292 0x1a3c5c34d199416 0x14ac68c882a8d1f 0x2a161538a849a33)) (q (w 0x346e36485890e29 0xa9c25e853b1509 0x440998bae9a3b 0xa41e789289a3f) (w 0x34860d681fc9253 0x26b2563cac709d5 0x15144bb4d23843a 0x349e16d8d0e9a4b)))) (q (q (q (w 0x22640f882850561 0x28d2142c2d105aa 0x17e2604c9ad1812 0x316c3684d2998b6) (w 0x34b662d86d89a57 0x34be3a585510e55 0xc54880ff1665 0xf0406a824510e2)) (q (w 0xc07f4b33913a 0x34ce450873a9a63 0x1cb269ac0fd102d 0x91269bc74d0aa2) (w 0x83406a8b33115a 0x13c0cc48ad9676 0x3f45488174809f 0x5d2599c119023a))) (q (q (w 0x227644e8b3301a2 0xb5457081f10291 0xb361668c51113a 0x2cce0ba81611671) (w 0x1de2550c06d1541 0x35408e4b3b81a2 0xfa69dcb191a73 0xb4a39ac0f30e6a)) (q (w 0x1d62512c2a5144a 0x14442394d3d8a8a 0x1fc554886a9a7f 0x21c45b14aa9809a) (w 0x13407f4d41800a 0x25419280409a87 0xb44a74d458122 0x18e43ef87db1a8f)))))) (q (q (q (q (q (w 0xe7c5084d498bca 0x214e15288529a97 0x35408c8aa90239 0x24bc0168cf89553) (w 0x46c0248111054a 0x33e66068d4901fa 0x3546a08b2d0239 0x183c03487209a9b)) (q (w 0x308e611860c9a9f 0x1f21a0c34d0681 0x64044407d830a 0x6160da88dc8113) (w 0x2e4a46ec0c71701 0xb41464b81818a 0x26460168990851b 0xa2a4a9c00f12a5))) (q (q (w 0x10bc18f428b805a 0x10be2168466863f 0x2572233c1471a39 0x97c207495d8b0a) (w 0x2e4e1748bd4881f 0x2d725eac54710fd 0x12341604b5d84e2 0x23f62e288fc8583)) (q (w 0x22523b9c2b70ee5 0x10744fd48958afa 0x2cfe2698b3e93f7 0x21da602c2211809) (w 0x160428448778a92 0x30e60168c389a3b 0x267a461c2bd1185 0xb43ce499f8aa2)))) (q (q (q (w 0x4be09782048f3b 0x2a0a102c5450ac5 0xac3494a8384ca 0xc0e17883028d27) (w 0x336a563c5bf158d 0x4c4a94cdb8b76 0x2bc62168af092a7 0x2a22298c53113f5)) (q (w 0x155468e49fb8642 0x2c1e2a88b069513 0x2242181c0030605 0x165c5ea4d1d920a) (w 0x3546318875f0e5a 0x2c0651980251601 0x26fe1698cd7137d 0x31f64978c7d0fe9))) (q (q (w 0x353c03485470c05 0x151c3074d5399c2 0x33d44184d558c06 0x355e0ea8c1a99eb) (w 0x1d626acc72b0e5a 0x35642a3875f1aae 0x354e4128d531aaa 0x208a6abc4a505b9)) (q (w 0x96c617482383e2 0x356627882d2985f 0x2c2a51ec1cb1479 0x1932584cb0917f2) (w 0x356e643828901f2 0x35345968261168d 0x21aa6a6c0d5023a 0x4740268b471522))))) (q (q (q (q (w 0xb4a6aec0d50232 0x143c15485a31a42 0x28cc011824701fe 0x4740268b1910d6) (w 0x357413080d50232 0x149c12c81be9633 0x158c27484ed0a52 0x65431441bf8aba)) (q (w 0x357e0ea819e84b3 0x18726b0c5830bf1 0x18126b1c62f0b0e 0xc7a6b2c5f90b12) (w 0xb8c2894d6780d2 0x334c0ea86089ad3 0x12ac47e4d6b8326 0x35be5a38b329adb))) (q (q (w 0xf8c3168d6d0c5d 0x21d63938d5110ea 0x158a46dcb5711b5 0x1d8c3ae83e30d22) (w 0x10e44e484069ae3 0x35d644f839d1ae7 0x294e31b8a530e81 0x35b43954d77903a)) (q (w 0x35e639987290e5a 0xb544818cd71199 0x316c36a4d7b836a 0x6d443a83989afb) (w 0x351e6a38b2290eb 0x9246a388751af1 0x6d41cc8a311af6 0x1ccc46d863690eb)))) (q (q (q (w 0x1c9c1cc887511b7 0x28c46bd82491aa2 0x135c1ce4399836a 0x28c444f8b8f1ae6) (w 0x275426b833e90eb 0x351e06888b8867f 0x68408880fd067d 0xb4c0fe8d210356)) (q (w 0xb44a786869aa3 0x3544152892f1062 0x227c1cc8875181a 0x96c13081b51462) (w 0x35b436943999af6 0x35465d986ca90eb 0xe643198d710e5d 0x28c43938d7b0492))) (q (q (w 0x2cd44814399836a 0x35d467c8b8e9ae3 0x9845388a3109b6 0x33e60da8d7104b6) (w 0xf8c5d982590c25 0x158628f856104b3 0x96256fcadf0db1 0x158456f42598a3e)) (q (w 0x294e52987668ac3 0x319c56fcbf70c8d 0x2fde39987310e4a 0x33e41cc4d79851e) (w 0x20c45ea881e8733 0xb5267ccba10386 0x98c404811d010e 0x3e432a4087818a))))))))) (q (q (q (q (q (q (q (q (w 0x35fe62d86da9af7 0x6d4604821d02c9 0xe6416888231676 0x5246288d6e82cb) (w 0x105c31f4d818562 0x361662d8d838d9a 0x2e7c36c4d779aee 0x194c5cfc73f0cf6)) (q (w 0xa3c6bc8a531aee 0x1d94563875c94a7 0x294c384867d0ec6 0x3fc00782f5075e) (w 0x2f41bd808b0236 0x8745c782431ae6 0x2d1c6c0821515c2 0x227c411872702ca))) (q (q (w 0x72c1cc808705b6 0x59616882d50352 0x19f616d8727199d 0xbf41b14709988e) (w 0xf8c2b1848106ca 0x18dc3b087410e46 0x158434287490ece 0x4c04d82f5075e)) (q (w 0x1b4039837b1a92 0x2e3c6a2895f00ca 0x1c9c33e8a07035e 0xb2c16d889f1676) (w 0x92412d87091af2 0xe64043882302ca 0x59662d86d68137 0x26e39382db0136)))) (q (q (q (w 0x47400c8087007d 0x1f4c0628b931012 0x96c0f68cf8810f 0x1f4c16882d30492) (w 0x1fa17ec09b010e 0x195c4974399809a 0x1f4c418856193ca 0x2342c2d50352)) (q (w 0xd2433787150746 0xf141e38043062e 0x11442c88ab105ae 0xbb41d781410aba) (w 0x20742088435080e 0x96428f80bd0196 0x1b6c32b87408003 0x1d9a000cb8f0002))) (q (q (w 0x3012021c653173e 0x6021828f0002 0x9660688a910239 0x616d87270001) (w 0x1ccc3988adf0e49 0x2e3c6b9838b0002 0xa3c043868515c2 0x59404d82fd04b2)) (q (w 0x2072000c2db0e4e 0x133c3a942d79b0a 0x1d0442183e312da 0x10c6b982d70c6e) (w 0x1c9c33e8853171e 0x2fdc14782db09c6 0x1c9c12d8165051e 0x26c16d80870fa6))))) (q (q (q (q (w 0x35ca000c00105fa 0x10e21c84ff064e 0x26e2b1894f16ad 0x59620f8c7f0869) (w 0x10e216bc2a11061 0xfec52a42fd92b6 0x347a1a4c435062f 0x5244c68007001a)) (q (w 0x5140bf8a828747 0x1c0088c1288a3 0x246232bc2b1146a 0x19be5778b9500ae) (w 0xfe442786c70fbe 0x2cba33ec2650ae2 0xfe442786f70cde 0xb450b82650ae2))) (q (q (w 0x58416d8b470cfa 0x15bc65384870486 0x195c10e89ad0452 0x11440ed81a91206) (w 0x40da826505aa 0x2e5411e86668cdf 0x2d1c337870b0bca 0x15c40b0848707f2)) (q (w 0x8a465389ad0ade 0x213c4818657043a 0x11440ed81a9036a 0x195e000826505aa) (w 0x87411482c10add 0x121460442c184ca 0x114432b82c11506 0x413281db05aa)))) (q (q (q (w 0xe6408c4001836a 0xdec18f4399823a 0x30bc46682d48caf 0xb441538c7d0002) (w 0x19be3938001185e 0x158641885610fe9 0x119c0f581b5137d 0x19bc13082d30ac2)) (q (w 0x31f22b0c001185e 0x19bc1308561054e 0x15863938001185e 0x1334497857f18b5) (w 0x1c9c2b088550fa6 0xaca2b0c001185e 0xb541538a3502e6 0x30bc2b0826503b6))) (q (q (w 0x337466740018002 0x67c364456184b6 0x1b4c3da86d109b6 0x1b2c5d986d50db2) (w 0x1b22337c02d0bf2 0x135c33ec6d1118e 0x1b542fc866f09aa 0x19be01686d90db6)) (q (w 0x5643d4844b0261 0x17e2098c4ab15ea 0x56636c86d50cfa 0x17b431688c70c49) (w 0x19f61c0831e8897 0x183c3a88d4f0e42 0x2d5c19d87228d0b 0x16f42be87098c22)))))) (q (q (q (q (q (w 0x135c0ac8b27119b 0x7ac3378d0309aa 0x92413181cb0ac2 0x19be3c282d305a2) (w 0x33824dfc4db0f29 0x1cac4df8a17833e 0x35543ca84d51002 0x1d6426d8a16937f)) (q (w 0x135440089bf0a8e 0x7ac67e8d550f2a 0x96c3c2866f19ea 0x19be16882d30396) (w 0x96c0f68cf5199d 0x133416882d31262 0x1b6a337c7850cde 0xf8c0df478590ea))) (q (q (w 0x1d6c33b87010c5e 0x34ac23b8785190e 0x34a469681cb1606 0x1b4a0dfc8231262) (w 0xaea3c2c6db1142 0x321c3ad86770e02 0xc5448d84110f0a 0x5ac0df84db1aea)) (q (w 0xa3c41189311a5a 0x321c3aa41bf8cde 0x28c40df46778daa 0x6fe0da88230cee) (w 0x1c0636d8d831141 0x8a465386971359 0x1e160d4892f041a 0x6d4000866f0596)))) (q (q (q (w 0x6fe0df893118b6 0x208c43ac4db1aa5 0x1a5c65349bf8f2a 0x33d434bc20d0452) (w 0x6a40df8795137e 0xaea0dfc0010cde 0xaee18a891b0822 0xb426a879512ed)) (q (w 0x135c41181590e12 0x1c260e581bf09aa 0xbec1e38b8b063d 0x182c3a6871d00d2) (w 0x91405e87090e5a 0x19bc165882302e6 0x6fc26a879509ae 0x240c16682848e13))) (q (q (w 0xb2c0df84d50e12 0x6fe3378001036a 0x1b4c36a828f0e01 0x247c130892f054a) (w 0xa1633781bf05aa 0xa14166c02d1a05 0x33d41528cd0850b 0xb54130891f050a)) (q (w 0x1b42142c66f037e 0x1b2c36c8bb30f66 0x113c5ea47018f2a 0x120431686fd0ce6) (w 0x13ac276848308ee 0x10e4469895e8907 0x13b424185d88e13 0x1e5446d870906f6))))) (q (q (q (q (w 0x2644101818c8907 0x11e403580450966 0xc7c1b084b108f6 0x2e5427583af09da) (w 0x1c8438482fb06f6 0x1d1c3b386530ea2 0x120c38687310d02 0x6bc380802d119a)) (q (w 0x9841248561054a 0x19bc0df82d504c6 0x1e5462084d70932 0x116000828509aa) (w 0x17f42f882bb1ae9 0x6361308bca80d7 0x225409d841b05cd 0x1bf4339864b0f52))) (q (q (w 0x113423b848109ca 0x188430a84b28277 0x139c1f083e30a52 0xebc09d85630abe) (w 0x6bc384837b172a 0x984124818d054a 0x313a09dc2d504c6 0x158c2af837b07ca)) (q (w 0x1ca415d84771ae6 0x4ec313866b0dea 0x924147857d00d6 0x1e5462082d504c6) (w 0xb54131824911b6 0x2cec6a2406b8f2a 0x1c241bd836500ca 0x1c8430781af05f6)))) (q (q (q (w 0x1ac39888310ea2 0x7540e781cd0e02 0x984124891f008a 0x19bc0df82d504c6) (w 0x414284d509ae 0x1d8462986d4808b 0xa1426a8795008a 0x19bc3c282d4808b)) (q (w 0x6d400080450fa6 0x2b44425843480d7 0x10c1b984cf05ba 0x98c165892f0362) (w 0x19bc363806b04b6 0x402287d3099a 0xb3426787948087 0x10e0218045099a))) (q (q (w 0x26e2022cc871769 0x2b4417a891b0e2e 0x2054035c7e7113e 0x4ee1ad858b0d8e) (w 0x321c38187eb00d5 0x6d416e84e10276 0x1b4c4b286cc80d7 0xe042fc86c900d2)) (q (w 0x19dc41185f90d92 0x984168806b09b6 0x1ce2035c0010086 0x1ac64387911ab6) (w 0x5cc4b781ff0552 0x984168828f05aa 0x21d43ca406b8086 0x1872035c82300d6))))))) (q (q (q (q (q (q (w 0x92436586d917aa 0x98c169868f0a3a 0x2dda09dc04305a2 0x4ee09d818d805a) (w 0x33d426d81eb1aa5 0x30bc169813b0f2a 0x11209dc04300d6 0x4ec153892f19ea)) (q (w 0x1160218c2f00d6 0x1cda035c44b0c61 0x1c5209dc64b01f2 0x1cfc39d8737118e) (w 0x1e5462d8d650b12 0x208c16a81cb02b2 0x11426a84d704c2 0x1c6459b862482b3))) (q (q (w 0x19f20dfc71d0e42 0x1d7c3a8860f1a9e 0x73443f806a839b 0x312c396406b837e) (w 0x14743ca806b0e62 0x72c0da81fd150a 0x1ac0f58c6480d7 0xb44169824904c6)) (q (w 0x11426a84d7185e 0x1ae0ac80430002 0x166c38b8311094d 0x22ac4c6885f0a2a) (w 0x56403582a71986 0x10c6178001008a 0x1f4c5bc8cbe808b 0x10c617804510aa)))) (q (q (q (w 0x26c34840018002 0x147c31b40438ac6 0x1b546b686d0808b 0x3062035c6d30db6) (w 0x13cc07a409b89a6 0x10c68541598872 0x73626c8930837f 0x9240e7cbbb05a9)) (q (w 0x1b5436d86d90f6a 0x306401686d11aa2 0x460c84dd0002 0x30640e685bc8407) (w 0x80e3ca82030002 0xb440f181df05ad 0xa94405428585aa 0x80c13181ce8577))) (q (q (w 0x73e0008c1909ba 0x73e0e780010135 0x75430342039aba 0x11dc61642cd8e9a) (w 0x342465b81c30abe 0x28d40b98c088387 0xb5c0a28d2285af 0x1aa173c2d505a2)) (q (w 0x24c4687406b805a 0x1c82035c1cb00d6 0x1d64307819f09be 0x79c03587670ebe) (w 0x1b4a035c2e70396 0xb436b86d51576 0x2b4517845c85cf 0x28d4109814b047e))))) (q (q (q (q (w 0xb9c2de4213843a 0x8fe6848931051e 0x2d5c21f82130f01 0x1d943b0875b0ea6) (w 0x11e43f242139a12 0x33fc0a5845b08f6 0x14942918347031e 0x10fc2c88595093e)) (q (w 0x1d4436c87590956 0x1a0438687470ebe 0xa3c109823f0ec6 0x73c6848931059e) (w 0x2d3c368406b80d6 0xb436d86d70daa 0x1ac12489310b7a 0x24c46848d2d1a12))) (q (q (w 0xa946c1859480d7 0x225420b87368427 0x1d342a28d7c847f 0x73c3e785bc85cf) (w 0x4c2188c2031262 0x4c633985010536 0x15140988ca90b21 0x1d2c3d18c190956)) (q (w 0xc442a287530da2 0x96c03589310396 0xa3c109406b8406 0x12ac035893105a6) (w 0x80c130825b125e 0x1b4a098c93118b6 0x35fc498813118b6 0xa9461641319262)))) (q (q (q (w 0x12ac11f864b05a6 0x15143a986d10e96 0x98412d806b0262 0x151462d406b8406) (w 0x24c403582e68263 0x194c33d889480d7 0x84e4988d2c8407 0x1d6425582030db1)) (q (w 0x2bd2101c7670ebe 0xa140e58c1908aa 0x1d7c25586d905aa 0x19469c423f8ece) (w 0x72c4428c191836 0x98441882a505a6 0x84c101823f04b6 0x1ac3a886d90eb2))) (q (q (w 0x13644d6406b839e 0x6a40b982b1043a 0x1ac16882d519fe 0x80c26c88ac8407) (w 0x23da101c06b039e 0x342412486d70a3e 0xb469342138406 0x326c27342138426)) (q (w 0x1dac3b6855f09da 0x84c6bf423f88ee 0x8fa109cd0905b6 0xf7c1f2843906f6) (w 0x1874142c5450f66 0xbd214dc2490da2 0x8fc18a89a1074a 0xf7c21c87b106f6)))))) (q (q (q (q (q (w 0xd644af423f8f66 0x10dc30388eb03d6 0xb9e1bd83810872 0x23ac188c3a51341) (w 0x6bc3848391172a 0x13b40e582cd05a6 0x1cda166c71905ce 0x192c14e857d156e)) (q (w 0xb9c2ac82cc85cf 0x25dc2a28c2d171e 0x984131825b0536 0x310410187cf09ae) (w 0x84c26c8c19039e 0x7fc4c842cd80d6 0x1d3469286d485cf 0x80c3e782cd068f))) (q (q (w 0xc445be42cd839e 0x15145c787b307be 0x310416687610ea6 0x80c124821309ae) (w 0x320a101c06b039e 0x77c1674213828a 0x136416b42cd854a 0x80c16882d50542)) (q (w 0xa1460c431180d6 0x1b4430e892f0576 0xb7c17a42858492 0x10d420f8a5d147e) (w 0x10c1ef87b10872 0x80c6848285005a 0x98c12d8249039e 0x34246be831104c2)))) (q (q (q (w 0x78c343404385b6 0xb5415282a105ae 0x1e24169428585a2 0x70c1ef82a50872) (w 0x92412d82610ac6 0x10c3b08b57050a 0x8fa021c2031a12 0x238c47741c38a8a)) (q (w 0x4741cc80b9004a 0xf4a11fc0d5181a 0x3dc18c87371482 0x10d408882f50822) (w 0x59454d87b10872 0x108c51588e2850b 0x6ac0b2828511d6 0x70c61682a505a6))) (q (q (w 0x310426b829b0afa 0x98c12d82491832 0xd1c0e784d904c2 0x73c1018d5d0f9e) (w 0x18420e1c06b0086 0x72c34381f10676 0xb4416a88990542 0x18440e5833a850b)) (q (w 0x2f2c1528a0705a6 0x2d5c391828504c2 0x10c26b81c30ec2 0x343a021c06b0406) (w 0x1d9c36c857d005a 0xb9c3d341c38086 0xa7433d873f01f2 0x70c3b386d90ca6))))) (q (q (q (q (w 0x59411f42038086 0xa9450382d30356 0x96c13182611796 0x136426b82031aba) (w 0x1ac021870f0386 0x98459a4043839e 0x2d8c055847080d7 0x35408c8aa91a76)) (q (w 0x23ac1e841c394e2 0x80e1c88835172a 0x8fe0e781c30085 0xb540d486970561) (w 0x1344e5426385a2 0x11bc3d28518850b 0x2d8c54d820f07ba 0x1341428bc90752))) (q (q (w 0xf0406a8119023a 0xa6e1478c0a850b 0x73c11f828504c5 0x98e02184dd0086) (w 0xb5e5d48d3f048d 0x28cc52881610616 0x46407e811d1792 0xf0406a8d5d181a)) (q (w 0xc4624e82f485cf 0x10c0e782e7047d 0x10e02184dd04c6 0xa1211fca711551) (w 0x2b82131cd5d05ce 0x212c2ef42e784b6 0x4746a08d428677 0x1f4c0e780d50232)))) (q (q (q (w 0x4c461641cf8086 0x214c173892f1062 0x133449887d3039e 0x134c02184cf0086) (w 0x353400040438086 0x162439b41cf9832 0x350458c43478da2 0x30646ae800087a3)) (q (w 0xf8413083d087c3 0x10c60c8001039e 0xf460f182d4839f 0x20c21f0c0f915e1) (w 0x30b465e892f0262 0x30bc4068bb70263 0x73e02181cf09b2 0x1f4c61788550261))) (q (q (w 0x4c60e78043099a 0x420e7c0691835 0x30bc11f8d3b19e6 0x1ac0218c190002) (w 0x11c45b1423f8262 0xf9606a8b190752 0x10dc16984fb0b4d 0x8fa20dc4250552)) (q (w 0x4c460c800107ca 0x133c09884dd0086 0x1f3c6ae40018262 0x8fe23b82048263) (w 0x1c521f2c2570f15 0x19c2225c6c90ef6 0x1b8a226c7df0b12 0x162439d44558b12)))))))) (q (q (q (q (q (q (q (w 0x115622a86c288f3 0x1b5223dc7af061d 0x141c3b3447988f2 0x1b642c4873e8907) (w 0xbc41d88868893b 0x146a258cb0b075a 0x1b7a259c20f13ee 0x2a460844e596ca)) (q (w 0x19942c387de89d7 0x148e3eb8c5a89e7 0xa22292c4cd0eb1 0x158616285598f06) (w 0x22e22ecca210d45 0x17c645980031216 0xf6c2fec0250239 0x19ae2f880d707de))) (q (q (w 0xc1a337c4770531 0x23ac4ca83db074a 0x334c54e43078012 0x17c406b88b88cef) (w 0x17c406b811c8d03 0x1cdc21687188d23 0x1a0450a84e08d2f 0x2c02340c5f101ae)) (q (w 0x12ec4e646a3800a 0x10b438e46f585de 0x238c2f746fd8e76 0x1e2c15781270246) (w 0x226c1ba86f50172 0x91c56185f3041a 0x8c0128a330492 0x140b786911522)))) (q (q (q (w 0x19ac17982ef0012 0x1bf402c802b1676 0x17c406b830709ae 0x17cc03c86908be7) (w 0x1a8c08e45f38d02 0x17c406b85f30d03 0x1c0621686048be7 0x7e40c1898309fd)) (q (w 0xdd41068b3b1a2e 0x9454880591586 0xe3c3488023048e 0x17c433580d7060e) (w 0x7e634880790be6 0xc1e467842d1695 0x17c406b81f90d01 0xc16b8b3283f3))) (q (q (w 0xc2c0b080d70012 0x1453983e7075a 0x133c2f881f9066e 0x16405741f983f2) (w 0x282c2ef42d7805e 0xb5a2f8c3ef07ce 0x14b44d245f381aa 0x1fec1d288e88cd7)) (q (w 0xea428d4681870e 0x250c5e44691841e 0x17cc01781f90d22 0x135c16e472985ae) (w 0x95c46f47298e52 0xfbc1f888051136 0xb5c37e869707be 0x1a5e39480590056))))) (q (q (q (q (w 0x1a5c1ed476b8872 0xb5c3b587af061e 0x17ce39481f90be6 0xf6a34bc4df13ed) (w 0xf4196447b88f6 0xb8c16f83d28e53 0x91c062828285bf 0x4f4099813702ea)) (q (w 0x2a43d041338282 0x137c1ee877d06ee 0x21ac06a81f90d2e 0xdde16b80d503f2) (w 0xddc00584df163d 0x17cc0fc82d701aa 0x91c0e387a085af 0x12c405689f70156))) (q (q (w 0xb5c45980d51616 0x13440e3c1f90be6 0x1b321bbc8b305af 0x1c8a2f9c6c9085a) (w 0x1bc234bc741085a 0x71c26989f713ae 0xddc0fc80d51616 0x22cc26d81c785ae)) (q (w 0xdde380860085af 0x21ac5b1815f0385 0x7e408c811d009a 0x70e0e382d701aa) (w 0xfbc1f687ed04c5 0xf044a981c30872 0x70e21b81c705ae 0xb5e055804d0de1)))) (q (q (q (w 0x1922300c119023a 0x71a380c645085a 0x248a0e1c1c3099e 0x1dae1f788eb06a6) (w 0x1340af8b630de1 0x2e5408c811d1552 0x3540e181f907ce 0x1db60e383c112a6)) (q (w 0x1db41eb81f90c01 0xc2447741f981aa 0x3544a981f9070e 0x22cc0e181c70782) (w 0x2aa20e1c1c709b6 0xed41b641c79a76 0x1c3c17a41f99122 0xb1a1b6c3ef07da))) (q (q (w 0x16bc2af4601853e 0x1a9a2afc4770b6e 0x1db636085f7161a 0x2400780130de1) (w 0x1e0609285ec8ef7 0x21e23bcc0d30ef1 0x1e162dd87838246 0x70c419478984a6)) (q (w 0x1e9602c802a8f47 0x12ac216c42d0e71 0x1c023d3c6fd1962 0xac47584230f0a) (w 0x1dec3f6869700b2 0xfc4509880504a6 0x1c6a3c2c4370f46 0x1e1421c442d885a)))))) (q (q (q (q (q (w 0x1e8e45086fc8f0b 0x22ca3f2c0651835 0x49c2f747858f0a 0x5042a0480b8246) (w 0x250c1bc807b026e 0x17c42ef83a90796 0xf2e62084db05ba 0x31041e5834d11d5)) (q (w 0x1fb43c284391392 0xf2e21b87851212 0x165c3ab88d70e79 0x192a28fc6950a3e) (w 0x2f6c14f8ab30abe 0x104428fc5b30a3e 0x1a94091878a8abf 0x15dc2af86550ec2))) (q (q (w 0x1e9426f8a130386 0xfc426d84d11596 0x1e144848439086e 0x1dc31c43cb8796) (w 0x165e49e87a48abf 0x1344565875f0ca6 0x1cfc3b38759086e 0xf2e3c289090796)) (q (w 0x242434ac7ed086d 0x2a7a1e5c3cb0f0a 0x105c28f46a5819a 0x147e32787610e76) (w 0x18c23c0c7810c25 0x1e1240ac60b024e 0x2fd42f7485f89ae 0x21a62d98b6f0c22)))) (q (q (q (w 0x1ed21e5c85f0795 0x16449f8935101e 0xf7c3c284d109b6 0xbc39881c30872) (w 0x1a543ec47858796 0xf2c01786f70f0a 0x1a5606188b88797 0x43c1e583ed0871)) (q (w 0x183a1e5c1c3005e 0x202c164478590d2 0x25c0d580628f6b 0x49c00a480f8126) (w 0x1b2414c86d490bf 0x25ac36d48698bf2 0x21ae31f86d30daa 0x16449f893d0055))) (q (q (w 0xbc39288b309a2 0x1a6465187d90c8e 0xbc45986f70e56 0xf2c21c843707de) (w 0xfbc26b88b28fb3 0xf2e3ec83cb0872 0xa7c4d084cf0f45 0xbd434b87010766)) (q (w 0x1dec45987ed1596 0xf2c1a884310822 0x226a3d1c0590056 0x1bf41bb8a4511aa) (w 0x1e8c1ca83970632 0x22cc02c802b049e 0x70c419877b085a 0x10b640283cb06a2))))) (q (q (q (q (w 0x11d437e87a709cd 0xef4428856d1326 0x1fb417a86970766 0x10c43bd837b0b5e) (w 0x22cc21683cb06a2 0x1a5c3d3858e8f47 0xc8c2b6851d0a56 0x10b43d1839514ba)) (q (w 0x16cc2d784110862 0x22ca216c8b30796 0x20ca2d9c77b14b2 0x1bc23c4c1c30f12) (w 0x1e24380877918a2 0x23541bb88b30d4a 0xf9c0e1883304a6 0xf2c46a8377172a))) (q (q (w 0x20cc129877b1166 0x1bf440287a50386 0x10d22d9c42d0b66 0x16cc3c4c89b07e2) (w 0x16ce21686971166 0x16bc1298b730869 0x16de0e188330b6e 0x1f1408c86a305ad)) (q (w 0x226c1f880c71472 0x22cc2d983070b6e 0x255216bc42d100a 0xd4c1bb8b99024e) (w 0x10d41f388eb172a 0xf2c2dd80590056 0x20cc129877b1166 0xb5c21688050386)))) (q (q (q (w 0xb5e21688b30f12 0x22cc06680d30de1 0x280c1d28850860f 0xfbc21a45b387de) (w 0xb5e21688b305ae 0xb5e16b842d1235 0x7fc46a82330d75 0xecc1de80bd0a32)) (q (w 0xe2c0e187fb0d02 0x136c16e83cb1212 0x8ce0e180db0aee 0x2b2c40580b10bdd) (w 0xe340e185f70c22 0x8cc48483cb0712 0x1d7a058c2d70f4a 0xf2c16b838b0a3e))) (q (q (w 0x8cc3ba87848467 0x16ec2d785771016 0xf2c16b838d0386 0x136c56587a501b6) (w 0x104448483890162 0x472058c2d70796 0x284c0638ac306de 0x1f9c16b83cb0162)) (q (w 0xb5c48483cb0862 0xe1c47584348163 0x2c416b89090796 0x191c4ad887c8163) (w 0x1c9446a88d71272 0x1f9a119c02f0dee 0x1ccc20e89ed0772 0x1ffc1c3824f0466))))))) (q (q (q (w 0xe2c49f872b0386 0xb5c3fd838d0c06 0x1e941e5802f0dee 0x2c601780b10e62) (w 0x1f9a119cacb0869 0x27444d2436f91d6 0x10b61f783b3077a 0xe240fc84db05ad)) (q (w 0xfbc48487fb0716 0x7e61e582d70162 0xf2c1c48acb04f9 0x5a406c811c84fb) (w 0x9f42cb86468a33 0xe2c49f80b10dee 0x1c9439583cb05ae 0x286a13ec02f03f2))) (q (q (w 0x1bdc13e87330fda 0xe2c1c480b103f2 0xf2c01782d7070e 0xb4c140888c805f) (w 0x1c1c17a40b185aa 0x9f6061811c83f3 0xb9417180131609 0x147e1d989a085af)) (w 0x2cbc4d7005d 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1116998822741934174),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,138851822311333313209921278889463568990242),(21,12885680192),(22,516155),(23,1917023),(24,1035947225669755014),(25,10537255051),(28,7822338328240803946633),(33,9298276011972355948638),(34,9297843626821280489496),(39,11678351531),(44,1581151),(48,66498447197157976588845200),(53,1089998116370178217),(62,128103306305670),(67,132504104657049),(68,114910240563337),(77,16174006318),(78,65289816507438526236926088),(87,14362869846),(88,76171477090076993397162136),(89,1745107),(91,302093037177474016524588507191),(100,100616656593031),(110,9335174031210683580598),(111,9187577560622266253494),(132,121508719665298),(135,14362787926),(136,56826155056903920744022156),(150,2170465435547780508135207559380998),(151,2028404386284037923462673126735878),(152,14429904959),(153,74960559017599351705911430),(154,873792345753075846),(155,873796743799586950),(156,124804368777350),(157,1035913683047768091),(158,873791246241448070),(159,873793445264703622),(160,873797843311214726),(164,107214464712872),(170,117658281451606),(172,65288783417697960520188038),(174,995414829090488477),(177,574474002033400409435051335854),(178,117110606110860),(179,55012618834602977764950150),(180,1204366),(183,133604085973038),(186,7158165463545855164550),(187,126455515504777),(188,9187577558973266985127),(194,1080969473349263407),(198,1053912689468489787),(202,38690238436167345779466269),(203,4501523517975896342554),(204,95669055742090),(205,32342234076958386618327066),(206,128654538793098),(207,4612194984014454849553),(211,139104596893867),(217,355820107844632593),(223,2810231495336859307078945888352313641489907768),(224,11745280145),(225,1499231),(227,8523364136590689583238),(230,16912867451),(231,3947959048583220944913),(235,123616834470152191827386402),(236,153824246902122092289668271055942659096593),(237,136902151209143),(247,1085466478256726161),(252,1080980472493310064),(253,8855301948225745174700),(256,562982392705753130),(257,118211526967441),(258,4722911475606074622008),(261,828762948294213779),(264,100067639189650),(265,1089972277175771305),(278,309520977762821076142776508458),(279,1085484072456175761),(280,579418204780306353283685335054),(281,118760679162013),(284,124806650757288),(286,62871522186870151340761227),(287,4722911480553876947000),(298,1393962652810086960464033542832548501860614178),(300,12349530247),(305,76171477315288864294363319),(317,1116998273120780461),(318,10268819591),(320,1116994424628682904),(322,623996742166805835104671686812),(323,136903157891229),(324,549472143847866394),(325,481918149437243418),(326,549471593488007194),(332,508963937799643153),(333,851247403742085146),(345,98967590600871),(348,810742502202335366),(349,106114617548957),(352,75264524470952838343073969),(355,4722659249833994739744),(358,869295894897729693),(363,16309051574),(364,1139543211440218306),(365,16913416315),(366,15705358563),(367,14497276099),(371,106115154485405),(382,114362901086361),(385,113812943945863),(387,113259832229983),(390,963883583378350214),(391,1035941177416278150),(392,69823436044575159577313474),(393,1035945575865442438),(395,1085488471039557785),(399,463918595744325646),(408,37782879889577884168896591),(410,1099011915513651410),(411,1040449725516931207),(412,95663820357678),(413,9298276039463033086162),(414,128656686547147),(415,8929287110393790283914),(416,128657693171867),(417,72543149884003947343372326),(419,15436046438),(420,132505916686489),(436,7084297404314104045593),(437,3468402267055859392538),(438,977399330868134008),(439,1139528917117927618),(440,9150454358654328406168),(441,132505379938498),(442,1116998273120706712),(443,113259362115600),(449,1121530463943147702),(457,1121528813199048861),(460,927837190817448070),(465,9187347844052834156712),(467,995411529817456834),(469,117661972979858),(470,133055135768722),(477,139102583398486),(484,126458199982199),(485,1704031),(488,106115221545129),(496,3948017612972643278877),(498,4464621008332886638617),(500,1121515618656944322),(505,1121514518809747640),(506,968384431072116872),(510,1121515617918664857),(514,136902151110809),(519,1121523862846480534),(524,9187573055923462537397),(525,139103925969053),(533,517964540790104138),(534,75264487703579776154984648),(535,481935193277063238),(544,12416393279),(546,1121515618254315714),(547,16242229475),(548,1089998668676251814),(549,7600635083998133600318),(550,80273610948731),(551,2535600817311215543840439949131810),(552,76171514204247570341306537),(554,12885909568),(563,9335169527061300125869),(565,106115087360146),(568,1040449725516800150),(572,16107135088),(573,69521204589669852747317382),(577,623996737628375285744263356448),(587,1117024664621293736),(589,1121523865061171369),(590,16644006008),(600,73148498557346151113310342),(601,8966153571994233585811),(602,35666521691353802938302489),(604,40377896820013243709394736621514317862),(609,1085495067303846033),(612,1135037413930541228),(613,1135039063399211180),(626,8486466157489234174016),(629,133605830647955),(633,1053922586415644795),(637,130307833077937),(643,4612194960923368480800),(644,302093037177474007727421743159),(652,963870386017124486),(655,569519219192770465589725036738),(657,1134977482761158715),(658,136355616063594),(664,9335147007963584700620),(668,1121515068766748853),(669,9150688575525389566132),(671,1135041812513890484),(672,9298276039463032750258),(684,55313890820063541456216090),(685,58335135439958580807794768),(687,9150517385956749787256),(688,30409133081970023036149760904057323546),(698,3984978655114472939567),(699,1116992773347090489),(700,15704498299),(703,16242262139),(715,1695839),(729,616567590699960000181830222018),(741,1135039056150757441),(742,1121530462130938039),(743,15089887040847405711394),(744,3350817),(745,14315123789751604543522),(746,3187043),(747,11745312907),(748,9335151500565276950684),(749,1035908187906162790),(750,1859759),(751,9298276039463033012434),(752,15052993570294320398402),(753,1121502422705299632),(754,1089951383434608754),(755,1080944184179867760),(756,14429692051),(757,702641815480746012),(760,9298253512118443368599),(761,13825204282),(762,7158165463547801387146),(766,13355892871),(768,38690238206446928191029277),(779,684627416971264024),(796,1116972981198831736),(811,941308952808382478),(812,36876591452328371157786706),(814,819735405792378934),(816,133055739748507),(817,1067477914444718154),(818,1053922586415644778),(819,10335953035),(820,927821796849270862),(821,75264598469620857803808968),(822,4722911480553876881456),(823,4464621029225755320337),(824,80273610948698),(826,562985691509096496),(827,72544182757543142167535630),(828,7896075755594160406614),(829,1116978477884440669),(830,4169428079254035374094),(831,4612167936026263920666),(832,8966086008655584968854),(833,4243165518152532975642),(834,614087780320883600220469518383),(835,1135006073687965820),(838,100067303014454),(839,9335151511563211866289),(840,1094498968694874259),(841,66800235601394356569202717),(842,13892788359),(844,139104932716738),(846,936828446616674440),(849,1089989317391147143),(850,133605160050835),(856,810742502202245148),(890,1139544861915586754),(892,27203930336646697224339496),(894,131955220676703),(896,113260167421980),(900,7674638260566769148044),(907,136355885326525),(915,136355683942519),(916,4706053881015717925517962442309766),(922,534850550051491072194787803270),(948,864786795631353905),(949,76473487305668200186388674),(950,76169041899144941394116640),(951,121510599205058),(952,69521167687175055829696706),(953,4722659247634904252433),(955,977399330331181209),(956,14429593735),(958,8486326530506415587462),(959,73451098852548546215190672),(960,5756068777309939965976),(961,4611978786491785781273),(963,3800308532600855978026),(965,508942495779250208),(966,8855139778499468304443),(967,12886327359),(968,1917051),(969,12214345791),(970,136354878636151),(971,76473745663680668939780273),(972,136353804632183),(973,136354878374007),(974,70730646769417284110114830),(975,11677474879),(976,118209782169742),(980,563016481123033141),(981,37783101309046415134425105),(982,109962371203209),(983,118211527385238),(984,1769677),(985,38690090871220856651710520),(986,386280818309204023352859426841),(987,101717040849042),(988,38690238206454625577926688),(989,1139547611231568050),(990,8523265060698026549423),(991,1121502420356202632),(992,13960290457),(993,16175005903),(994,14429659278),(995,14429667481),(996,84672663699510),(997,963850593868234838),(998,1121502422705234089),(999,14429921343),(1000,4722659249834732945440),(1001,132504104657065),(1002,16175005897),(1003,2064507),(1005,1134987379708313724),(1006,864771402066083904),(1007,80273610948666),(1008,86322065752122),(1009,1135013221318951068),(1010,644073574545883183),(1011,139102718124226),(1012,76171514204262965718819000),(1013,139102114037913),(1014,139103053611202),(1015,139102986444973),(1016,12886392895),(1017,1116998270905163831),(1018,1089970077414260850),(1019,6825826766117115576342),(1020,9150548930945954291766),(1021,116562259992770),(1022,954878032853188672),(1024,1135043459901522039),(1025,1139544860908986573),(1027,1117005969500332110),(1028,106115154256008),(1029,702640711069343769),(1030,139101174358189),(1031,62871669594184056575180936),(1032,1040432131183337622),(1033,1121496924475826326),(1034,8855121781696299016225),(1035,13892796555),(1036,819739253143093302),(1037,3948067152569081397327),(1038,563016481593065532),(1039,963869287847886934),(1040,1139544862318362829),(1041,106115154387089),(1042,136353804116026),(1043,119309226680439),(1044,10336018579),(1045,1139547611231617208),(1046,136905573802137),(1047,864771402401169472),(1048,1116991675178483832),(1049,113261912252470),(1050,14430003350),(1051,10470252679),(1052,1139547611231699122),(1053,136352327803005),(1054,9335174030109896622264),(1055,114358941212808),(1056,1117010363989803073),(1057,1135022013384884302),(1058,1139543211708653646),(1059,1139547611231748312),(1060,136352327802993),(1061,133605831188693),(1062,7822320312739762667584),(1063,136902151168153),(1064,75264118741673954950840514),(1065,132504104575133),(1066,139104395731117),(1067,1135039057694302232),(1068,1089997560506671187),(1069,869293696008708231),(1070,1134992872366907451),(1071,44131105699797613446176793),(1072,8154433764214355206280),(1073,1035913683047817277),(1074,1089956879381569597),(1075,12952510513),(1076,8855364976075640152122),(1077,76171182126805099477475386),(1078,121508115734677),(1079,972895731307430035),(1080,1035923583082487942),(1081,133056343752823),(1083,4464503913093844484121),(1085,13490135185),(1088,517946946456313882),(1089,139104060121269),(1091,118761685803158),(1092,1035927975893524519),(1093,38690238463189494776291420),(1094,1135011022362738844),(1095,101167351947411),(1096,9187577558973267247304),(1097,1103501219409232066),(1098,4722929492202868924445),(1099,3947882487389488463886),(1100,12953518253),(1101,113259898986520),(1102,8965991419317903925386),(1103,136353804820632),(1104,563012083009683516),(1105,136903761952962),(1106,58640023505268317957251218),(1107,604188189162971132675796426774),(1108,864786796167815192),(1109,98967590625448),(1111,1116988373153439787),(1112,35667111987164711735386134),(1113,14362984543),(1114,3800308532600788828174),(1115,38690238463189493366611997),(1116,13892763783),(1117,1139516820879220912),(1118,4169243409676597600270),(1119,16175038609),(1120,1117027414004408500),(1121,463901001410535438),(1122,292188609098676389906676637721),(1123,38690090848697359345778705),(1124,9335169527061367455956),(1125,55919534564749182701256838),(1128,824256598411174023),(1131,4612194984015260295197),(1132,1080959577744744497),(1134,118207634554904),(1136,563012083009781840),(1137,112712559599764),(1138,9335174031210079502548),(1139,810742502202146832),(1141,119311441690818),(1142,6825826766117115674646),(1144,118211393167510),(1145,563012083009585200),(1146,7084252354570109820987),(1147,614090803520804293638116294712),(1148,995414828352340162),(1149,136903694032953),(1150,544997684567400496),(1151,1121515066820534441),(1152,136903694622889),(1153,8855306451275415355536),(1154,9039481125597648486460),(1155,113813011087505),(1158,34760565381070958293868591),(1159,1035928531287302278),(1160,1139543211373109442),(1161,995414279334830278),(1162,995411530153058498),(1163,118761685926095),(1164,62871522186868501603516555),(1165,1802441),(1166,139104060407869),(1167,12953493680),(1168,1080970025589129360),(1169,9335169527061367455961),(1170,4722915973707069898807),(1171,544999334170386520),(1172,119310837670039),(1173,1139547611231781084),(1174,15638134985),(1175,98967590600762),(1176,16913350779),(1177,3505174138770073788433),(1179,819754099772031039),(1181,4722929492202801815581),(1184,4353697344013394558998),(1186,4612194984015730270287),(1187,4722659249284238778385),(1188,1121530462063894697),(1189,136905573990569),(1190,14765629585),(1191,563016481593081918),(1192,136903627784342),(1193,13087727702),(1195,4501537040869876047934),(1196,139104932995265),(1197,119310703411353),(1198,481939042305957930),(1200,8966158069548157419667),(1201,1121530463808848081),(1202,3948026620171965292558),(1203,517963990832963654),(1204,4612235522459421909054),(1206,4243215057748501389391),(1208,1035925232752582790),(1209,139101174431901),(1210,3800425643785434161174),(1212,544997684231815238),(1213,37783101309053013278023727),(1214,113809789468811),(1215,4722929497700561543230),(1216,139104597410005),(1218,1121529913046130869),(1219,76171514204269013099806900),(1220,101716839293074),(1221,1022381993579307078),(1222,98968060395688),(1223,11677458487),(1224,562999985160208413),(1227,1121523863249158325),(1228,139104530301141),(1229,6825871803763126566944),(1230,128106058088617),(1231,468430992672743503),(1232,69521204589670402503540930),(1233,4243233079294843084879),(1234,9187577558973267239112),(1235,136903963369680),(1236,31132754719893764046184465),(1237,9187564034979104710865),(1239,75264487744112722557165768),(1240,128656685883470),(1241,15906570445),(1242,1121529913448792245),(1243,1121529914053157077),(1244,1099011914909532372),(1245,4722915978655341985847),(1246,3468402267055859392541),(1248,4722897966455654572094),(1249,7600923328665922953231),(1250,563012082808250445),(1251,9187559539076595622088),(1252,1745104),(1254,1139544861982654658),(1255,65289927052778482837356623),(1256,1040450275608510671),(1257,941321049181347888),(1258,1090000867967975594),(1259,1228939),(1260,73450730012249808406995078),(1261,1728659),(1262,4464404833902377803801),(1263,36876185524866912287866959),(1264,10470211730),(1265,977399330800631954),(1266,98967590600794),(1267,134705812537538),(1268,1090000867967713355),(1269,4722659247085215547417),(1271,562985691509030944),(1272,8486331036855090684078),(1273,4243165518152532975645),(1274,118209245298823),(1275,1035943925054292115),(1276,851249056633938012),(1277,1135044011537080521),(1278,113261375381550),(1279,119311374598343),(1280,1103448436743397464),(1282,120956816359563),(1284,1139547610560569538),(1285,14564352151),(1286,8117522241875204046988),(1287,13758603409),(1288,3468402267056396263453),(1290,11745280135),(1292,136905573990601),(1293,626472924366164548418442690754),(1294,136903694680181),(1295,136905372696770),(1296,139104597278893),(1297,8929260076152112210094),(1298,990898032504709268),(1299,9335174027911947329752),(1300,4243174525901812154442),(1302,66498742345067553988214924),(1305,118211594018951),(1306,1089972277175812262),(1307,63775338472162517446254671),(1308,118761685926041),(1309,7785075489943191248970),(1310,139101174210609),(1311,1089989871509602502),(1313,132504104698001),(1314,968386083359834265),(1315,824258249557745814),(1316,1139544311555875029),(1317,1139544311555596466),(1318,1139544311555612853),(1319,6825871803763126665248),(1322,132505916833986),(1323,968374534997622918),(1324,132505916858562),(1325,8929197027406663786697),(1326,133055337078985),(1327,1089998117913944265),(1328,9335169527061703000269),(1329,139104932724930),(1330,12685066419),(1331,132504104665233),(1332,127008090284167),(1333,1139544312226742453),(1334,9335174029561080512725),(1335,1089971726278901906),(1336,133056410607751),(1338,9298280542513307295960),(1339,76171514204273961841959128),(1340,9298280542513911234761),(1341,14497161415),(1342,1121523865061171353),(1343,626472924366146514227314466984),(1344,616564265785070719723181228206),(1346,1139544861915488429),(1347,76171514204260216671445193),(1348,4280162589091381600311),(1349,134706416558269),(1350,1121530462131069129),(1351,1121523865061089449),(1352,101167351849095),(1353,76473708765686171906408642),(1354,12282175630),(1355,136903225057464),(1356,119310971920584),(1357,1094493471136735379),(1360,13624287371),(1361,103916064104594),(1362,1121530463137759433),(1363,133055471313042),(1364,8523364136590689566854),(1365,1121530463137489065),(1366,106994436554917855330123818),(1367,4722875446807444709393),(1368,517963990832963606),(1370,12282183827),(1372,8929048386624566739079),(1374,100063947743286),(1375,128655075270710),(1376,819741454247182390),(1377,118210788794518),(1378,569517707998579937309006938246),(1379,2535600816101219682461846952345634),(1380,38689795484596856615723040),(1381,121509458231453),(1382,819754099772031030),(1383,139104060350652),(1384,133605831155925),(1385,119311374639250),(1386,1035947225669755031),(1387,136903963197585),(1388,14765645969),(1389,106114684625049),(1390,106115490029721),(1392,106115221594269),(1393,7121294492848293650486),(1394,139102718066882),(1395,72846488431829688402452620),(1396,139102986313901),(1397,127005807689782),(1398,4612167953619255418909),(1399,9187577539179641839799),(1400,481935743771074586),(1401,869296444452053046),(1403,752135225852944398),(1404,316949224232357621628863250457),(1405,11745304711),(1406,7121240444704224657556),(1407,3505174140419878133785),(1410,1094498968359321746),(1411,3837386685927263756335),(1412,8486470663288825020566),(1413,8486470663288824971398),(1414,4612194960923368357905),(1415,1040432681274695830),(1416,995410430507106461),(1417,1121502422503882887),(1418,106115489996969),(1419,72542670466864250772357264),(1420,626471110977349543236944117906),(1421,5608490317826732245016),(1422,8523364152535621886146),(1424,927827290380263451),(1425,1080943079298834479),(1426,4169256924873861890073),(1428,2914864813214439620625),(1429,1139547611231748280),(1430,73148498413213370851410063),(1431,100615448510550),(1432,963870386017198219),(1436,873799495061913738),(1437,12282110087),(1438,995414278797803677),(1439,96217334956144),(1440,118761484574914),(1441,10067550355),(1442,12013715603),(1443,12349530259),(1444,55012618834602977765154958),(1446,864790096045736000),(1448,8523215467219075555382),(1449,9298276039463032791218),(1450,4612194984015260254237),(1451,9298276032309361516649),(1452,11745337483),(1453,873797845257437327),(1454,118760209195161),(1455,16443400371),(1456,963875881091752000),(1457,12282282131),(1459,9187500971938058436776),(1460,12282183833),(1461,121510397894802),(1462,9187577554575019221164),(1464,1099011912761753775),(1466,16711868624),(1468,1974499),(1469,1135028616629485724),(1470,138552962351260),(1471,1139547611231781052),(1472,100615448510488),(1473,129204830912566),(1474,6715263404610951700495),(1475,9335151511563211866284),(1476,7195099482442733838508),(1478,138553297805468),(1479,16913080476),(1480,136902151110825),(1481,16174882969),(1482,116562259886225),(1483,1116992773615968284),(1484,1139540461520175292),(1485,74962293209714411527602344),(1486,1085488470972596418),(1488,810742502202212376),(1489,517971138665267270),(1490,599232500218713724553526886600),(1491,1117024664621359272),(1492,131957033476281),(1493,9187528014428355788994),(1494,4612235521361185693756),(1495,1121502422369714342),(1496,972861642219094079),(1498,1053941280395296874),(1499,106115154436265),(1500,9335016377732847435862),(1502,98967926169768),(1503,1121523865061171383),(1504,1080981022584717456),(1505,136903694762168),(1506,9298212923638247186507),(1507,1103483076057931942),(1510,972895727415115923),(1511,1094503367748239538),(1512,1139516820946280621),(1513,76473561182725833286451372),(1515,136902151209113),(1516,9187532497135450030186),(1518,3948013104425213616154),(1519,8892199938323725557814),(1520,7121262966551994310710),(1521,990911229463224514),(1522,118211460300994),(1523,64080780052393803019288744),(1524,84122774093878),(1525,10268844167),(1526,563012082808258608),(1527,4501419935184466886730),(1528,9335147005214604058805),(1529,4722897959308828827695),(1532,85771974459527),(1533,927840490828922958),(1534,16174809151),(1535,4612231017210392829981),(1536,114912791191690),(1537,75264635363083714307678358),(1539,8486430115490425069607),(1540,73148498417721920294600872),(1541,549472143847800858),(1542,12282208403),(1543,75264635363083714307678375),(1546,136902151168176),(1547,11677458478),(1548,11677712430),(1549,481917598943272974),(1550,486447588594638895),(1551,12214329391),(1552,136905372475561),(1553,8929151952371149299727),(1554,133056343490679),(1555,468430990793433135),(1556,1053942371987087403),(1557,1117021362126258219),(1558,1035926881885814886),(1559,139101174423733),(1560,38689795484596856615796783),(1561,1121523315305357481),(1562,133055269232695),(1563,136902218285209),(1564,76171181365643983679062064),(1565,136355549028417),(1566,6825871803763126665264),(1567,106115489980561),(1569,13825065023),(1570,9150688561780017922200),(1572,409860555399315482),(1574,11745312913),(1576,10537279627),(1578,136905573728409),(1579,4722659249834733010976),(1580,562985691509096480),(1581,576527830432333883),(1582,14497210513),(1583,972892431497535633),(1584,118760276205713),(1585,106663165239441),(1586,1094492369276207272),(1587,7896075762190894997590),(1588,9003105611338009460948),(1589,9335174031210683621558),(1590,1121529912375124149),(1591,4612194984015327354909),(1592,136905641132217),(1593,4612194984015260246045),(1594,118761484468369),(1595,977396031997624473),(1596,576525629798441019),(1597,4169256928722756698144),(1600,120959299428497),(1602,1139547611231649980),(1603,576525630670880827),(1604,4612194960923368554543),(1605,1117025762320244814),(1606,549472143847866410),(1607,9335174031210683146397),(1608,139104932610193),(1609,4501523500931586908202),(1610,136902151209141),(1611,76473745650166568704188588),(1612,1139544311153205436),(1614,6825975415691614281766),(1615,995412625906122888),(1616,136903157973186),(1617,1121517817143247005),(1618,136903090782365),(1619,103916131229862),(1621,126456924520550),(1622,8744238626131537256495),(1623,136902218064017),(1625,65591937326901093029019788),(1626,1121515067156136117),(1627,1080962878159519856),(1628,8929043885775195013239),(1629,126456051982451),(1631,8966135550998452994216),(1632,74961887138106424339185726),(1633,1139535513248047272),(1634,1117021358501781547),(1635,136351656632410),(1636,76473745618639724662497469),(1637,9335169500120178032760),(1638,9335151511563211907253),(1641,1080992560945946667),(1642,1135043457754038391),(1643,1080963428250927248),(1644,1053968764628787306),(1645,12215238719),(1647,74960116007477667930259518),(1648,1117010369157455950),(1649,9335147007963584495797),(1650,138550679920694),(1651,1982587),(1652,10201554968),(1653,1117024661198004336),(1654,1035927980054863896),(1655,12214820918),(1656,8855473044873370263623),(1657,139101174341777),(1659,1135033564296872055),(1661,1117010365802012700),(1662,1117024663345487984),(1663,1089975026022015142),(1664,76473745663672969002844328),(1666,136354877857850),(1667,510078448904709590268682559514),(1668,136355684073591),(1670,1116971880411979792),(1672,1135035757279698987),(1673,1080990362393010288),(1674,1040450275608486038),(1676,9335174031210079256727),(1677,13825433678),(1678,41377089716628090389841017484354486332),(1680,8855504605810728960144),(1687,1053968771004162154),(1688,85772310036615),(1689,8855000164164052926524),(1690,13892821131),(1691,1080990368768385136),(1693,118209782104209),(1694,1117021358435156071),(1697,85772310036623),(1698,53198934853679317580349574),(1699,13893034119),(1701,7784949388054045876253),(1703,9150512881256066572303),(1704,1117010365533331514),(1706,1117010364996706320),(1707,15906685155),(1708,132507057529020),(1710,14429913271),(1711,4612194984014454841361),(1712,79173092532240),(1713,128653062004760),(1714,9664684048),(1715,3800421136337515962385),(1716,134156727894211),(1717,72544182901655031775617067),(1719,1040438178900009098),(1720,599235523086565988750905950352),(1722,74962256217145972794523792),(1725,9297861642867312123931),(1729,85770296336442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16de3608bed0d75 0x1ebc26a85fd061d 0x31c01783cb1586 0x88c05d45bb9166) (w 0xdda05dc0ef01e6 0x27ac380812718a2 0x74c2d7830715fe 0x16401584cd0dfa)) (q (w 0x70c41984d913fa 0x24cc1bb4307805e 0xac12683cb0406 0x13644fe889b00b2) (w 0xbc0e188331166 0xac18385f28057 0xae2cb85bb1136 0x18fa017c80b0f01))) (q (q (w 0x1ae202cc61d0246 0xac2de41c38a92 0xc1e3f986a8849b 0x1b0435c867f0c79) (w 0x17142df876086ef 0x1c8c57887408797 0x35ec3a045978eb6 0xd361a6833c8b5f)) (q (w 0x1b6c31f88d70da9 0x1ce22ddc6cd0da6 0x841ed45f39a66 0x16bc2cb45fd804a) (w 0x1b9c63986ee8b2f 0x16be37486410dc6 0x1a5e2df85c10ebd 0x1bc639085450e31)))) (q (q (q (w 0x1bf635485530dc9 0xc3a380c02b13bd 0x3543d083db0bfa 0x1cae01687b88e4b) (w 0x22823bac2a11929 0x95c395477b90ce 0xfc42e187210c4a 0x1e0639186df07de)) (q (w 0x1912142c2851ab9 0xfb456586250246 0x19223c2c6df07e2 0x16ba3c4c6290246) (w 0xac4de47a39596 0x1a5c0168cde8f4b 0x27e416847a78056 0x1b8c14b85f28f73))) (q (q (w 0x70e0e187588be7 0x23ca3ecc02b0002 0x352c4d0477b8ef6 0x1ffe3ea8aca8fe7) (w 0x1ec4267851f0851 0xb44bf4805971a 0x2844326480b8056 0x219e2d98b7c9067)) (q (w 0x316a43ac7ff1009 0x10f419d48798056 0x140528ac48677 0x21fe0c988b490fb) (w 0x22162de85530d65 0x17342b8887d0f6d 0x21f61d983bd0a2e 0x226e43a86971015))))) (q (q (q (q (w 0xac01686970b79 0x152413186ae915b 0xac19848b38e42 0x107c2118b1c8663) (w 0x24ec1cf8b9707a6 0x33ac0e184ab0662 0x22cc13186970822 0xc3a44dc8751136)) (q (w 0xf6c5c687251a62 0x3f4099430f81aa 0xc3c08e81190bfa 0x151437248b381aa) (w 0x22cc3cd48b58dda 0x212c2ef83a9115a 0x21d43eb889b05ba 0x226e43a84110be6))) (q (q (w 0x21d401586970a45 0x108c51d8310915b 0xccc49d8b97083e 0x1e6c67584ab100e) (w 0x104400088ad0fb2 0x226c43a86970fae 0x43d348cd8056 0x226c466802b0d2e)) (q (w 0x10e244dc8750fae 0x2a6c45948cd872e 0x226c45684d50f36 0x234e1d48210919f) (w 0x22b246ac1d51185 0x1a5c00084d50f36 0xac467889b10ea 0xe5c28f8b949137)))) (q (q (q (w 0x136460c81510686 0xac39b802d0872 0x108c5d5856c8687 0x2a34143451f883e) (w 0xac29148ad934a 0x233e683871a8a47 0x235e3aa83e10c9d 0x74c61c82491785)) (q (w 0x233e14b88cf11ae 0x3e432688a10c9d 0x13543d18297119e 0x2a023d1c411171a) (w 0xc4424383050a16 0x107c211851f1596 0x137460c87a3119f 0x1e8e015889b10ea))) (q (q (w 0x236e2b984dd02c5 0x29ec56548df8a16 0xc3e06a830f07b6 0x23a638c85530d5d) (w 0x3472477c9051159 0x24163eb8411171a 0x23bc44d87a310ea 0x226c43a87d70822)) (q (w 0xa5c37e48ef8f46 0x148c352830f11de 0x2944c445238f46 0xf5c1f9851b0dfb) (w 0x17042e186e887e7 0x148e43a85230f47 0xef442584610ad9 0x2a5c285816291df)))))) (q (q (q (q (q (w 0xc4428f8487060a 0x1374477842905ea 0x2e3443e8b7c82c7 0x2f642558cb690fb) (w 0x23be13984e10576 0x4fc484c0fd15f9 0xb4c47784d917ce 0x2e42c9858f051e)) (q (w 0x1474139827501a6 0x2b2c4568a970f5e 0x58c43e841f0eea 0x1f5c20887b10872) (w 0x226c29186a510ea 0x15b4231851282c7 0x145413788d290fb 0x22b62e685710a26))) (q (q (w 0x15b45c68323050d 0x23fc5c848d3934a 0x154c2fb48ef84e6 0x233e26e88ce91ff) (w 0x104446784d511ad 0x58c2e0871d1136 0x352c428490b90ea 0x21d42088b8d0c9e)) (q (w 0x24242f349338056 0x2e415280d305a6 0x9d41e98cb70752 0x2a5c18c87af04e6) (w 0x14bc4998acb0872 0x170448588d3077a 0x226c43a852302c6 0xef443e83d282c7)))) (q (q (q (w 0x13542f945238766 0x17ce0b188750822 0x21d439d85c11209 0x58c2f986e3052e) (w 0x77461c45f39136 0x2e5454b86050492 0x17cc20f8acb0872 0xa5c43a873b1136)) (q (w 0xbd22f9c1630dc6 0x233c2918b8d0f62 0x22dc324487d9136 0x221245bc7d70822) (w 0x2b2c21c8323177e 0x1cdc469851d116e 0x17043eb802d10fa 0x17cc43a81630e76))) (q (q (w 0x165a0b1c02b1136 0x58c2f9c41109aa 0x270426a875a90fb 0x121c46f488599aa) (w 0xf6c06a88850a3e 0x108c5658311060a 0x1c8c016887d083e 0x58c3b085c90e82)) (q (w 0x21f60b186ef10ea 0x10445c687f30ca9 0x26ec36047f38e82 0x1f5c01686a5061e) (w 0x21f43a987610b92 0xac43a81630dde 0xac000888490fb 0x17cc46787670b8a))))) (q (q (q (q (w 0x21d43b08741005a 0x17ce43e81630e46 0x1d9a3f9c02b0fe5 0x19446a487d8796) (w 0x3f42eb80331832 0xc3c06986c10fb6 0x18443d787530ec2 0xf4c1d4841f172a)) (q (w 0xac56584390632 0x17cc0b188750fe6 0x17ce3c2878082c7 0xa5c0e985771871) (w 0x133c2d7826311ae 0xfc420884dd1832 0x58c26a85f307de 0x95c3c142638056))) (q (q (w 0x1cfc31486e30c92 0xfc41f7802d04c6 0x98e0b1815d02c6 0x177c2f9c3a913c1) (w 0x13342efc2dd0be2 0xfbc2ef478187de 0x95c0918c588bbf 0x1ba43af86310c9e)) (q (w 0x30642bb8c888f07 0xac58484d901aa 0x1e1450585f28f0b 0x1b942a2880a8be7) (w 0x177a3c2c83b0dda 0x1e141f887830be6 0x1caa2efc78107de 0x1b8c32482570246)))) (q (q (q (w 0xedc2ef873f0c52 0x58c1f7883b07e2 0x98e0b1815d04c6 0x202c5cb8aed0fb1) (w 0x306414284cf0d2e 0x1e9a142c02b09ba 0x1cfc2df8001099e 0xfbc3eb84d5050a)) (q (w 0xa16015826302c6 0x1c8437885bf1015 0x1e6c40545df8e2a 0x1d622f9c02b0002) (w 0x16fc266865307c2 0x177e2ef85f30d2e 0x1be426684af0e71 0x149c23f847d0e76))) (q (q (w 0x164c2b187b30a52 0x43598253112a 0x1cdc2df829d0a8a 0x177c39f86290c92) (w 0x5744758285068a 0x10441f783f104c6 0xac0b183df0fae 0xa162a2874c84c7)) (q (w 0x230a23ec1e31721 0x9c41e8447f80d2 0xb442e89dc8a53 0x94c36045df8caa) (w 0x1d842a280010f66 0x135426687530796 0x18dc2ef86ef0b2e 0xfbc1f8815d0ece))))))) (q (q (q (q (q (q (w 0x98c0b183df0822 0x154c36041638056 0xa540c9828a84c7 0x1b7c59086450e36) (w 0xb44e088328517 0x35458245978056 0x10e22efc6a507ae 0x1be620e85f386e6)) (q (w 0x306426e86f1190d 0xa2e015871b0516 0x70e66387010385 0xa54395c5450ca5) (w 0xb42b0878190c6 0xac20547838f36 0x70c015818c8817 0x3541cf828b0f22))) (q (q (w 0x10e418c87af07a6 0x1f0418c8a44831b 0x1fb4208818c8387 0x1d2a0c6c163084a) (w 0x171c390428b9a7a 0x3e40cd47858dbe 0xac2e386530eb2 0x66c50886408337)) (q (w 0x171c371419b8056 0xe7c2ef47a78e7e 0x104426782dd0336 0x30ec374419b884a) (w 0x1e9c0cd85df9092 0x6360b1818d0f0a 0xf5c58280a50a35 0x1fce5278b0e8337)))) (q (q (q (w 0x31e2142c2850ebd 0x13342ef48338056 0x21d60c688331093 0x1e0e2d685890f05) (w 0x1e0c07c872b0275 0x13543cd88b501aa 0x58a395c875031a 0x18a2395c72b084a)) (q (w 0x70c39d8c1915f2 0x1fb401684cd09b2 0x1e0e01581630842 0x1e0a43ac29518ad) (w 0x1cac39f86e30f4e 0x354660472b831a 0x10e43d78589005a 0x58c26a87ed0056))) (q (q (w 0x4943024783831a 0x109421c8649172a 0x21243c186e3083a 0x6360b1818d0e56) (w 0x15b2395c32314c5 0x6343c1c52b1412 0x1fb40b1418d82c6 0x316a442c7d51093)) (q (w 0x201e0158791100e 0x1f6444ac19312b9 0xb44038cdf0b2e 0x1c722cbc02b0f22) (w 0x1d523ecc7210b8a 0x1cea403c7590b8a 0x225444dc73f0b8a 0x30642cb87d9100e))))) (q (q (q (q (w 0xe7c28a8b71087a 0xc6406a83d30422 0x3334352843913c2 0xc4416e42118056) (w 0xbc417785130b2f 0x22141088848912b 0x8460c681630822 0xaa42d182a91ab1)) (q (w 0x21261088163031a 0x844154868f05a5 0x8460b1818d1092 0x3544f080c706e1) (w 0x1c5c0c686a513c2 0x8460b182110a66 0x8420cdc5970335 0x1aca108c163084a))) (q (q (w 0x284432743438686 0x284432945338056 0xd0c41985330b8a 0x10e418c83d3073e) (w 0x1fb420884d50f36 0xac0b18211099a 0x1d442e2874c8687 0x58c21283428a67)) (q (w 0x17141c0860e8687 0x2a6c2668b188b2f 0x63410884d90686 0x244c17a421182c6) (w 0xb741ab848708c6 0x8e46618a8516fe 0x15b44a588ad04de 0x634108852b1056)))) (q (q (q (w 0xfb43f6418d82c6 0x58e0b1818d0423 0xb5a0c6c78d0dd1 0x58e1e0816312a6) (w 0x20ec3b385c70ddd 0x134c3c789c08687 0x1b2436984cf1a0a 0x1e360b1834308c7)) (q (w 0x58c208886b0d85 0x1fc42de478d8f1a 0xea46a145bd8056 0x20ee08e8b090232) (w 0x16f63eb85bd01aa 0x16f23b8c3b30ee1 0x13541a181631a0a 0xadc56445bd8f1a))) (q (q (w 0x58c2de86cc8f1b 0x133c16e85f08b7b 0x2bc407b88050232 0x1b4c36486cd0822) (w 0x79c3bf45f182c6 0x1f3c3f182d505a2 0x15242f889c1131e 0x1b642df80430d4e)) (q (w 0x1b3436486d30db6 0x17c601585bd02c6 0x1dfe5cd899d09fd 0x187234bc69710f9) (w 0xf7c1f887b304a6 0x1b4436a86a70f62 0x1a5c021879b0db2 0x58c2de84cd0056)))))) (q (q (q (q (q (w 0x17c426a87710852 0x1a41b345bd971a 0x1b7c37385fb0666 0x170c37145f18056) (w 0xfbc43348058e82 0x19aa424c5bd171a 0x163a291c3ef0a46 0x2df22c7c4ab0b82)) (q (w 0xfbc5c688490a46 0x5442fb45238b7a 0xfbc3ff45bd8c0e 0x102601584089093) (w 0x27043e78d5d183d 0x1b642df84cf1a0a 0x1b2436986db1832 0x219e01584d302c6))) (q (q (w 0x17ca435c3f10871 0x212443345f387de 0x21260b186cd0a46 0xcc41cf833b1289) (w 0x1b2436986db0daa 0xcc642481630822 0x2b2c243830511b5 0xfbc28f83110a16)) (q (w 0x1e2a182c41f0846 0xc1419843118492 0xcee0b186cd0a46 0xcc60b183310d99) (w 0xfbc5658a3b07e5 0x1b4c199802b0822 0xcc40b182dd0d92 0xcee29189310676)))) (q (q (q (w 0xfce3d185cb0ddd 0x2b2c445851d1431 0x1ce4498841107de 0x1d04424873b0b82) (w 0xcc629183310676 0x23f40eb89c50bc1 0x864293858d08ee 0x135412a88f70da2)) (q (w 0x1a9c3c98549049e 0x16fc36286cf0cbe 0x75e36a86db0db2 0x75a10cc4d90661) (w 0xc543618411099a 0x135419841d79596 0x5740eb8a9b1166 0x1b243eb83310a46))) (q (q (w 0x11fc36841d782c6 0x135435385f91646 0x2b2c00088cd0faa 0x1b24198852302ba) (w 0x58c36d86d90b7e 0x8640eb802b1832 0x86612784b883af 0x154c36187f112d1)) (q (w 0x11fa12ac02b0d4e 0x24bc15d8c191646 0x234c54b852f04e6 0x23342f982870bf2) (w 0x1f5c36886a704aa 0x107c0b186c90db6 0x148c1f78acb060a 0xc3a12ac1d70056))))) (q (q (q (q (w 0x95454d8523060a 0x1aea0ebc1d707de 0x86212ac74d02a2 0x1e4451b421988ee) (w 0x1b34208819b0da6 0xac108841d0842 0x133410c86d48337 0x306426a86d102a2)) (q (w 0x1b642e3854909b2 0x86601586c30d4e 0xc16295872b0ad9 0x66c10887ed0432) (w 0x8660b181d70d92 0x1b5459185c5118d 0x1b242fc86d9099a 0xac26c8c1902c6))) (q (q (w 0x25245428b66861f 0xc3c29580dd1056 0x86446684d50da2 0x75c3f682110336) (w 0x1be20cdc1630d92 0x26a430542198422 0x24841b8430f8e9a 0xcc61f78782862b)) (q (w 0x340219dc17b0f2d 0x171c231447f8472 0x2252231c6d90d86 0x1b2436983331476) (w 0x1e2c60c44b98056 0x23da285c02b09ba 0x12e428e850b1a0a 0x171c02c861d04ae)))) (q (q (q (w 0x118c36a86d90d86 0x108410887ed0386 0x1b343c881d70822 0x70e0eb842502c6) (w 0x118e015858513bd 0x1b5423b88cd10d1 0x1fb426a86d1099a 0x1b6436181d70422)) (q (w 0x1b520e1c1630386 0x1b6400085c50432 0x66c0e181d70056 0x1b1c0eb833102c6) (w 0x1dc45d2416382c6 0x1d8a0cdc1631342 0x1afa0e1c5490a9e 0x8660e186bd0a86))) (q (q (w 0xcc6565815d14bd 0x10321e1c02b0785 0xac1e3440d8056 0xf1601583c4878f) (w 0xd921b1c02b06c5 0xac1b043658056 0xd9e015836686c3 0x249225cc02b129d)) (q (w 0xac514450b8056 0x148e01589ce8a3f 0x2fca19cc02b0671 0xac50845858056) (w 0x172e0158c868b1b 0x3062118c02b0461 0xac1b545f38056 0x197e015897e86d7)))))))) (q (q (q (q (q (q (q (w 0x6fa37cc02b12ad 0xac4b241bf8056 0x26e015809a8e57 0x10a000c02b0001) (w 0xac22540438056 0x29e453b819a8057 0x1c2c39783ef134e 0x126e246849a8897)) (q (w 0x10229cc26f0a71 0x10e404b83ff0036 0xe6c6108405023a 0x1e0e0328c2303ee) (w 0x99435e887f0dad 0x13343ab85b105aa 0x1a843c184cf0e9e 0x126a3c1c4d109a6))) (q (q (w 0x5142468273130e 0x2a2c2b7448d92b2 0x10dc3fa826f05a2 0x1e0c27b84f503da) (w 0xb64488448d891a 0x170c3b282d994c6 0x1236385848d0dd6 0x35a227ac33306cd)) (q (w 0x12fc17a878385ca 0xce225fc92b0a56 0x16b41e247a389a6 0x1ccc2e186e0878b) (w 0x1d4c2e186e49093 0x21a65bc89b890cf 0x8344c6487d87de 0x1c442e186dc90ff)))) (q (q (q (w 0x222e20b87a4910b 0x16b444ac0bf078d 0x10dc27b82d4915b 0xccc44544f7910a) (w 0x16c468881b89117 0x12fc27b8a549167 0x12fe43e856907fe 0x13de4dc852f197d)) (q (w 0x1b7a25fc4bf0869 0x10ca43ec7230b86 0x14b44b184bf07f2 0x12fe24684bf07f2) (w 0x22de2d6898b1095 0xce2463c5c30eb5 0x170c0e585b11166 0x282c0f7851a9167))) (q (q (w 0x194034811d0c22 0x16c419c85c31166 0x7d465f41ef90fa 0x13fc0f785f10986) (w 0xce417d852f0aca 0x2de4269887d1372 0x20142d884d1099a 0xfe426788671092)) (q (w 0x10e44518357091a 0x75a0f7c4bf110a 0x12fc44281ef09a2 0x3e460541d7891a) (w 0x11d445b886683df 0x219c17d852d0ada 0x16cc43e89b71092 0xe541c5843106e6))))) (q (q (q (q (w 0x221425f848d03ae 0x5ec26484fe83af 0xc4c39441f58286 0x130e06a80d10627) (w 0x159601280190659 0x16ce295841d10d1 0xfbc2b6848b0fd9 0x16ce29587830b66)) (q (w 0x58c27b885316f5 0x126c2688b791096 0x123425f85b303ae 0x15a444c8cbe8937) (w 0x2de461089b90a5e 0xfe424685b303ae 0x126e25f849b07de 0x6e225fc5ad078d))) (q (q (w 0x170434344f78b62 0x9cc13785f1996e 0x21a626e84928e53 0x22ce11584db1849) (w 0x10e445bca5d0fd9 0x1792467c70b086a 0x47408c80ab009a 0x29a40638a3911a7)) (q (w 0x30d41fb822b184a 0x92461c48d58386 0xcc246bc1d30ae2 0x89413c43318e16) (w 0x236e066811c84f3 0x24246fc4dd0671 0x179402a81eb00da 0x10429c80cd1972)))) (q (q (q (w 0x297c17a839d0406 0x1ec421c8a6911de 0x8ac612870b07de 0x70c61a88d51166) (w 0x2c9446f48b389c6 0x1bac1158c250b72 0x23de46a86331166 0x19441f783310869)) (q (w 0x22cc37543318246 0x235431988f70662 0x70c61a822b184a 0xcc6267875c8387) (w 0x70e1158c250386 0x133c43983ef119d 0xdcc4d588509167 0x22cc53c870b0716))) (q (q (w 0x2146267887307de 0xf5c1d984df1445 0x214422589a701aa 0x21cc2a883ef1166) (w 0x70c35e84cf0e9e 0xe2421687fa8897 0x97c5e3857090a3 0xb540d487f49167)) (q (w 0x233e132882303b6 0xeb246ac2651ae1 0xed43fd87250156 0x112c38587af134a) (w 0x70c35e80d507ae 0xfbc21c887307de 0x49c3b943b590e6 0x29d2392c5ad07af)))))) (q (q (q (q (q (w 0x183446684350fda 0x18cc26e86a10e4a 0x15cc375824904d6 0x70c35e870b177e) (w 0x235c36b4725876a 0x1d9432886eb053e 0x1a843f68acb0b9a 0x1c2c0e0843513ce)) (q (w 0x70c35e844b0eba 0x18ca3b9c3b5090e 0x92413582c9024e 0x70c35e85b90b5a) (w 0x308c0dd48d783ba 0x914587814b0d42 0x1af42dc81dd11ae 0x173246bc60d0386))) (q (q (w 0x1dcc46b86eb13ce 0x112c3ae870b0e4a 0x1c961da81c30d7a 0x91458781610731) (w 0x70c35e844b1752 0x35ba3b9c725076a 0x46408e88d7809a 0x247416348f784ca)) (q (w 0x14fc3fa87ed098a 0x2c3c2b7815b0d42 0x228c1ff85ad048a 0x1d740ee8773081e) (w 0x23dc37581270896 0x1c2c0e186bd076a 0x1c9420186330c1a 0x18340ee81271336)))) (q (q (q (w 0x112c3ae85b90b5a 0x1bac39284030c66 0x70c35e83b511ee 0x48c30042c78e16) (w 0x298c32881d30eca 0x7041c88a0f0d42 0x18cc47b86eb058e 0x1c2c39284031146)) (q (w 0x1d740e186bd0b5a 0x1a82163c3b50896 0x48c43284dd0f1a 0x1d742d68c510ca2) (w 0x32c2f283b50896 0x1af4062863301a2 0x27bc36b440f8386 0x14fe1a985a6898b))) (q (q (w 0x2f0454b82f50fda 0xa3c262876514c6 0x1c2c164878d0492 0x1d740ee85b90b5a) (w 0x103c30681270896 0x1af416380c50c66 0xed42dc88df0386 0x2bbc1c88918881f)) (q (w 0x8a415184c5971e 0x314433388cf0096 0x76c16a87bd11aa 0x179420786eb04ca) (w 0xb1c06880cb018a 0x70c35e844b0e16 0xb1e1da84db076a 0x35721dacb631a75))))) (q (q (q (q (w 0x437585b9187a 0x1c9c0e186bd0b5a 0x774198440f858e 0x16b400086eb1a12) (w 0xcc616381c30d7a 0x2cec1da88d308e1 0x35468483310c1a 0xb1c39381c30d7a)) (q (w 0x34ec60688648663 0x2d8c0af8aa8876b 0x1a8c2f2444b800a 0x47408c804d0896) (w 0x103c1da80d51a12 0x16b400086eb0662 0x70c35e82c70e4e 0xb1e0b681b68387))) (q (q (w 0xcc600289f71615 0x93200bc2c7002d 0x1dbc04c42c78386 0x23408943b581de) (w 0x103e4ea8756811b 0x3ba225c59f09fd 0x2752238c43510da 0x136419c45e586a6)) (q (w 0x18ce15b86f88c03 0x10a351c3290081 0xdec21946f9909e 0x23443be472586c2) (w 0x21961c083648ee7 0xd8a436c3810e55 0x233e2fd89c30702 0x17ea468c32f06cd)))) (q (q (q (w 0x135c1a048d38cfa 0xb4361434186f2 0x16062c0824c91ab 0x26247bc2210b49) (w 0x65a47ec1a9035e 0x16ac28241978666 0x268c38145058b5a 0x24265788754920b)) (q (w 0x2012485c4d107e5 0x75c267875312da 0xfbc42483df07e6 0x2446485887d0686) (w 0xf0c26884cf09c9 0x24442e183df0b5a 0x75c1f788490742 0xf0e402834307e6))) (q (q (w 0xce22e1c8c70dcd 0xdec21748c78376 0x140453a8433100a 0x242c43e82fb0786) (w 0x170c26788671092 0xd0c1f981d7099a 0x201423a899e900b 0x133443385c3087e)) (q (w 0x2124485887d099e 0x170e1a183f303ae 0x66c5ce89ab0865 0x29e426884cf1342) (w 0xf0c2e181d70a02 0x75e1f988850686 0x177a1a1c4db14d9 0x171c3b143c389a2))))))) (q (q (q (q (q (q (w 0x17240fc43f38dd6 0x172437545c38ffa 0xe8439d47fd8eba 0x20165b085c90e5a) (w 0x212665b85c91699 0xe241c383430b85 0xd6c0eb84d10872 0xffc2ef43438786)) (q (w 0x219e1a184d10787 0x21f63ac85c70dcd 0x221631c85c70fb9 0x170e1ad83870b85) (w 0x7e42e486dd05e9 0x242e05f8ab083f3 0x7e4488c2eb14c5 0x13442ef83f90b86))) (q (q (w 0xd0e433834303ae 0x1cea282c43f0a09 0x1cb22e1c6e30b92 0x1b82433c6e10b92) (w 0x228c43e48419082 0x228c3c249138e06 0xfca48ec3430de6 0x1bfc451448d891a)) (q (w 0x249637285c70ea2 0x2400780131109 0x171c6a78362910b 0x24d64e183629267) (w 0x244c3d383331266 0xd0c1fc891d099a 0xce41cd838f06f6 0x2492489c5b109a6)))) (q (q (q (w 0x5403484cf063e 0x2400780130dee 0xe6c1bd891d06e6 0xdb42d884d30672) (w 0x162c42685c7071e 0x244c271839503ae 0x187c05f86a8909b 0x18d405f86be9227)) (q (w 0xc1a489c9130b8e 0x25b43d343078aee 0xf7c47589251082 0x15de44283430f0a) (w 0x15da492c42114c1 0x12340eb8925099e 0x1bec4b68caa8aef 0x228c00486f7099e))) (q (q (w 0xfbc24683df123a 0x21340eb89110aee 0x213421b448d8aee 0x1d442e386e48aef) (w 0x244c25989e08b8f 0xbec26983c7017a 0x210426782dd0b8e 0x10941088401099a)) (q (w 0x1e1444285770fda 0x16b424685010936 0x12361ef834303ae 0x16ac495866311c9) (w 0xfe40fc842107de 0x75c24683c30bbe 0x1b942e4874c8aef 0x1ff44b684dd0cc7))))) (q (q (q (q (w 0xfbc43383df0aee 0x15de199848d0bbe 0x1ba23c2cb95086d 0xce41998343119e) (w 0x10843c285b10aee 0xf0c0fc82eb03ae 0x213624685df07f2 0x10843c2818509ed)) (q (w 0xf0c0fc82eb03ae 0x1a424685df07f2 0x21342e4860b19a6 0x7e421082eb0f0a) (w 0x12640eb83c307f2 0x177c2d885770672 0x118416e4577891a 0x12342bb85c2909b))) (q (q (w 0x1b7c2e4871c8aef 0x135433148cf8686 0x1ff42e1896d1223 0x17243aa84bb1256) (w 0x10841f7886707be 0xf0c2ef83f903f2 0x1234467857703ae 0xe0418f89109227)) (q (w 0x1e1419c85fb1386 0x219c1a185b109b2 0x75c21086e905d6 0x177c1fc81f907de) (w 0x233c2bb86e70786 0x10d21e1c913091a 0x1164331448d884a 0x13943924459887a)))) (q (q (q (w 0x1c9649a83388aef 0xd9437389c30c01 0x244e1a185b1085e 0x1da40c489c30371) (w 0x16c426c89d50672 0xe04489491d8686 0x233451f85fb05ee 0x75c3f6841d02c6)) (q (w 0x1ba436e83c30686 0x24961e184350dc6 0x198c48e881b0dcd 0x219c37485fb0702) (w 0x1c9248ec6e3124a 0xe041a185b109ba 0x1b9c19986e90bf6 0x1c9648e86e309aa))) (q (q (w 0x2a9248ec3c30869 0x75c48e87ed0b32 0x24ce36e85df0786 0x24cc272c4e51225) (w 0x249437183430e4a 0x1c9637485fb0702 0xe04371834309c9 0x2732272c6e90bf6)) (q (w 0x121c3f68a1b1366 0x211c29584e509aa 0x177c1e181d70e4a 0x2b92392c9250dba) (w 0x81c1464913919a 0x1b744898724851b 0xd82392c1d70786 0xbdc1b0492585f6)))))) (q (q (q (q (q (w 0x14044928867147e 0xf0c48985fb0702 0x107436e832f0dd2 0x13921b0c72503ae) (w 0x114c1b087fd02c6 0xf0c36e89130686 0xd0c1a6891103ae 0x29742bb434d8e4a)) (q (w 0x211c19e84d5065e 0x1c941a581f90646 0x1b7448983431782 0x177c1e1834d0866) (w 0x1a41b141f983ae 0x18021a6c333067b 0x10bc1b2875500d2 0x244c30585c30b62))) (q (q (w 0x17240eb83c30e0e 0x118c3aa436183f2 0x211c3fe880509aa 0xd8417d8663090e) (w 0x170c3f684110bbe 0xf0c3838867123a 0xd860fc85c903ae 0x239423a848708b1)) (q (w 0x1fb42ef85ad108e 0x17241e18707083a 0x10be0eb891d03f2 0x129a22cc4751745) (w 0x159c51a44e591a2 0x212425e84e5034e 0x1a422e814b1166 0x10fc3aa84d90672)))) (q (q (q (w 0x182c2d885ad08b2 0x198c3fe83c31226 0x177c2488475088e 0x1c1c0eb891d0fda) (w 0x1aea0d3c1f90b92 0x13640d38339184e 0x16c423a89a30eaa 0x198c3fe81f90b92)) (q (w 0xc4c2b28bf8834f 0x10942ef82690986 0xdec3e083c31226 0x172438387ed06c2) (w 0xd0c0eb891d03f2 0xc4c18786ba8627 0x16c426c833911b2 0x10bc0d385731226))) (q (q (w 0x219c0fc85c90e0e 0x69e0eb83c30bbe 0x69c3aa83330a3d 0x7e42e485c30822) (w 0x247421787fd100a 0xc3e199842a834f 0x1ff40d384d50eaa 0x219c2e18411085e)) (q (w 0x69e0fc85c9123a 0x11240c0801d0079 0x121c4238573065a 0x69c17b82fb0cc6) (w 0x244c1b0837b0f82 0x24743f685df0786 0x7e42e4870703ae 0x2974531401d90ce))))) (q (q (q (q (w 0x24743f6801d02c6 0x177c0fc85c90e0e 0x268200ec34303ae 0x133c1e183430faa) (w 0xb64420403d803a 0xe841cf81d7007a 0xb7c37b403d803a 0xe841e1803d0303)) (q (w 0x69e3ea8ae4807b 0x7e600e83c303ae 0x7401e849b110a 0xb662778432807b) (w 0xf601e86fb03f1 0x1bea0fcc4cf0039 0x10443f687030e02 0x12dc24584f90866))) (q (q (w 0xc4c51382d88627 0x75c1e1801d007a 0x14d44c042d98b56 0xcb626687028627) (w 0x1bfc0c086fb1036 0xc4c219837b173a 0x126c01e85048627 0x1cda1b0c51d003a)) (q (w 0xf42d583610e02 0x163436943618822 0x13341b0864d0e72 0xc4c208848d007a) (w 0x75c1e1801d05b2 0x7426783c30ada 0x2e8c21f832c8627 0x20f437f818105f6)))) (q (q (q (w 0xd8624284750ace 0x1fb437f89050301 0x12141b084cd0b42 0xb6418984750916) (w 0x741e181d70936 0x1334380887c85b3 0x7401e85ab0822 0x1682189c2d90f4e)) (q (w 0x74189843309de 0x21f2189c1d70786 0x133c26685c70cb2 0x16b42d583130a3a) (w 0xc4e16c803d003a 0x29243d3881b1081 0x22142198b9d06f6 0xfcc0eb83c3003a))) (q (q (w 0xb6443e85c70626 0x21020fcc1f905ba 0x1e9c0b1833317de 0x16ac43e81f90822) (w 0xc4c1f9803d0686 0x7600e84cd05b2 0xf600780130029 0x233c1a186f3034d)) (q (w 0x760eb83c3003a 0x9320ebc5510499 0x34453741f9803a 0xb401542d9800a) (w 0xc4e2c087148057 0x10a1a1c5c10e45 0xb5413287310b7e 0x43c1dd81f70e66))))))))) (q (q (q (q (q (q (q (q (w 0x12c2624043815e 0x1f8c3e582290cce 0x2cec0ed8265168e 0x1ccc2e080010df2) (w 0x1bdc08781550776 0x10e05780430e5a 0x640578809021d 0x19e2061c0c3023a)) (q (w 0x1cc4000881f0b8a 0xb440ed826102ab 0x1b8408782e705a6 0x189c0908647024e) (w 0xd8602186030186 0xd8463382611521 0x191c0878b2f023a 0x189c09381210dc2))) (q (q (w 0x10c30180030186 0xd865e08a0c8187 0x414385730862 0xcc026804900ee) (w 0x303439987cb0b82 0x189c09086470552 0x10c30186f71012 0x5f43e9872d0186)) (q (w 0x30e13082d502fe 0x21c42786970df1 0x2ee432381210c4e 0x10c30180c318ce) (w 0x98412d81548087 0x10c16982d103b6 0x2b2c1a44043821e 0x10c05740879726)))) (q (q (q (w 0x2160428cb28087 0x26d2061c221132d 0x9e42b9415584de 0x2ac1d542798ada) (w 0x320443d87ec8693 0xeee0a38c96873f 0x1a9a1a4c3b30691 0x35ac59143c3805a)) (q (w 0x9321f9c1bb037a 0x1e6c3d9442b8b7e 0x10be35f85c50d6e 0xdf61bf837d0bc1) (w 0xb4c168817b1779 0x10ce0ee894686ff 0x7e2223c8f30d81 0xd0408d4459857e))) (q (q (w 0x2b5422ec4370683 0x121626d811d0872 0x47424283cf08b9 0x103439d445d8872) (w 0x3dc1af84110b56 0x10dc22e811b0e3a 0x10321afc37b00ca 0x226c25f835d86ba)) (q (w 0x16ac1f683ff0e5a 0xd72242c3df0822 0x1cb41aec3c70b56 0x1fb434b873b07de) (w 0x1c7405e80f7090a 0x1c1c22e811d0236 0xf7c20885ad06f6 0x109414386968917))))) (q (q (q (q (w 0x1a5a25fc4370e0e 0x130e38383ef0422 0x243c35d815107e5 0x1dc34f874d0bce) (w 0x137c26d84d70606 0x2cfa1f9c70700e6 0x46427082dd09d6 0x1dcc10780fe898b)) (q (w 0x259c3ae84c509b2 0x1c7439d845305f6 0x1fa262c11913ae 0x98441b8cb719e6) (w 0x13143a684dd1ade 0x275c08c86bb185e 0x1c7424280bd017e 0xd7c00e85b107e6))) (q (q (w 0x122c261872d07be 0x1fb42008631097e 0xdec21c8707086e 0xd7c07c86d486bf) (w 0xdec39d84bf0c9e 0x1a7c33f875486bf 0x1c72242c4df09ae 0x1b5407c848506ba)) (q (w 0x10442d68119017a 0x1cb439d864f07be 0x10dc25f87610986 0xd761bd843906be) (w 0x1df417d88ad0d75 0xf7c26a84d90e9a 0x18c421b84c30e5a 0x242438e84390806)))) (q (q (q (w 0x10dc39d84110e3a 0x3fc41b80a9090a 0x3dc25f864f0daa 0x122c1ae8115009a) (w 0xd7c34b84370ec2 0x721aec37b0872 0x306c3aa435f9132 0x122e199873a890b)) (q (w 0x130e0d8859f0991 0x21e2262c0651185 0x94c30744c98a9e 0xf8c44a44e58bda) (w 0x13be2a581c287c7 0x16fc3ae849b0ec5 0x12403144f98b82 0x1fd2031c0970132))) (q (q (w 0xb4c168817b044a 0x14162128436812f 0x10745ca8b1705a5 0x1596266873a8a3f) (w 0x3b4078832911f1 0xfec2008a928aef 0x159623b85648b87 0x9322e3c54d0385)) (q (w 0x171c12645df99ce 0x17961a585e48c07 0x93415bc2b711a9 0x1546a24627803a) (w 0x83452340558006 0x198e498824c8cb3 0x19e60b9833b1469 0x1abc33fc7fb050d)))))) (q (q (q (q (q (w 0x97c20c469f8d5a 0x9ac20185728833 0x1c960f382d48df3 0xaf434584df1885) (w 0x1343ef468b805a 0x994447802d1522 0x1ce62d88001023a 0x21c466b8469120d)) (q (w 0x51465382c10186 0x1a6407e80530fc6 0xb5436386c90fbe 0x223c39c80d103b6) (w 0x16c40008265005a 0x1b2440b87de80a7 0x14c01680d10196 0xf0c15b80530232))) (q (q (w 0x14e26f868b182e 0x1b22234c8a30ae5 0xc2029c02d00a6 0x2eb438d4031879e) (w 0x136426f871d0e46 0x2f4416781cd051e 0x147410f898d03be 0x9141218c0302ae)) (q (w 0xb52345c00104ca 0x1ce6000826503be 0x13bc3d3c0530499 0x2fec29b852f039a) (w 0x57c0ab8c0f0e32 0x73639c800104ca 0x87c2b7832710d1 0x9940f188a51166)))) (q (q (q (w 0x45d780a50de6 0x413281cd05aa 0xb520e6c4df0d16 0x413284db12e2) (w 0x6a415c421f804e 0x33fa277c82305aa 0x7c40f581db10fe 0x1a2e5d7826505aa)) (q (w 0x14ac34747398002 0x1c1c25587028f67 0x16442088437088a 0x15442e545918b26) (w 0x1b6c3ad87530e66 0x24c426d83ef0b22 0x135c2b78b2b0a3a 0x23bc1478cff02fe))) (q (q (w 0x1ce40ed82d51206 0x87e0008265043e 0x5cc2c8c1a91319 0x9140ed821d05aa) (w 0x87c00082650486 0x33cc617898c843f 0x5cc48147399046 0x8742c847fd85aa)) (q (w 0x9940ed82d51046 0xa2407b810c8b23 0x2b2c2be828706aa 0x228c05c87230562) (w 0x83c59583f907fe 0x33fc0d4817f11de 0x76c48187fd051e 0x213c36486f304ca))))) (q (q (q (q (w 0x7fc00081cd043e 0x7340008c1519ae 0x4343fe8bae821b 0x4360e6800104ca) (w 0x1c7c38985c70625 0x1734232898507de 0x27c45fd82290186 0x1a2c41185910352)) (q (w 0x87c08681db05aa 0x14c0008265039a 0x30bc27781da821b 0x1c742e08723039b) (w 0x136c4f8421f84ca 0xac6132872505aa 0x87a0e6c2650399 0x2ebc12180270562))) (q (q (w 0x20c210fc10d04ca 0x33cc158ccb70b8a 0xc4e34b8823185e 0x13be15381eb0bc5) (w 0x4341898591043d 0x87c0ab87fc843f 0x5fc16a459184c2 0x164451a8b2b0e27)) (q (w 0x1c722c8c261028a 0x1fec25f43438686 0x1c4433f44bf8e0e 0xfe41a184bf0b82) (w 0x4342c888ef0fc6 0x28d225fc261028a 0x167426d84d718d2 0x1f9c3fd84370422)))) (q (q (q (w 0x14c451a459185a2 0x5cc2c882f309ae 0x1c3c130814505aa 0x28d233fc5c50d2e) (w 0x1ff426385911332 0x135c3f58d5d113e 0x1a5c33f870709be 0x50c13084bf0fb2)) (q (w 0x12fe10f810d028a 0x131e617880d1061 0x1fb422e806507e5 0x32dc3f387ef0862) (w 0xfce34b8c2f0e0e 0x12cc22e83030abd 0xb7421887ed1182 0x1f9c26d87ef0d1e))) (q (q (w 0x1c3c263883105a6 0x30bc1f985c51996 0x14c3ec869709ae 0x240a181c4bf021a) (w 0x87c48143f389be 0x12ce1818265097e 0x2fec263c5371999 0x28d22afc26517a2)) (q (w 0x157a15cc0070572 0x12fc25984d909be 0xfcc1a144b38606 0x12fc18182650966) (w 0xb42086c10d043e 0x1a1a10fc25b194e 0x43212dc8310b7e 0x13e43b2430389a2))))))) (q (q (q (q (q (q (w 0x21546178bfa87e7 0x12ce181810d0fa6 0x12fe00085bf0e41 0xb5416081ed17f5) (w 0x12fc13287d303b6 0xc0c08684b30e46 0xea406783dc821b 0xa8c67143038612)) (q (w 0x17e42c386088613 0xdb61f3836c8967 0x7225fc52b0a25 0xbcc29843138626) (w 0x14c62e4878c89f3 0x1e1a2afc7290039 0xb444b4587857a 0x10b6178842c8b23))) (q (q (w 0x268202ac14300a9 0x1eac02945c985be 0x1ca64ba80528cff 0x243a335c2f10cd5) (w 0xbc43b84787800a 0x60e0c181f48ee3 0x11620fac54d0b01 0x15341e34581805a)) (q (w 0x170e20185c28f1b 0x158a3d5cbdd00a5 0x171433647fd8b8a 0x66e16f819a8cdb) (w 0x6fa402c1cb05a9 0xb42b041bf8796 0x158601687f28797 0x136c014803118b9)))) (q (q (q (w 0xe340398379023a 0x11cc4948a8e8053 0x56c26d8269048a 0x157c34b40318912) (w 0x157e17586f486f3 0x1dc211fc5c5047d 0x73434546f585da 0x1dc612f8a7e839b)) (q (w 0x1daa198c0cf0661 0x155c0df476b8862 0x1fce24482dc837f 0xd72247c48f09fd) (w 0x171430545978b2e 0x16fc3a048098c1e 0x16fc307481f8e7e 0x12c07f48318c22))) (q (q (w 0x96c154811b02d2 0x290c04a891f035e 0xc4c411839b03ee 0x20c461788e6907b) (w 0x20f4086809b00d2 0x1e8a420c7d300ca 0x210442a883100d2 0x19441e85b1021a)) (q (w 0x2edc40682b09083 0x1a5c0348c2f0672 0x16c441e88411012 0x20f60008065021a) (w 0x21060d781b115cd 0x21544298b8f0efd 0x1dfe0f682d30362 0x212636c85bf0db5))))) (q (q (q (q (w 0xdec41e83630219 0x16fc292477f8efe 0x440f877f0666 0x1d6a292c10d10aa) (w 0x1dfc1998525099a 0x21540868001103e 0x20f457b821e8a4b 0x16c404d891f0396)) (q (w 0x429287d304b6 0x207e07c8c488eff 0xb4c42ac1cb1835 0x2ed40c9881f051e) (w 0x2794358892f099a 0x1f4c41e877f185e 0x96a3bfc5250136 0x20f40008c1b147a))) (q (q (w 0x1f4c3bf82e70136 0x124088481f8a4a 0x133440f8bb48223 0x1f4c3bf82e7125e) (w 0x10442c645258a4a 0x14f4347477f8742 0x1fbc153841d05a6 0x194c2e2864e8fa7)) (q (w 0x1b542e286d8903f 0x1cc618f873090cf 0x201c26a85331aba 0xc4c2cb88671836) (w 0x20f413082d50396 0x14945db85f3021a 0x21a600085c50002 0x3574438c31f0e59)))) (q (q (q (w 0x201c26a853310d2 0xb542f981cb1836 0x165c41e8261176e 0x4433810d0626) (w 0x21c429942618a4a 0x21a42e2873090d3 0x119c29985a702c6 0x72c60d880709aa)) (q (w 0x203416985f31a42 0x219c13082b1054e 0xc4c34b8597185e 0xd6c41e85250002) (w 0x9941af4001821a 0x99433c42618002 0xae4189c1450002 0x99416a8c2f0f2e))) (q (q (w 0x87a15cc4530002 0x76c3f1822902f2 0x99422982610572 0xce2130c1010002) (w 0x72c3de821f15ee 0x9940ed82d50fc6 0x1d4c08085b10002 0x1aa130c2610b82)) (q (w 0x413284891656 0xae61d1800080d7 0xae4189c06b0625 0x9841d1c2d5185e) (w 0x9941af800104ca 0x9941d142618002 0xd643c243a38002 0x2f9c3d685258126)))))) (q (q (q (q (q (w 0x303c19383f91206 0x8a406185cd15de 0x1f8c4278145043e 0xb541af83a30e22) (w 0x1704000826503b6 0x986080826100ca 0x6ea33cc0690c15 0x19429247318b62)) (q (w 0xce44818be70e62 0x303c01383f90d46 0x52c12185cd15de 0x51410f821d0452) (w 0x72c1d187e3109e 0x1c1c0ed82d506be 0x4132810104c2 0x170432740278b62))) (q (q (w 0xae417381018caa 0xb541af81730746 0x876013800104ca 0x28d41678d2116fd) (w 0x50c1538bd109de 0x9860008265028e 0x40a284dd0ee1 0x87413083a2859f)) (q (w 0x13be034867c8747 0x170430887330ea6 0x1cb46b3874c8a4b 0xd76292860b06ba) (w 0xce41f7850d0062 0x5fc5db88ef0ade 0xb545d785b1021a 0x4041738a350d16)))) (q (q (q (w 0x99410e80270746 0xd7c15c421d8002 0xe8c08082e7043a 0x9e0008265004e) (w 0x46c6b78be70479 0x9c03286030dee 0xfe41f78327109e 0x11944c28c0f1206)) (q (w 0x1734061821f02f2 0xb540d482b90452 0x6ec00081db04ca 0x5e4232898505b6) (w 0x30c1148c0f0be6 0x6a415c821f0296 0x99416a81cb03b6 0xd6448c41018002))) (q (q (w 0x1e146b78be71146 0xc9c427802d0d8e 0x8a42e683f90186 0x99416a81a90572) (w 0x240c080800103b6 0x87c1148179181e 0x99416a81a90572 0x75a080c00103b6)) (q (w 0x1cb43a6802d0afa 0x22720bcc6d50ec2 0x2b2c0008265140a 0xffc0eb86ff043b) (w 0x1bdc10e421f8002 0xffc3f187d7043e 0xfe40a280a50172 0x15bc2868031109e))))) (q (q (q (q (w 0x9142288baf02fe 0xfbc13282d502e6 0x9c000810111de 0x1b4427786ca814b) (w 0xb4052421d8bf2 0x14340188179043a 0x17cc1f78baf0ade 0x23bc0b9845102fe)) (q (w 0xb540808823176e 0x9c0008265021a 0xc660a8000804f 0x1dc415c8bd11811) (w 0x413287970626 0x240a018c0270062 0x41328161039a 0x29601383130062))) (q (q (w 0x2ebc130873903f9 0x9c1898001014a 0x2f4416782b8814b 0x41328313014a) (w 0x1ac15c40a5804e 0x2942f188bb054e 0x9e00080270062 0xae2018c1df1711)) (q (w 0x308416a81a90582 0x9c000826503b6 0x187412b86d88003 0x1ae2a4824c804f) (w 0x1d02052c8ff0c0d 0x98c3a94101978a 0xae01586c8821b 0x24aa0bcc4550499)))) (q (q (q (w 0x5e20e6cc850362 0xa7c36d4179803a 0x31720edc85d0c7e 0x2e3c1c680291532) (w 0x87e678871c843b 0x8f635385830d79 0x98636385830e15 0x29f2131c03b0139)) (q (w 0x4087426587fa 0x2fc463540af815e 0xae60a280c30926 0x339c29587830fd9) (w 0x1e0c18283ff0583 0xb061608ce70a56 0x1f5a167c3271055 0x26141c142c18582))) (q (q (w 0x14b417a42db8a5e 0x1e0c451894a85cf 0x24ac3c884bb0a56 0xc161608ce70fae) (w 0x88406182cf0571 0x1e4425b830508fe 0x1f5c0e6892b190a 0x1274061cce70582)) (q (w 0xb0623b87fc8573 0x3400380110899 0xc161df80f4859f 0x1094246891b1125) (w 0x2f944758c5e8627 0x81c4c84383941e 0xea41818bce8747 0x72c4614303841e)))))))) (q (q (q (q (q (q (w 0xfbc3e1819a88a3 0x12761518adc88cb 0x9c44ad82630fd9 0x108420e8425028a) (w 0x58c23387d284c7 0x1fe42174467828e 0x1496124800115e6 0xb4c48f82a71859)) (q (w 0x31c42d4452f9722 0x4ec4f4840c8afb 0x1d2c21287370822 0x30c368857d1836) (w 0x240c34d8b7f00d2 0x203415381ad0342 0x256429781cb0286 0x20437f86990e32))) (q (q (w 0xc8c27e84928a5f 0x136c38086f289fb 0xe8438186fb0822 0x1c2c37d8ce70302) (w 0x6b417a81a916fe 0x121c574841d0842 0x160c27e84388b07 0x3e436945838286)) (q (w 0x173651f872e8b53 0x1c543648a890d5d 0xe8407c840a8bc7 0x1a2e31e86b30d4e) (w 0x2c1c39b88590811 0x1a2e67385e30d16 0x1d3c38f8b070d79 0x302405785f30d16)))) (q (q (q (w 0xc7426c84d7147e 0x14742b387ed090e 0x27542d1832f05c2 0x50c0a384750b06) (w 0x107421284110342 0x2ba40d481ad16fe 0xcbc199840e863b 0x1a6438f440f881a)) (q (w 0x6a40d68b7f0e16 0x10440d080f9081e 0x1094328873d19ce 0x6a40d68b7f15d2) (w 0x6a40d68b7f0dae 0x1acc4628628881f 0x18f22b3c9f3005a 0x1bea2c1c6491512))) (q (q (w 0x159c2c1468b93e6 0x92413a856d0a3a 0xc7457484250822 0x6a40d68b7f0b8e) (w 0x103c18e85730002 0x72c61e85728acf 0x1a4c14a802d063a 0x18f22c1cae9003a)) (q (w 0x10942c186490a12 0x168c28e8ae919ce 0x6a40d68b7f0b8e 0x184c48987b48a13) (w 0x10940e586430c82 0x1be400e802d15d2 0xc7428485730492 0x1b8c09188748b07))))) (q (q (q (q (w 0x9242c1877f0c52 0x7428486f90ae6 0x2ba4207831d0ace 0xccc4ea85a8863b) (w 0x14c2058409065e 0x400e8b7f049a 0x10440d086cd0742 0x2dfc2e38ae919ce)) (q (w 0x109431f81a9035a 0x171c2ef432f95d2 0x6a40d68b7f0813 0x14bc26a86d28817) (w 0x178c1bd8d6708c6 0xe8428e86990872 0x17e42f9801d0d8e 0x102c00e81eb03be))) (q (q (w 0x2ba40d685a30822 0x1fc2205c32f0352 0x1a9c205898f101a 0x103c18e86cd065e) (w 0x29ec3f6431d815e 0xc741e08181147e 0x10740d481ad16fe 0x88c07741ad95d2)) (q (w 0x1b743f640f381e6 0x109432187ec863b 0x102e36387ec865f 0xa9c16981ad06e1) (w 0x18a207c001028e 0x93201cc1f10072 0x121c3f640638f32 0x1426295894a88c7)))) (q (q (q (w 0x14be32282950dbd 0x159e00082a906e1 0x160e374823f0dc9 0x10e22d4c50908fd) (w 0x190224bcba7092e 0x94c12b863d0002 0x178e11288f68b8f 0x16b417f815308bd)) (q (w 0xbfe00289d882a7 0x116a22fc5c70c25 0x11fa0b6c17102da 0x321441585090442) (w 0x109e2138c9882e3 0x8b60c9822d0b95 0x29340e682ad1909 0x1b4c21f86d0855b))) (q (q (w 0x142626686e888b7 0x14222e3cacb086d 0x1b9a284c2fb10ca 0x17ec17d850909ea) (w 0x230c266818489eb 0xce426a86e500ca 0x1426037807911aa 0x13342c183ef0dd9)) (q (w 0x1aa459c824907be 0xc36e83db0a12 0x8c01284d50042 0x142427a86e08a13) (w 0x194037882f0dc6 0x13d626a86e5000a 0xdaa0b8c1cd02e1 0x23f415745098666)))))) (q (q (q (q (q (w 0x1b4428387528b07 0x19160578d370aa2 0x1e42349c0051571 0x135c3c8469b899a) (w 0x18a42bd86368d47 0xf961f28ce88d7b 0xd5e1a8835709fd 0x256a365c2030871)) (q (w 0x1b8621c8c8106b2 0x194a37bc81d0ca9 0x31dc21a46f98972 0x58c52d4701886e) (w 0x10d43f387ed083a 0x207a398c6430872 0x1cc41f7821114b2 0xe841e247318c86))) (q (q (w 0xf144538650878b 0xee422f8613017e 0x190c52a83b107f6 0x431e85b10b5a) (w 0x256432983df0c8e 0x134c31d445f803a 0x18f4267864b02a2 0x194c12982350002)) (q (w 0x18f42d885ad12b2 0x2db239cc01d0002 0x169451082dd1992 0x14ac21088e50abe) (w 0x117a3b8c8a307f2 0x1ce222fcb93065e 0x207c22f8613017e 0x431e86430ee2)))) (q (q (q (w 0x1ce61e08649003a 0x117c328890b0c25 0x431e83c10e72 0x117e324801d07be) (w 0x117e22f87310c8d 0x24ac32883c50c91 0x2fc1ef8a6306a6 0x431e84030c26)) (q (w 0x228c21083ef0c8e 0x74321845f103e 0x34c066863888bf 0x1cc60b184348c8f) (w 0x142636c85090eb1 0x1ce611584d50f35 0x58c21a83cd1609 0x153c0e18555021e))) (q (q (w 0x47406684db0456 0x8ac3cd8555021e 0x8ac267879a8ee3 0x257426e88ae8eff) (w 0x1c84115879b0a92 0x1e6c3b8843d09b6 0x1ce43ac822b198e 0x21b4307443d8a92)) (q (w 0x1c840b187850ee3 0x155408784f909b6 0x8ac663870f0f36 0x1942a487390eb2) (w 0x138c2a781c3087a 0x191c4b086388f07 0x33aa03dc07b00ee 0x8ac3cd8783099e))))) (q (q (q (w 0xbde17b83668f07 0x191c31c83a907ba 0xccc032806f00da 0x1e6c21e807b0e42) (w 0x1554087854f0386 0x8ac66387390eb2 0x1dfc3af87710a92 0x10f4032807b0e42)) (q (w 0x1e6c66387390eb2 0x8ac2aa810f0a92 0x58a03dc54f0386 0x70c2aa810f09a2) (w 0x43a1b3c22b0a9e 0x1e6c1b38555134e 0x17221b3c4cf0456 0xfbc1b98395074a))) (w 0x154c37f8367072b 0x70c267879b09a2 0x8ac2aa810f0a9e 0x6cf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,138851822311340741454767479436266256547874),(14,1572993),(19,1116976274834145337),(20,13893189777),(21,113258288562254),(22,516155),(23,702645114417717281),(24,878308042290372783),(25,10537255051),(28,4300385880692871854407159949525137),(30,107212048482320),(33,14362001441),(34,9297843626821280489496),(39,11678351531),(41,639039),(42,6494033120253912924299),(44,702645109116059681),(48,66498447197157976588845200),(49,9150548930944343949374),(53,576527830633398327),(61,16643973175),(62,128103306305670),(66,537329150581973754093730144399),(67,132504171552921),(68,114910240563337),(70,66498631664601462463430801),(75,9039994573342993907826),(77,1974318),(78,65289816507438526236926088),(82,1035927979517992976),(87,1753174),(88,76171477090076993397162136),(89,1745107),(91,302093037177474016524588507191),(93,65289816381322892860866696),(97,2039931),(100,100616656593031),(110,9335174031210683580598),(111,9187577560622266253494),(121,972877035583225992),(128,1135035757279961163),(132,121508719665298),(134,1135033562149388407),(135,14362787926),(136,465519862226156918735029526667),(150,2170465435547780508135207559380998),(151,2028404386284037923462673126735878),(152,14429904959),(153,74960559017599351705911430),(154,873792345753075846),(155,873796743799586950),(156,124804368777350),(157,1035913683047768091),(158,873791246241448070),(159,873793445264703622),(160,873797843311214726),(164,107214464712872),(169,4759723895660592160775),(170,1121529913448865973),(172,65288783417697960520188038),(174,995414829090488477),(177,133605495595214),(178,117110606110860),(179,55012618834602977764950150),(180,1204366),(182,531481387455684649),(183,133604085973038),(184,1139547611231650008),(186,7158165463545855164550),(187,126455515504777),(188,105561035636798),(192,14497112150),(193,76171219020328988810092713),(194,1080969473349263407),(198,8855301932278463569979),(202,38690238436167345779466269),(203,36876480731318336772235290),(204,95669055742090),(205,8486497688185728516296),(206,128654538793098),(207,4612194984014454849553),(211,139104395919554),(214,1139547609419358381),(217,355820107844632593),(223,5111766455643270295039847380271160),(224,11745280145),(225,16241320050),(227,8523364136590689583238),(230,1139547611231649965),(231,3947959048583220944913),(235,576527829425643582),(236,153824246902122092289668271055942659096593),(237,138548934615101),(247,4501415414540529909789),(250,576523980329639998),(252,105561304514622),(253,8855301948225745174700),(256,562982392705753130),(257,118211526967441),(258,4722911475606074622008),(261,828762948294213779),(264,1139532216323989698),(265,1089972277175771305),(268,136355683680375),(270,138552357912721),(271,8855473096552094556231),(278,316950432936816305724792897583),(279,1085484072456175761),(280,70729761325719340385222670),(281,118760679162013),(284,124806650757288),(286,133053121781814),(287,544997684231733304),(294,70376932425790),(298,8855473083357954695207),(300,12349530247),(301,9298276004824792498305),(304,16241942651),(305,9335047903480263286937),(306,9187523495984113393817),(316,75264192533143952200892568),(317,1116998273120780461),(318,10268819591),(320,1116994424628682904),(322,1117024664419229808),(323,136903157891229),(324,549472143847866394),(325,1117021365884346474),(326,4501523500381562552346),(332,508963937799643153),(333,851247403742085146),(342,626472924476808984062875590812),(344,9150666023438097121409),(345,98967590600871),(347,12885418031),(348,1007736),(349,106114617548957),(352,4464643552723061112888),(355,1089941486756053054),(358,869295894897729693),(359,98967590600827),(363,16309051574),(364,133053189243015),(365,136905506963637),(366,15705358563),(367,14497276099),(371,9187582064220417097922),(379,109406709170190),(382,114362901086361),(383,8966153565948462940307),(385,8966171580347039801491),(386,8154433775209471484040),(387,1116998272919207993),(388,9335147007963584536757),(390,963883583378350214),(391,4243233072696968011855),(392,833228057832972320),(393,1139545409590935709),(394,614090802156015483349516877968),(395,1085488471039557785),(398,1139532215182950464),(399,463918595744325646),(406,16174833770),(407,139103053611036),(408,8486470661088258408595),(410,1099011915513651410),(411,1040449725516931207),(412,11677450286),(413,76473745663680668939722921),(414,360331405865377809),(415,8929287110393790283914),(416,995409880751325326),(417,1135039061318180942),(419,15436046438),(420,121510397894811),(422,3948013103325701857297),(427,1085495068377850032),(430,623994323835474659699786899503),(431,12349448321),(432,4868323061667661309640852731199628),(433,43985767317518),(434,43985767284750),(435,16174211127),(436,7084297404314104045593),(437,414381198463688730),(438,119311441690744),(439,1139528917117927618),(440,9150454358654328406168),(441,132505379938498),(442,1116998273120706712),(443,623992508675596551167242788890),(444,1135039059909247105),(446,123314603015258981840576578),(447,106115490021547),(449,118210520391825),(457,1121528813199048861),(458,616567590700027555275953782978),(460,927837190817448070),(463,139101241286801),(465,4612203982416274448413),(467,995411529817456834),(469,117661972979858),(470,133055135768722),(474,4482892896340643333590559902236808),(477,9335174029561348718773),(481,12214329398),(482,4759777935007897280534),(483,531473140380385302),(484,126458199982199),(485,3712052378170168827653900531400730),(488,106115221545129),(491,4722659247634904195089),(496,3948017612972643278877),(497,4464643538427195088921),(498,45943719589395722869792800),(500,1121515618656944322),(505,138554706501746),(506,968384431072116872),(510,1121515617918664857),(514,136902151110809),(516,133049497608254),(517,139103053611066),(518,549489738181591066),(519,1139529465933963416),(524,9187573055923462529205),(525,139103925969053),(531,1139544310683238557),(533,563017031751745598),(534,9187559534128390643919),(535,74961887138098175719964726),(537,4722875425365625643025),(542,136348972277815),(544,12416393279),(546,1121515618254315714),(547,76169041759530055417380912),(548,1089998668676251814),(549,76473450466225446849061040),(550,80273610948731),(551,2535600817311215543840439949131810),(552,797193762584780814),(554,12885909568),(556,67078128672830),(557,1053968764360220730),(558,13960339598),(559,1139530013206388764),(561,9335174025712856965314),(562,9187564042676223008968),(563,626472622134651095217348288685),(564,1121523864255873208),(565,106115087360146),(568,7969804172997873025160),(572,16107135088),(573,69521204589669852747317382),(574,136902151102633),(575,9335174031206992150696),(577,623996737628375285744263356448),(578,72544182757539843632652302),(581,1080925490401370187),(582,16980312221),(583,8892393607402762928297),(587,136355549880488),(589,136905371951218),(590,139101174407321),(600,73148498557346151113310342),(601,128652525133840),(602,35666521691353802938302489),(604,68727597850686),(607,1139547611231699154),(609,130307833176253),(610,644071375254192175),(611,9335174029561348759733),(612,576527830230720567),(613,1135039063399211180),(626,9150269686871960772624),(629,133605830647955),(631,4169428079254035619857),(633,1053922586415644795),(634,1058451475146006592),(635,580990743364321294),(636,1139544312495554773),(637,130307833077937),(638,1049465171041722536),(642,16980246685),(643,4612194960923368480800),(644,74962034432816043828830234),(645,576527828351696951),(652,963870386017124486),(655,5132043907743592746326121849929900),(657,7969961798434873278543),(658,614087780616252217519651037238),(660,106114617516185),(663,7600923335263932358715),(664,508942496047685664),(665,1117024664419311718),(668,1121515068766822581),(669,9150688575525389566132),(671,1139531666031222972),(672,9298276039463032750258),(684,55313890820063541456216090),(685,58335135439958580807794768),(687,139104597401805),(688,4685689757393953524971057843757088),(690,1058412439932821594),(691,9335169500119573962904),(698,3984978655114472939567),(699,66800678679089828448092308),(700,15704498299),(702,9335174027361385939129),(703,16242262139),(704,67078128672827),(705,76170001346051345564704904),(706,576525629596852271),(707,463901001410535466),(710,414381199000559645),(711,4612235521361185693788),(712,481917598876090382),(715,9150666003644001427535),(724,9335174031209408135340),(727,76171182126824894981734459),(729,1139547611231822045),(731,76171181892589330746490928),(733,9298240005713512898618),(734,8486322008206566809616),(737,9335142501614037254297),(739,114362632650909),(740,8486475169637500305608),(741,70376663900219),(742,8929197025756456042582),(743,15089887040847405711394),(744,3350817),(745,14315123789751604543522),(746,3187043),(747,11745312907),(748,9335151500565276950684),(749,1035908187906162790),(750,1859759),(751,133049497862206),(752,15052993570294320398402),(753,139102986379445),(754,1090000316467355818),(755,1080944184179867760),(756,14429692051),(757,702641815480746012),(760,9298239976027773534337),(761,1425454),(762,7158165463547801387146),(766,118761685377159),(768,15771090990),(769,1089941486755831870),(779,684627416971264024),(787,105561304514607),(793,549504033309073455),(796,1116972981198831736),(802,623994323835474645951596322848),(811,941308952808382478),(812,1094475326912929942),(814,819735405792378934),(815,576529479699750974),(816,133055739748507),(817,1135035757548716094),(818,1053922586415644778),(819,10335953035),(820,927821796849270862),(821,9187573055373639868629),(822,544997684231667760),(823,4464621029225755320337),(824,80273610948698),(826,562985691509096496),(827,72544182757543142167535630),(828,8855085735304879267855),(829,1116978477884440669),(830,4169428079254035374094),(831,4612194984013381107729),(832,8966086008655584968854),(833,4243165518152532975642),(834,614087780320883600220469518383),(835,1135006073687965820),(837,7194748153287246569501),(838,100067303014454),(839,9335151511563211866289),(840,1094498968694874259),(841,1089971726882881671),(842,13892788359),(843,138555110064257),(844,139104932716738),(845,1974395),(846,936828446616674440),(847,9187433411894454108214),(849,1695867),(850,133605160050835),(856,810742502202245148),(862,138548666654744),(869,118761685434513),(880,936855385389801613),(888,1117019165250478158),(890,1035949424760234190),(891,76168082564871418391527452),(892,9150287690829002162204),(894,12416606359),(896,120960172179609),(900,7674638260566769148044),(905,128106058154153),(907,136355885326525),(914,106115221545105),(915,136355683942519),(916,463919145969770518),(917,481935193277063182),(920,133605160050894),(922,534850550051491072194787803270),(948,864786795631353905),(949,9335142491718298509506),(950,76169041899144941394116640),(951,121510599205058),(953,8486326530506415587471),(954,136902151151773),(955,977399330331181209),(956,14429593735),(957,7121006224534896607312),(958,8486326530506415587462),(960,74961887021007882399752251),(961,139104864886839),(962,120960507723921),(963,126456119541907),(964,702645110793838625),(965,508942495779250208),(966,517962341498273814),(967,12886327359),(968,1917051),(969,12214345791),(970,136354878636151),(971,76473745663680668939780273),(972,136353804632183),(973,136354878374007),(974,70730646769417284110114830),(975,11677474879),(976,118209782169742),(977,16173744174),(978,414381198463688733),(979,70376932425806),(980,563016481123033141),(981,481935193411149850),(982,109962371203209),(983,118211527385238),(984,1769677),(985,76473745663680669208248497),(987,101717040849042),(988,7121271943510384009308),(989,1139547611231568050),(991,1121502420356202632),(992,13960290457),(993,16175005903),(994,14429659278),(995,14429667481),(996,84672663699510),(997,963850593868234838),(998,1121502422705234089),(999,14429921343),(1000,4722659249834732945440),(1002,16175005897),(1003,2064507),(1004,1117024662808698958),(1005,1134987379708313724),(1006,864771402066083904),(1007,80273610948666),(1008,86322065752122),(1009,1135013221318951068),(1010,644073574545883183),(1011,139102718124226),(1012,76171514204262965718819000),(1013,139102114037913),(1014,139103053611202),(1015,139102986444973),(1017,1121524965713928361),(1018,1089970077414260850),(1019,6825826766117115576342),(1020,9150548930945954291766),(1021,116562259992770),(1023,1085489020728262813),(1024,1135043459901522039),(1025,1139544860908986573),(1026,12953518129),(1027,1117024664687747178),(1028,1117024658647949328),(1029,576529479699750971),(1030,139101174358189),(1031,62871669594184056575180936),(1032,1040432131183337622),(1033,1121496924475826326),(1034,8855121781696299016225),(1035,13892796555),(1036,819739253143093302),(1037,3948067152569081397327),(1038,563016481593065532),(1039,1117024659453255708),(1040,1139544862318362829),(1042,136353804116026),(1043,119309226680439),(1044,10336018579),(1046,136905573802137),(1048,1135043455203942416),(1049,70376663769147),(1050,14430003350),(1051,10470252679),(1052,1139547611231699122),(1053,8966153565948462989462),(1055,114358941212808),(1056,72845455328593169156866193),(1057,1135022013384884302),(1058,1139543211708653646),(1059,1139547611231748312),(1060,138555109154874),(1061,133605831188693),(1062,15705383139),(1064,75264487703579775886549186),(1065,132504104575133),(1066,797195961876471822),(1067,1135039057694302232),(1069,869293696008708231),(1071,44131105699797613446176793),(1072,8154433764214355206280),(1073,1035913683047817277),(1075,136355549028410),(1077,14430109849),(1079,972895731307430035),(1081,133056343752823),(1082,4722659249284775673885),(1083,4464503913093844484121),(1084,70376932425787),(1085,13490135185),(1088,517946946456313882),(1089,139104060121269),(1091,118761685803158),(1092,1035927975893524519),(1093,4612167953620597694493),(1094,1135011022362738844),(1096,9187577558973267247304),(1097,1103501219409232066),(1100,12953518253),(1101,136355549028442),(1102,8965991419317903925386),(1103,136353804820632),(1104,563012083009683516),(1105,136903761952962),(1108,864786796167815192),(1109,98967590625448),(1112,35667111987164711735386134),(1114,1117019164310954048),(1115,9335142493917321765058),(1116,13892763783),(1118,4169243409676597600270),(1119,16175038609),(1121,463901001410535438),(1123,783660423244464142),(1124,9335169527061367455956),(1125,55919534564749182701256838),(1126,14497161361),(1129,475412500584520231465588883470),(1130,12885426239),(1131,8523269561548874670223),(1132,1080959577744744497),(1133,14429610126),(1134,118207634554904),(1135,15502655534),(1136,563012083009781840),(1137,112712559599764),(1138,9335174031210079502548),(1139,810742502202146832),(1140,1035941176207663182),(1141,119311441690818),(1142,6825826766117115674646),(1143,136903694753961),(1144,118211393167510),(1145,563012083009585200),(1146,7084252354570109820987),(1149,136903694032953),(1150,936852637952909448),(1152,136903694622889),(1153,8855306451275415355536),(1158,34760565381070958293868591),(1161,139102718017681),(1162,995411530153058498),(1163,118761685926095),(1164,62871522186868501603516555),(1165,1802441),(1167,12953493680),(1168,1080970025589129360),(1169,9335169527061367455961),(1171,544999334170386520),(1173,1139547611231781084),(1174,15638134985),(1175,98967590600762),(1179,819754099772031039),(1181,4722929492202801815581),(1184,4353697344013394558998),(1187,4722659249284238778385),(1190,14765629585),(1192,136903627784342),(1193,13087727702),(1196,139104932995265),(1197,119310703411353),(1206,4243215057748501389391),(1209,139101174431901),(1212,544997684231815238),(1213,37783101309053013278023727),(1214,113809789468811),(1218,1121529913046130869),(1224,562999985160208413),(1228,139104530301141),(1234,9187577558973267239112),(1235,136903963369680),(1239,75264487744112722557165768),(1240,128656685883470),(1244,1099011914909532372),(1248,4722897966455654572094),(1249,7600923328665922953231),(1251,9187559539076595622088),(1252,1745104),(1256,1040450275608510671),(1257,941321049181347888),(1259,1228939),(1261,1728659),(1264,10470211730),(1265,977399330800631954),(1266,98967590600794),(1271,562985691509030944),(1272,8486331036855090684078),(1273,4243165518152532975645),(1274,118209245298823),(1277,1135044011537080521),(1279,119311374598343),(1280,1103448436743397464),(1282,120956816359563),(1285,14564352151),(1286,8117522241875204046988),(1287,13758603409),(1290,11745280135),(1293,626472924366164548418442690754),(1294,136903694680181),(1295,136905372696770),(1296,139104597278893),(1298,990898032504709268),(1302,66498742345067553988214924),(1305,118211594018951),(1308,118761685926041),(1311,1089989871509602502),(1313,132504104698001),(1317,1139544311555596466),(1318,1139544311555612853),(1322,132505916833986),(1323,968374534997622918),(1324,132505916858562),(1326,133055337078985),(1329,139104932724930),(1330,12685066419),(1331,132504104665233),(1333,1139544312226742453),(1335,1089971726278901906),(1336,133056410607751),(1338,9298280542513307295960),(1340,9298280542513911234761),(1346,1139544861915488429),(1347,76171514204260216671445193),(1348,4280162589091381600311),(1352,101167351849095),(1353,76473708765686171906408642),(1354,12282175630),(1355,136903225057464),(1360,13624287371),(1361,103916064104594),(1363,133055471313042),(1365,1121530463137489065),(1366,106994436554917855330123818),(1367,4722875446807444709393),(1368,517963990832963606),(1370,12282183827),(1374,100063947743286),(1375,128655075270710),(1376,819741454247182390),(1379,2535600816101219682461846952345634),(1381,121509458231453),(1382,819754099772031030),(1383,139104060350652),(1384,133605831155925),(1385,119311374639250),(1387,136903963197585),(1388,14765645969),(1389,106114684625049),(1390,106115490029721),(1392,106115221594269),(1393,7121294492848293650486),(1397,127005807689782),(1401,869296444452053046),(1405,11745304711),(1410,1094498968359321746),(1413,8486470663288824971398),(1414,4612194960923368357905),(1416,995410430507106461),(1417,1121502422503882887),(1418,106115489996969),(1421,5608490317826732245016),(1428,2914864813214439620625),(1429,1139547611231748280),(1430,73148498413213370851410063),(1432,963870386017198219),(1437,12282110087),(1438,995414278797803677),(1440,118761484574914),(1441,10067550355),(1442,12013715603),(1443,12349530259),(1444,55012618834602977765154958),(1446,864790096045736000),(1448,8523215467219075555382),(1449,9298276039463032791218),(1450,4612194984015260254237),(1451,9298276032309361516649),(1452,11745337483),(1453,873797845257437327),(1454,118760209195161),(1455,16443400371),(1457,12282282131),(1460,12282183833),(1461,121510397894802),(1462,9187577554575019221164),(1464,1099011912761753775),(1466,16711868624),(1468,1974499),(1470,138552962351260),(1471,1139547611231781052),(1472,100615448510488),(1473,129204830912566),(1474,6715263404610951700495),(1475,9335151511563211866284),(1479,16913080476),(1480,136902151110825),(1481,16174882969),(1482,116562259886225),(1484,1139540461520175292),(1488,810742502202212376),(1492,131957033476281),(1496,972861642219094079),(1498,1053941280395296874),(1502,98967926169768),(1504,1080981022584717456),(1510,972895727415115923),(1512,1139516820946280621),(1513,76473561182725833286451372),(1515,136902151209113),(1516,9187532497135450030186),(1519,8892199938323725557814),(1520,7121262966551994310710),(1521,990911229463224514),(1522,118211460300994),(1523,64080780052393803019288744),(1524,84122774093878),(1525,10268844167),(1533,927840490828922958),(1534,16174809151),(1535,4612231017210392829981),(1536,114912791191690),(1539,8486430115490425069607),(1541,549472143847800858),(1542,12282208403),(1549,481917598943272974),(1550,486447588594638895),(1552,136905372475561),(1553,8929151952371149299727),(1556,1053942371987087403),(1557,1117021362126258219),(1558,1035926881885814886),(1560,38689795484596856615796783),(1561,1121523315305357481),(1563,136902218285209),(1567,106115489980561),(1570,9150688561780017922200),(1574,11745312913),(1576,10537279627),(1578,136905573728409),(1584,118760276205713),(1585,106663165239441),(1586,1094492369276207272),(1590,1121529912375124149),(1591,4612194984015327354909),(1594,118761484468369),(1597,4169256928722756698144),(1600,120959299428497),(1602,1139547611231649980),(1605,1117025762320244814),(1606,549472143847866410),(1607,9335174031210683146397),(1608,139104932610193),(1609,4501523500931586908202),(1610,136902151209141),(1614,6825975415691614281766),(1615,995412625906122888),(1616,136903157973186),(1617,1121517817143247005),(1618,136903090782365),(1619,103916131229862),(1622,8744238626131537256495),(1623,136902218064017),(1626,1121515067156136117),(1629,126456051982451),(1633,1139535513248047272),(1634,1117021358501781547),(1641,1080992560945946667),(1643,1080963428250927248),(1644,1053968764628787306),(1645,12215238719),(1648,1117010369157455950),(1650,138550679920694),(1651,1982587),(1652,10201554968),(1654,1035927980054863896),(1655,12214820918),(1657,139101174341777),(1659,1135033564296872055),(1661,1117010365802012700),(1662,1117024663345487984),(1666,136354877857850),(1668,136355684073591),(1670,1116971880411979792),(1672,1135035757279698987),(1673,1080990362393010288),(1674,1040450275608486038),(1676,9335174031210079256727),(1677,13825433678),(1680,8855504605810728960144),(1687,1053968771004162154),(1690,13892821131),(1691,1080990368768385136),(1693,118209782104209),(1698,53198934853679317580349574),(1699,13893034119),(1703,9150512881256066572303),(1704,1117010365533331514),(1706,1117010364996706320),(1707,15906685155),(1710,14429913271),(1711,4612194984014454841361),(1712,79173092532240),(1713,128653062004760),(1714,9664684048),(1715,3800421136337515962385),(1719,1040438178900009098),(1722,74962256217145972794523792),(1729,85770296336442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c2aa8731021d 0x43c1f7822b0a9e 0xe96115879b0aaa 0x191e28a83a91545) (w 0x2d0239cc52b097e 0x155408783ef0cd6 0x1e6c1b3854f0386 0x154c1d2822b0dfe)) (q (w 0xe9639c8c8486cf 0x43a2a9c4dd06cd 0x1ec115855507de 0x181444585ee8e73) (w 0x15603680548ee3 0x1f7a3bfc4dd0f1d 0x1ed608d85d700f2 0x3f43ef80d11429))) (q (q (w 0x47a3dec0fb005a 0x47a3e9c7df01a2 0x1ef401687d30196 0x1e460687de823f) (w 0x23543c9802d023e 0x23543c987bd0bae 0x175e45086d4823f 0x76c0168d8309a6)) (q (w 0x47e46a811f0b16 0xb408f84d90da5 0x1e4e55a87b4823f 0x336a08fc11f0f1d) (w 0x4723c7c11f0002 0x13643c747b581a6 0x1f4e05f87288f7b 0x10d45be83bd0ad9)))) (q (q (q (w 0x1b4c1ab85d68fe3 0x228c1478d830f7a 0xaec0ef82d30fe2 0x4139826f126e) (w 0x1b1c2c5811f0f1e 0x29542eb4357805a 0x1b1c3f883f906ae 0xaec6c187bd0da6)) (q (w 0x162c169828f005a 0x9cc137893703be 0xd5e08f80010f1e 0x2df426984dd138d) (w 0x2e3c1ab856b086a 0x9bc49b858b0576 0x47c3c7800104e6 0x51c16687e286af))) (q (q (w 0xd5c08f878f0b16 0x41e88936859b 0x1ef43dc86d287a3 0x360c016811f06ae) (w 0xb416683d10eea 0xb361ab878f023e 0xb416684d30da9 0xb5408f42cd8f1e)) (q (w 0x79c33f85f886af 0x1e3c08f83570396 0xd5e01687bd0da6 0xd5c36a81e905a9) (w 0xd5e016811f0f1e 0xf4639484dd0da1 0x1a9c30e80bf1aa2 0x1e3c01687cf021e))))) (q (q (q (q (w 0xb3408f80010882 0x1745e9411f86ae 0x283c5ca831302ca 0x762166c425086e) (w 0xb436b41d98902 0xd5e269875c8627 0x177a163c313058d 0xdfa240c3130386)) (q (w 0x1a643b2437f992a 0x1c2c2e285c10ec6 0x12a420889228baf 0x19440d38c1d0f4a) (w 0x19fe39e83330e16 0x214c21280970b49 0x126c33f40978552 0xfcc04b84d10e3e))) (q (q (w 0x13343ab40978dae 0x103a04bc6a1012e 0x1244234467f97ae 0x228c33f87f504e6) (w 0x169c29b84210fda 0x1fd2234c70b0b46 0x12f4168827304de 0x359c397446988d2)) (q (w 0x7c41bd876b0c1a 0x1c7c5c88a6311de 0x13543a7870b09ae 0xa9c15187f50d42) (w 0x12f62018b5c8923 0x1942234c49108d1 0x339c14782a903de 0x1cf423487570326)))) (q (q (q (w 0x17143b186a10dae 0x7be1f980970eba 0xb4c6798c2310a9 0x9cc13787f50bae) (w 0x11a43ab81ef05a2 0x25c3ae85c50ec6 0x120436b86a107e6 0x25c00e85de812f)) (q (w 0xb1a04bc3130386 0xfcc16341ef8afe 0x11a648d8d74858f 0x116618981c308b1) (w 0x2e62240c4dd012d 0x1fd447987650546 0x7a40f181df0eba 0x72c27d84590dd6))) (q (q (w 0x1d5c2bf80970e16 0x8fc3ae445986f6 0x2e4426983df0ec6 0x20343f687f5086a) (w 0x247c240874f0e16 0x124604b82d50492 0x1cba0dfc4d3037d 0x6fc3b183ef03ae)) (q (w 0x1d3c18981c307be 0xb54124857f0902 0xd5a0dfc3f3012e 0x6fc21a84111142) (w 0xb4c14784910eca 0x7e422c8757012e 0x6fe2bf83130386 0x15fc38587ed058d)))))) (q (q (q (q (q (w 0x17320dfc1bf086e 0x12043a7873d1036 0x1d8c2e283568387 0xfcc04b870b14c6) (w 0xc640e1871e83f3 0x7e41bd83890642 0x1d5c0df82f103de 0x8fa04bc09709b2)) (q (w 0x44408d41bf84a6 0x70e07c86408223 0x1165498045124d 0x1e9a0f7c4d70c49) (w 0x134431885c50a8a 0x18b41f786350c4a 0x7bc31284db0f22 0x1af428e855e83df))) (q (q (w 0x23ac1ef824d0aba 0x11dc2e285450c46 0x22a20fcc3ef0c6a 0x2ca20fcc1f909b2) (w 0x17b40a882bd03aa 0x13644a6861b02de 0xfb40b181f90002 0x7bc1ad862311d6)) (q (w 0x11404b416f8c5a 0xf7c0b786350c46 0xfbc31683e707da 0x5be2668630808b) (w 0x186a022c4d5008a 0x186445482bd0002 0xe0419e41f989ba 0xb1c3c285ec858f)))) (q (q (q (w 0x1fb431486230666 0x18c430c862f07ce 0x7bc02284dd099e 0x237a189c3ed0c46) (w 0x184c1c185ed1abe 0x133c31884ab1276 0x18a418986370b7e 0xfbc31a86230c3a)) (q (w 0x7e40f780450c5e 0x17b40b1894c83f3 0x188c47588e10702 0x1140f7862f06b6) (w 0x18b41f7863508ee 0x191c289431383f2 0xf7c50080010b4a 0xb7431683ef0c6a))) (q (q (w 0x188c3f6804503f2 0x18c4189863707da 0x17b450785d88643 0xc1c28e8299149a) (w 0xc8430f8563124e 0xf7c18986370fda 0x7bc31188eb07da 0x17142a2804505ba)) (q (w 0xfbc31a863108ee 0x127a189c1f90c5a 0x17842e784ad031e 0x5b4290897905f2) (w 0x18742b18927042e 0xc4c04b857f087e 0x185431885c508ee 0xd141ef862b0c42))))) (q (q (q (q (w 0x114317862311d6 0x7e4316854503de 0x18da0b6c3ef0c6a 0x18d431685450856) (w 0x63e30e8d63005a 0x1161f7804503f2 0x29620f7c1510b21 0x5b41f680450fda)) (q (w 0x13340c740458c46 0x63e022843482db 0x63c0cd816314f1 0x133c268816d008a) (w 0x188c02281a682db 0x1cc404b416d82da 0x187c674858083f3 0x10cc30942178c3a))) (q (q (w 0x118c42342f98bda 0x8b431b831382e2 0x18640e984d50c5e 0x153c2a9807b012e) (w 0x114311821719da 0x187c00e816d0c62 0xbe210bc61b0c3a 0x85c3d08d3b01fa)) (q (w 0x2c30e861f003a 0x148a10bc16d0c62 0x1354317422d81aa 0x186c461862d1836) (w 0x186446c8381045a 0x1d402685ed0c4a 0x85c032806d00ee 0x187c0b68631008a)))) (q (q (q (w 0x237408c42178c3a 0x2f3430b422d842e 0x85c46e811c85f3 0xc842fe82f88643) (w 0x11410b88dd045a 0x8b60ea866c842f 0xe7217cc0450e61 0x18da190c35114ba)) (q (w 0x1fb430986290746 0x63c19088cd0706 0x11431182f9012e 0x187410b80010c36) (w 0x63e022843902da 0xb7217cc0450871 0x14ac2d480df150a 0x37e63680010626))) (q (q (w 0x63c17c88510869 0x63e022862302da 0x171430e88330c51 0x18d42a4816d0c62) (w 0x85c000861b031e 0x63e440809682db 0x1aea17cc0010629 0x1fa218ac631017e)) (q (w 0x9d424d850112b2 0x100c21a8403003a 0x250405f810e867b 0x287c1c98b8f08ca) (w 0x133c317874b02a2 0x256424d8207067a 0x7400086b90b5a 0x296219ec7550e06))))))) (q (q (q (q (q (q (w 0x1d2a1a2c1a70422 0x43c05f84cf1162 0x16c42d68253068a 0x1c0c00e80010d72) (w 0x69c3f6831686af 0x34441ab862f1726 0x1b4c19e8c2b0b7e 0xc5e3aa8703036a)) (q (w 0x30cc22483ef13fd 0x182459580690f3a 0x2ed40f8817302fe 0xb541af82d10546) (w 0x1a6438d8001100a 0x1d6c38184e3100e 0x15f20b9c01d0b82 0x103c1698d210862))) (q (q (w 0x9cc5ec82a719e6 0x7436981b502e6 0x1c0c271880714c6 0x5ce18b85c10eb6) (w 0xe7c21a82631205 0x1d6c0b982750806 0xc5c27185c1100e 0x5ce0da801d0e06)) (q (w 0xdec1cd834d0bf1 0x1b3426886c9086e 0x2cc4010807e82ff 0x8600081190236) (w 0x20dc1cc80a301b1 0x112a051c0010042 0x28c06cca4303ee 0x1fb4218895b064e)))) (q (q (q (w 0x69c0bf8421084a 0x6d443384d1068a 0x5cc0c986c7003a 0x25c187810e82ff) (w 0xc8c18c8847147e 0x10743f684310d9a 0x1b32187c6c70822 0x2b5c2fc80690e56)) (q (w 0x298c364837b061e 0x4363817f0d32 0x5fe0b98193003a 0xc3e38885bf0e1d) (w 0xc5e05f8ab113c9 0x1c846a7831f0ea1 0x210c6b38752869b 0xe6c418834d0b7e))) (q (q (w 0x133c268843706f6 0x4087869709c6 0x2434616434d803a 0x74000826f159a) (w 0xe663f4801c86af 0x182a1d1c4cf0335 0x1aea1f9c6110b82 0x7400086c10b82)) (q (w 0x8240a9812c8857 0x8d411b824b04a2 0x1b3c2d885ad017e 0x4b60a881930d8a) (w 0x1b2421d80690cad 0x299c3e183990bf2 0x4b430e82750806 0x212424d8501003a))))) (q (q (q (q (w 0xe8a096c1930da2 0xfbc52c87d509a2 0x133c22d812d021e 0x21242e086d50936) (w 0x5fc61486c71a22 0x5cc0c9801d0002 0x1c442e08706825b 0x1d142e0874882a7)) (q (w 0x1aec2e286be82e7 0x13da0bfc01d0002 0x16fc35f42098396 0x170431b42378d82) (w 0x1bf45a287b68497 0x1fec22e42518002 0x7412882d08733 0x112e169801c8867))) (q (q (w 0x31d45ca84030e11 0x10dc210803888b3 0x1d3222dc01d172a 0xc32231c7530b82) (w 0xb5200fc187003e 0x12fa0c3c01d04a2 0x2992186cb2b0fe6 0x10ce219801d0002)) (q (w 0x8de00e8001046d 0x324a240cc93012d 0x2d4c04b44918b56 0x8dc424849f8922) (w 0x4b400e82d5080a 0x114c16e828f0866 0x4b424f8236895b 0x127e22982dd0866)))) (q (q (q (w 0x13de44584d10d5d 0x1b04571863d0d66 0x126c139833d0922 0x138c0968001093e) (w 0x28a19ec01d051e 0x134450f8b8f08ca 0x1b1c139892f054a 0x74110833d1092)) (q (w 0xb542568453036a 0x16fc3a842a5803a 0x114e267833d8ea6 0x133c3688c930d6d) (w 0x7400085ab0936 0x114c152828f025a 0x29641a642a5854a 0x2dd408741838306))) (q (q (w 0x133c16a8bfb06ae 0x96c5da849b09a2 0x96e1cd801d0002 0x12521a6c91f0039) (w 0x13fc19584cf080a 0x96c0d8884111fa 0xa941a6839b003a 0x308418781828363)) (q (w 0xa941cd801d05aa 0x1c620c1c44b0362 0xa84325888b09a2 0x1d4c3a586d105a2) (w 0x7b40f98c2d04de 0x222400e84cf0306 0x6c600e8001099e 0xa8435384f70c79)))))) (q (q (q (q (q (w 0x1b04137888905a2 0x6c40a886b917be 0x7400084cf0306 0x60c0e585b1036e) (w 0x161c19e41b1825a 0x96e18f810e836f 0x6da152c51b012d 0x60c11b812d0396)) (q (w 0x1bca0c1c4cf0362 0x6de0d381b189a2 0x13fc5bc85990a29 0x8dc0fb80a2846f) (w 0x43c05f8ab1012e 0x6dc1ef8211064e 0x134435787150c4a 0x7400087ed05fa))) (q (q (w 0x10840d88433036a 0x6de0c18845084a 0xd140d3895b0145 0x10dc1c7839b0836) (w 0x6c40da801d09a2 0x8220d3c183036e 0x3fc08d41b1825a 0x1c006807f036f)) (q (w 0x112c0fb81ed0022 0x742d38a6b084a 0x73c4974011836a 0x42104cbb511ce) (w 0x60c0d3835b09e2 0xf8436340118896 0x69c38186fb0c86 0x28c2088345046f)))) (q (q (q (w 0xd6c2828add086e 0x72c0da820909f6 0x69c22581f70982 0xb42104c01d0306) (w 0x2b3c2d1853d1106 0x82400e818312b2 0xfec05140118022 0x22fc21a8a5514b2)) (q (w 0x52400e835b036a 0x10441f089e48413 0x24bc3588209061f 0xaa415382a3176a) (w 0x69c00e81830022 0x1fb41b9848e8023 0x104420e84c3046e 0x60c154801103e6))) (q (q (w 0x29640514209803a 0x740f988bf15b6 0x69c1ad81b50147 0x82400e82a90022) (w 0x15d436342378306 0x12a411b87030df6 0x8240c181a70b42 0xbb416b88c8846f)) (q (w 0x28c00e89590002 0xd6c0da82370b36 0x60c1548011034e 0x7cc2258209003a) (w 0x112a008c01d0022 0x1ecc04b40a38362 0x1d6c2e087548307 0x16ac24584a0834f))))) (q (q (q (q (w 0x441a181a7025a 0x17540238aac8413 0x32342e9812f040e 0x12bc36a82011816) (w 0x16ac38287610412 0x5cc051828f025a 0x53c0a6812b034e 0x10ac0a8846309b6)) (q (w 0x4b42d888bd0022 0x1cea023c01107e6 0xccc080812b8b82 0x1c241bd8363034e) (w 0xb545c88379035e 0x136c1a180470362 0x28c00e815108c6 0x11e008842b0d2e))) (q (q (w 0x418a80bf0495 0x1fa2080c42b003a 0x15c421a87b105ce 0x11c0de414d803a) (w 0x532023c12d0b62 0x9d42018573125a 0x7434b8153008e 0x213459540478022)) (q (w 0x7c224414d9072 0x6f40dc814b0396 0x5341f783ff0b62 0x10cc09682731866) (w 0x7e26d801d008e 0x330c56688390901 0x42d5801f125e 0xa9c1478433025a)))) (q (q (q (w 0x7405180470546 0x2ed40f78c2c803f 0x9520a6c92f159a 0x6f40dc85bd03aa) (w 0x4b400e80010b62 0x15bc2ce8ad90022 0x7c270814d04e6 0xa9c00881b50002)) (q (w 0x7405180470546 0x5341398712803f 0x11c15182a70002 0x53600f801d0146) (w 0x1ec44a6856b1205 0x121c0a487ed1436 0x6d400f814d0912 0x11c15182a70022))) (q (q (w 0x226a00fc01d0146 0x53e605814d81f2 0xaa400f8867103e 0x16ac051828f008e) (w 0x7e008812d003a 0x4b42d5814f10cd 0x7434b841b103e 0xe643ec40478022)) (q (w 0x2b3c29d806905ae 0x1a3c0f58d211012 0x40a381430896 0xa3c00f8065003a) (w 0x4434b81b5008e 0xac411282d08147 0x2c5400e414f803a 0x28c5c3814f0896)))))))) (q (q (q (q (q (q (q (w 0x4434b8047051e 0x7420d80fe808f 0xd0c222845c8147 0x2405183f300d2) (w 0x46c08e85191662 0x23bc20183ef02d2 0x194008800103e2 0xb54023801d003e)) (q (w 0x28e023801d04e6 0xfbc0a7c8370a31 0x1dd41148c550ae2 0x41bc85f105a2) (w 0x25a0b9c01d0236 0x2b3411c8839051a 0x3dc0b984c7125e 0x42d580a30236))) (q (q (w 0x44219812d003a 0x28e023801f00ca 0x103c16985690d1d 0x4b600e8275054e) (w 0x1fec22289c70869 0x5ce26d845d0712 0x32bc0f5805501fd 0x5cc1a1806907e6)) (q (w 0x226413a812d02a6 0x4400e81690236 0x28c023801f00ca 0x43c345840a8023) (w 0xfbc1ff845f1146 0x6b42088421084a 0x5ec69081fd0afa 0x60200fc01d0002)))) (q (q (q (w 0xac2023c10f07de 0x15600e82a70546 0x1b6a051c169036d 0x12d2096c6d50b82) (w 0x54402385b10b5a 0x135404b86ff040e 0x44363846b0a36 0x1ab400982e305ca)) (q (w 0x1722023c01d0002 0xb8c174816987de 0x11e023862282e7 0x16b421a88ed0fd1) (w 0x10ac103801d0b62 0x4ac3a0417b812e 0xf7c50e8a888257 0x81c476842b078a))) (q (q (w 0x40421585b10b5a 0x13544588462834f 0x10ac2d885ad0492 0x124a0d6c0110202) (w 0x31b416d83ff0886 0x6be00e814502aa 0x17c40f884d506b9 0x6b41af82d5035e)) (q (w 0x69c04b84d70686 0x4ac008801d0782 0x66c0b18a86834f 0x10d421c84d70dea) (w 0x4b20cdc3ef09aa 0x40cd810f034e 0x16a20cdc011003a 0x2a142d08a630862))))) (q (q (q (q (w 0x37429581af094a 0x179206ec01d0002 0x3740da88a3009e 0x11c0cd8a630022) (w 0x34455833e809f 0x37402788ef0f62 0x11c64889210022 0x13e00e81b50336)) (q (w 0x228c21a859f0a3d 0x6d400e804f0976 0x11c0cd8a630022 0x226400f82d2809f) (w 0x25c0da804f054e 0x11c648801101ba 0x44266801d0336 0x7c2668696803f))) (q (q (w 0x171431840478022 0x74151844a809f 0x18d42e2816e81bb 0x420b7c011003e) (w 0x1fdc168419b899a 0x2fc00e85b10b5a 0x10745f38be5021e 0xa8c0a380010842)) (q (w 0x66c00f817f02de 0x7402380dd036a 0x16944758c4482df 0x5bc21a894d1236) (w 0x66c66b82a3003e 0x7402380dd036a 0x1c3c2e2870681bb 0x37600f819b01ba)))) (q (q (q (w 0x1c3c2e2832d0e0d 0x1354008416f8932 0x54426a8532834f 0x66c00880dd02fe) (w 0x1541b840dd803e 0x74000801f01ba 0x1a5a06ec011099a 0x37600f80dd0336)) (q (w 0x72027c04f0c69 0x19c0dd41ad8ace 0x72c0f8812f1012 0x94c16a870d0e8e) (w 0x16c42d682350492 0x5fc0a8816b003a 0x2504605818b0322 0x14cc0a885ad0b56))) (q (q (w 0x534147817f034e 0x74000837110ce 0x3740a281ad103e 0x20ea033c047003e) (w 0x2fc087818f09ae 0x219c0a68067017a 0x740008371051e 0x207c0bf81a70022)) (q (w 0x3740a28047035a 0x7c266804f003e 0xfc412d401f8022 0x1a40008263086a) (w 0x1fac3ec85971012 0x7c34b839f003a 0x11e299801102de 0x13e34b80550895)))))) (q (q (q (q (q (w 0xc7c2d38467021d 0x6d400081fd1a42 0x14cc0238055009e 0x1f642cb880900d2) (w 0x1a5c1cf801d0fd6 0x1354008816f003e 0x3c2008c19b0022 0xfc002801b0212)) (q (w 0x10e4430808f064a 0x2f5c2028b5d086a 0x7c00882750806 0x1eec04b4011803a) (w 0x16c400887a28037 0x147405b8096803f 0x14cc34788070612 0x16b42d584dd09b2))) (q (q (w 0x77c0f182b102fe 0xce422581e910ce 0x11e00e85b10022 0x1ac2027c9590775) (w 0x11c3e6804f091a 0x742d880110672 0x44406833880cf 0x43a05bc01d0b62)) (q (w 0x2b341ef83ef062e 0x1a0c45b810e81bb 0x10e420889e501f2 0x24bc06e8067086a) (w 0x9bc04b8ba10292 0x2dc22582d10f66 0xce43e6800117ae 0x11c4ac85b10022)))) (q (q (q (w 0x4419c84d9003a 0x4430040478b62 0x2a2408740678b62 0x1ec428e83ef13ca) (w 0x13ec1ce87ed0b42 0x1e5c5318097152e 0xc402a84dd09be 0x7a40f181e70596)) (q (w 0x16c400883390002 0x7402382a3054e 0x200c451403180ce 0x2de21a84370ad2) (w 0x2ed4154830f0d61 0xce426f8bfb00ce 0xa9c15185b10022 0xb5206ec01d008e))) (q (q (w 0x52401880dd016e 0x7402382a3054e 0x2dc0188b90816f 0xc416a40b7803a) (w 0x134c02a40dd803a 0x11c2d880110672 0x246c4f18d7480ab 0x1edc5b88717086a)) (q (w 0xce426f82e30002 0x11c15485b10022 0x13e422d89db003a 0xa9c17180dd09a6) (w 0x2b6c03380470552 0xce401880b700aa 0x37600e85b10022 0x1c5c37e82ff08d1))))) (q (q (q (q (w 0x144c28d8b0508b6 0x134c27c84df05ae 0x11c15482a70002 0x4419c84dd05ba) (w 0xb54033801d0b62 0x2dc02a8adb01ba 0x2202018c031003a 0xce4269881f029a)) (q (w 0xaa414785b10022 0x25c05b801d008e 0x2e440bf40318062 0xc456681e3003e) (w 0x16c400883390002 0x7402382a3054e 0x4423e83388063 0xa8c153892f0b62))) (q (q (w 0x11e00e80470062 0xc402384d310cd 0xc62d880110672 0x1a5a023c541012d) (w 0x16c4008833909a6 0x7420280558062 0x89c57d815880cf 0x79c2f8840317ae)) (q (w 0x19c0f481e303be 0x16c4008833904ea 0x19e02a8031003a 0xb44114857100a9) (w 0x71419c40b7803a 0x46a06ec5b10022 0xfbc06e80f1829e 0x17c41bc8ae1016e)))) (q (q (q (w 0x40f481e303be 0x742d880110672 0x2de03380550062 0x2e440008b490391) (w 0x742d880110672 0xf7c3c640dd80aa 0x118c04b82fb02f6 0x43c26e85dd0a36)) (q (w 0x61c05e80a7019a 0x15400084df0686 0x1e403a813f025a 0xce416a837901ba) (w 0x54c00e85b10022 0xf7c4b641098062 0x146c231809702f6 0x43c05f84dd0bba))) (q (q (w 0x464055812b12a2 0x1e403a813f0212 0xd0c1bc812d01ba 0x10ac0c384df05aa) (w 0xce4000815310ae 0xc400e85b10022 0x134c05b806700aa 0x19e2d880110672)) (q (w 0xb540f18cb51779 0x742d880110672 0x19c0d1837900aa 0xdfc03340b78062) (w 0x7c00e8055016e 0x100c08083c6803f 0x134c231834305f6 0x16b408784dd09be))))))) (q (q (q (q (q (q (w 0x4419c801d0002 0xf7c02a80310b62 0x7c02a83ef003e 0x103200ec0630023) (w 0x7e33e86b716a2 0x43578be11709 0x156008824c8063 0x197a031c2ff012d)) (q (w 0x47c36d40678022 0x4428540b7805a 0x3762d786c2817f 0x13b2080c0111861) (w 0x6a451641098022 0xa04292412b8356 0x44264412d8002 0x52600885ca825f))) (q (q (w 0x5362de8069180d 0x9320a7c6790e39 0xaf40f580690966 0x54e00881470062) (w 0x4415e89b10499 0x54e0a3803102a6 0xdec1f787b117c9 0x1c6c391815991e6)) (q (w 0x43c0a781cb0de6 0x25c3d980010aaa 0xc40a9843d0a9e 0x6a40f58065028e) (w 0x564308416f83da 0x5bc03485ff0c12 0x153c08780970f66 0x40a98555087a)))) (q (q (q (w 0xc40d480650396 0x7ac0f6814f028e 0x29626a80a482a7 0x53408e8c9d05a1) (w 0xaf40d4806509aa 0xc40a98069014a 0x29600081eb028e 0xae05280110055)) (q (w 0x29401584d511d1 0x31d2015c00102a6 0xf041f785390302 0x1ae008806a814b) (w 0x25a0a6c20d012d 0x145c04b41538a26 0x5be286809682b3 0xb220bdc511012d))) (q (q (w 0x44161417f8022 0x62e28083ac830f 0x25a0c7c52b012d 0x143c04b41918752) (w 0x69e00885948337 0x164a0d6c01109d1 0x14b404b41af8022 0x6de10780968363)) (q (w 0x1f420dec0110589 0x24ac04b41c58022 0x7a600884e683bf 0x25a0f5c999012d) (w 0x440ca41ed89f2 0x7be00889c0832b 0x25a0fec01110f1 0x140453842019096))))) (q (q (q (q (w 0x82628089fa840f 0x25a106c50114b9 0x2b4404b420f9372 0x8a62808a6e844f) (w 0x2cb211ac011128d 0x140453a42378a02 0x92e28086608473 0x25a126c0110b09)) (q (w 0x2dc404b42539072 0xa065bf809684ab 0x25a146ca4b012d 0x321404b42b1960a) (w 0xb1652680968587 0x20ca164c985012d 0x140439342cb8022 0xb9e280887285b7))) (q (q (w 0x3422102c0110409 0x140464542ed8a02 0xc3e0088aae85ff 0x25a18ac335012d) (w 0x346404b4317913a 0x84e28082128657 0x25a196c66b012d 0x441e543358d22)) (q (w 0xcfe3408096867b 0x25a1a1c5010961 0x442b0434d89d6 0x866280821886af) (w 0x25a0b1c163012d 0xb5c04b435d991e 0xd7e352809685af 0x25a1b1c0111015)))) (q (q (q (w 0x140416c433b8676 0x7d600881f485b3 0x25a1bccc65012d 0x12fc04b437f91ca) (w 0xea62d980968733 0x339a1d6c01107ad 0x4443a43bb8a02 0x75e00881d6878b)) (q (w 0x180a0aac155012d 0x25a1e3c5010022 0x140455343cb8832 0xf8628085c287af) (w 0x25a1f9c0110cc5 0x11fc04b41cd839a 0x8f6280823c87f7 0x101600885010811))) (q (q (w 0x982181c303012d 0xe9404b42618a02 0x10262138096874b 0x1a4a1cac395012d) (w 0x5c404b440b8a02 0xab6156809682e3 0x4600885010bbd 0xc82189c313012d)) (q (w 0x37c04b43218a02 0xc36186809681bf 0x25a184c309012d 0x1da446340978cb2) (w 0x6360c686d4881b 0x235220cc0790f69 0x47c36042b5856a 0x109e2a780548837)))))) (q (q (q (q (q (w 0x152086c10d00a9 0x295c32e411f823e 0x7940f0800c8857 0x78610c8054801b) (w 0x1b9c36f888b0c81 0xf2c16e82c883cb 0x10c61e180548797 0x12e2219c1f50d65)) (q (w 0x25342fb443d8786 0xfbc0f044438242 0x1ada11ec23d0786 0xc7c35b444983ae) (w 0x43c1e184328897 0xe7c2fb423d847a 0x114e41380548867 0x116e17a83551419))) (q (q (w 0xfd41ea80a10175 0x1fb420e8319064a 0x286063876f091a 0x1ab43f640bb8d5a) (w 0x17a4628865c8633 0x135409643d58ef2 0x1aec151830905a2 0xc9c01c80d9159a)) (q (w 0x23345ca823d0422 0x1aa42fb8c9119e6 0x109431e81230242 0x186c18c82ef05e2) (w 0xa8c5f040398d5a 0x33cc57982d505a2 0x1a24015801e81b3 0x3e4153880d05a6)))) (q (q (q (w 0x1acc67786bb159a 0x20645c98263093a 0x3642fb87ed0fd6 0x10442c586ad0d4e) (w 0x10ca00fc10f0072 0x2f9206cc6ad024a 0x1aa400f80bb0842 0x7e01c86ad01b2)) (q (w 0x7e00f84250c79 0x2b0201ccc5117d1 0x11dc0f440bb97d6 0x7b425483150d6e) (w 0x8f41dc83b103d6 0x1e1435d86bf06f6 0x22fc64884371226 0x159a06cc01f0d5a))) (q (q (w 0x238c2b4822501d2 0x7c15484350b4a 0x224c2d2412d92e6 0x4b4154891b086a) (w 0x152096c01f0d5a 0x12340f4c82719de 0x4b435481270c36 0x4b606c85f70786)) (q (w 0x1adc26a8c1b0d71 0x72c3448031063e 0x2bcc56682d50a52 0x127408787ef0d4e) (w 0x10dc21a837b07e2 0x186c35487011032 0x4b431e8121024a 0x162c00f80d90bee))))) (q (q (q (q (w 0x1a3419c401f8d5a 0x23cc47081d508ee 0x1ae400f86c10786 0x156c23b86b709aa) (w 0x1aec41384030d7e 0x17dc1ef861b06f6 0x1ec4221843714aa 0x18f417986ad0f0a)) (q (w 0x4b603386b281b3 0x1e6400f86c10786 0x10d43c283e704c7 0x10d2184c6ad15ae) (w 0x17dc090861b12b6 0x36431e86ad0612 0x154416879881b3 0xbd41d983bd1472))) (q (q (w 0x15ec43d83c312b6 0x7c36086ad0d66 0xb5407580988613 0x149c1be8ac68133) (w 0x85456e828f035e 0x72c0fb8be10d76 0x1ec420186bf0132 0x1abc184835106b2)) (q (w 0x1acc10e85d10af6 0x196c35a80db0252 0xafc00f86c10d56 0x20604080d90822) (w 0x124c07c84d506ed 0x79c0aa86890d4e 0xbbc0fb81f117c2 0x8f40b1889f0d66)))) (q (q (q (w 0x7c06c821d0f62 0x116204cc63d0102 0x58c44f80991722 0xd643d8821d047a) (w 0x36400f86ad05e6 0x135444840998102 0x1aec45086b901b7 0xe5c5ca839b077a)) (q (w 0x1b043568ca11146 0x26406c8411003e 0x72094c2d3051e 0x1acc2bd881d02c6) (w 0x104400f86c10786 0x1afc169828f01b2 0x4a600f821d0252 0xebc4e4837b158d))) (q (q (w 0x1b04355865b0852 0x72c04c80d9003e 0x2f8410a81f70d76 0x3c20aac6bf0252) (w 0x55465080a50116 0x20404c812917c2 0x22413e40818d5a 0x10e44308325007e)) (q (w 0xfe25e840304ea 0xfc3e28799023d 0x48430d86c1157a 0x36400f80810bee) (w 0x2bac35b408b8c7a 0x10e4413812c8133 0x186c00f86c10786 0x18f404085f70242))))))))) (q (q (q (q (q (q (q (q (w 0x1b041e18066814b 0x186c01f8799003e 0x36404085f70242 0x1f22033c6b30c7a) (w 0x19c1e080c708e2 0x2d74044886104da 0x186c04580a50ede 0x1ab404085f70242)) (q (w 0x61a033c63d01b2 0x1b841da80818396 0x1dbc07380e901d6 0x9243568c810786) (w 0x9241e180808117 0x1aa400f86c1053e 0x199a040c63d00ce 0x2fa403680910096))) (q (q (w 0x22c5be8c81193e 0xa7c091861b0d5a 0x4942fb801f0d82 0x20431e80670d52) (w 0x70408086888103 0xe6c35d808101ca 0xf0c124808b0872 0x48c30d86c1053e)) (q (w 0x1aa409285f7003e 0x15da040c63d00ce 0x1afa045c2f3077e 0x135406d86b70cda) (w 0x228434486b903a6 0x1aec08d805102ce 0xe6c047808917d2 0xef44e4808b06f6)))) (q (q (q (w 0x104443d829f076e 0x7c35686c11902 0x17dc01a80370102 0x1aa4091861b024a) (w 0x2df201bc63d00ce 0x15ec1e1803708a6 0x1aa4091861b0d66 0x7c360863d00ce)) (q (w 0x19745a180ec806f 0x186c036806f17d2 0x1aa409285f70246 0xdc040863d00ce) (w 0x1dbc1828b948117 0x23c3708092811f 0x320404080370116 0x48c092861b0bee))) (q (q (w 0x1ab431e80670d52 0x19e5f480ec806f 0x20601b80bb0235 0x1be036806f0cb9) (w 0x23e040808b816a 0x22c040806d00cd 0x44a045c0370102 0x9c45f08ae3076a)) (q (w 0x39c01b86ad04da 0x8bc0fd40a581d2 0x1ba05dc0910126 0x9ec0e080bb0bd2) (w 0xfdc3bb805f014a 0x39c01b86ad07d6 0x8842c140d98116 0x3ec08b810b010a))))) (q (q (q (q (w 0x7c35680e901ce 0x232042c08b006e 0x24c05d876f0352 0x2140e0806f0122) (w 0x39c01b86ad05e6 0x152042c08b01d2 0x2361fe879919ca 0x7c1e186ad010a)) (q (w 0x17c046408581b2 0x7c1e186ad010a 0x29202fc0d9006e 0xdc02f8af300ba) (w 0xe401b405d8116 0xe404780ee8073 0x20a201cc03700ba 0xd401b806f1582))) (q (q (w 0x19a01ac0810072 0x2b8c56d8a0502fa 0x2bca01cc03705a2 0xe601b8039144a) (w 0x42435c84771705 0x77435f805d91e6 0x10dc35d840306f6 0xe43548087086a)) (q (w 0xdc00f86c10d5a 0x1a9a01cc0350bee 0x3d4124805f8cea 0x10043e0832503ba) (w 0x1aa40438acb0d76 0xdc00f86c10d5a 0x19e01c80350bee 0xaec34481d500b9)))) (q (q (q (w 0x3d43df8af30d7e 0x1b0435d839d064a 0x17dc0338037003e 0x1ab43b7837b006a) (w 0xdc043803906a2 0xdc3568b110d5a 0x108c17e405d8072 0x2b0440b865c80cf)) (q (w 0x174033406f8d2a 0xe601b86ad0072 0x40c16880e90869 0x2fa408c8039020a) (w 0x112c087405d806e 0x1ae41f8837b09aa 0x74460d8435086e 0x414353805d0d52))) (q (q (w 0x1a240348be90232 0x1abc01a85f715f6 0xdc01c80b50cba 0x23cc33e809880bb) (w 0x21c21c86bb06f6 0x7c36086ad03a2 0x1a2401a85f700d2 0x46407187c916b2)) (q (w 0x19e01b80fd0072 0x20633e8d5f0131 0xb5457181f30d76 0x38403386a905a2) (w 0x1a2403481190f92 0x1b0402e8b5901fa 0xd42fb8037003e 0x2d403786af0072)))))) (q (q (q (q (q (w 0x171a01ac0370072 0x32bc13140398d5a 0x17601b86ad0706 0x1b02033c7990861) (w 0x7202fc01f00be 0xdc1e186ad02ba 0x1dec575842e80df 0x562042c01f0d82)) (q (w 0x21435d8a550762 0x1b0435681af0a3a 0xdec11e83df003e 0x296400e408b886e) (w 0x2b8c5c8806f0786 0xdc359857b05a6 0x1aa400f86c10d5a 0xd430d85f7024e))) (q (q (w 0x23cc3d481d8811b 0x135435c84ab11c2 0x22c20a8413085e 0xf7c355865b0d6a) (w 0x1acc2bd81270d52 0x1afc0b5801f0d82 0xd430d843706f6 0x944037808d0d76)) (q (w 0x2b8c1248b910d4e 0x1aa416982d5051e 0x17dc359857b024e 0x1b0401b80350c36) (w 0x7c223406f803e 0x22c0418c1a8117 0xe1422781ac8107 0x1adc493866d08ee)))) (q (q (q (w 0x1a2404186b909aa 0x2b8c0b581e30d4e 0x1aac32d86bf06e2 0x7c360803707be) (w 0x1bc5ef86bb0396 0x1742fb81270d52 0x202041c0350c36 0x2b340f186890062)) (q (w 0x2b2c087812b0d3e 0xa1c1f783f9088a 0x2f7c35d808307fe 0x17dc09386a900de) (w 0x7c36086ad00ba 0xc601a861b006e 0x10e402ec2090465 0x1a24015867c80df))) (q (q (w 0x58c34f82bb021e 0x59413c85f71946 0x10e427e8caf086a 0x1ab403784d50d6e) (w 0x2b340d581a9006a 0x7c01b80311202 0xac4e986b88057 0x7c21c81cb0d82)) (q (w 0xe4c35d402b8062 0xdc35684350056 0x58c010402b8062 0x2b8c083881d03c6) (w 0xe243548371051e 0x17dc2088acb024e 0x318421a84390d7e 0x7c36086ad0056))))) (q (q (q (q (w 0xc401a861b006e 0x58c3fc80848043 0xa3c16a881d0492 0x17dc09386a905a6) (w 0x2b2c1bd8389072e 0x1ab421a84390822 0x186c01b801f0d82 0x8401886bf006a)) (q (w 0x1ab43ff84348057 0x2e44571406f806e 0x17dc09386a905a6 0x186c01b86ad18c2) (w 0x1bc35d802b006a 0xb4a010c0310042 0x8f4630402b8542 0xdc35681270bee))) (q (q (w 0x1b02018c0350c36 0x9bc35f801f087a 0x1aa401b82a105a2 0x72018c0210062) (w 0x843ba83c307aa 0x1ab412a406f806e 0x2b84112821b0062 0x72018c021006e)) (q (w 0x107c0188be717ca 0x88c471806f00c2 0x1ab4150877515c2 0x51c0a280370786) (w 0x1b04359857b0042 0xc1c02f4031803e 0x1aa409385f7195e 0xdc35681cb0062)))) (q (q (q (w 0x72018c0350c36 0x49c2fb8383195e 0xdc1e186ad0d52 0x1acc2bd80350c36) (w 0xc4015801f0d82 0x112200ec021006e 0x25ec46f40218786 0x8426a86b90d66)) (q (w 0x1aec1e186c119ca 0x6f2010c6a70d5e 0xa3c15486a9060e 0x2e541c680210812) (w 0x318c1e1801d0736 0x8f41c18caf021e 0x19a010c6ad18c2 0x1acc21286c10af6))) (q (q (w 0xe0c6578021086e 0x2afc02a40218d5a 0x1acc16586a68057 0xd65f184348063) (w 0x2b2c211838917c9 0x136c3cd4035806a 0x45422d40318062 0x46a01bc6ad0072)) (q (w 0xdc3cc80d31582 0xfb4356815d07ba 0x8c201bc79907ce 0x4741bd806509aa) (w 0xdc50586b30072 0x1e641f6879b0062 0x1abc19982f7006f 0x2b0408b40398062))))))) (q (q (q (q (q (q (w 0xe4359405f80ca 0xc2c1e7805f0d72 0x13543cc879b006e 0x8b435d40378f36) (w 0x1a2421b8a5906f6 0x1ab4179840709b2 0x1adc35f80210bee 0xdec475825a8073)) (q (w 0x1ab448d84370072 0xe635b80310d5e 0x1b04087857b03ad 0x1ab4212815d0836) (w 0x135435b80390d66 0x1a426c86888073 0xc4357803900bf 0xaa018c0210bee))) (q (q (w 0xae01b80310786 0x1543cc821902c5 0xe24359857b0063 0x10d421c86c11596) (w 0xde1e186ad091a 0xf0c01b81e90055 0x216c58982d48057 0x1aa434487750576)) (q (w 0x135435c8b0d1abe 0x2b0435384310792 0x1b046728a0d003a 0xd5434f86bb03be) (w 0xfe43b7838f06a6 0x17dc20183ef1146 0x1ab401582870042 0x13542c786b8806f)))) (q (q (q (w 0x1234360857b0822 0x14741c986bb0d66 0x10d456583230ada 0xac01b86ad050e) (w 0x19f402f86b88073 0xe435b405f9036 0x328c0b1810f00be 0xe4c20f869f0d76)) (q (w 0xdec3598037086a 0x17dc356802b050e 0x123402e40218042 0xac1438021047a) (w 0x2cf421a40218d5a 0x63c4f786c08057 0xfbc1e44037803a 0x49401e40398f36))) (q (q (w 0xbd418e832f0012 0x11340fe405d8842 0x190c091862280bf 0x70c37140618dba) (w 0x194c07c873e80cf 0x20601686d080df 0x1b9a041c4d702c5 0x25b40f786e509aa)) (q (w 0x1cc1a0408591aa 0xb6c02180850dbe 0xf7c451831b11d6 0x4842fd88cd172a) (w 0x190430f831d0dc6 0x1094210841d00c2 0x1c4598880e810b 0xadc0fa408b8382))))) (q (q (q (q (w 0x203a046c0710c76 0x22a40fa408f8d3a 0x23c038808d0246 0x244c1948b950086) (w 0x244c475802f00c2 0x21401787ed0f12 0x1094030841d0842 0x10c66d81f4810b)) (q (w 0x2e5419488eb0116 0x421287ed1226 0x236210841d010a 0x153c047ccdb00a9) (w 0x3fc62640998776 0x4009800f0132 0x400f8425011a 0x336c202408d810a))) (q (q (w 0xca4475808b0086 0x1bec3f68913172a 0x2140008425011a 0x18a2045c421083a) (w 0x23630286490242 0x48402189f30bf1 0xd141908be48133 0x4842ff809906de)) (q (w 0x109404684210822 0x264097863e8133 0x2141dd8001003e 0x1872042c4250116) (w 0x184c02183a10b1a 0x22c046808502da 0x23a042c4250822 0x152045c001101a)))) (q (q (q (w 0x2141dd803f0f06 0x23e000801f057a 0x17cc294893700a9 0x1e0c24e808b011e) (w 0xeec01f8001003e 0x494358403f810a 0xc2045cb4d11ce 0x1f9c13382770882)) (q (w 0x100401d809d05d2 0x1074042808b00ba 0x1012018c03f0776 0xba40508043056a) (w 0xc9407980c5003e 0xfc02e84010f82 0x7e0428031083a 0x2742a684410021))) (q (q (w 0x1f0405083250086 0x51c02e82e90802 0x1074042803f003e 0x76c47a86ee8023) (w 0xc61f88a38803f 0x14c201dc0d70815 0x76c361403f852a 0x1f5c02a401f803e)) (q (w 0x1c0448a843880bb 0x2cc3fd408b85c6 0x2b4c21c408f85c6 0xf3421c4099814e) (w 0x23e0478099011e 0x2662a886450dc9 0x282c1d582f1135d 0x62c0b1409d814e)))))) (q (q (q (q (q (w 0xbbc5658a548143 0x67a052c2eb05e6 0x23c68a40a78396 0x2d61f780b393a2) (w 0x63c0b8882107d1 0x35e0b189a68177 0x1f7206ccb95134d 0x2ea06dcb3b18a2)) (q (w 0x303406d40bb82c6 0x7942d386ee81b7 0x162414d835b0932 0x1e92033c19300ce) (w 0x190419980670822 0xeec0f04067995a 0x38e4a688ea81c3 0x48c1e240e5886a))) (q (q (w 0x2cec62887da81cf 0xb436a40e9981a 0xa8c0f1893681d7 0x2f4400082d105aa) (w 0x3be6a887d281db 0x466d844101d9 0x3d66a8872881e3 0x3b43e780ef021d)) (q (w 0xb4078861d0d4e 0x466d84dd0102 0x9cc49b4081816e 0x2034076808104de) (w 0x2060008cdb016e 0x3b60e683490731 0x1eaa077c0810efd 0xb7407686cd0742)))) (q (q (q (w 0x1e4c26c80f70da6 0x23543cf892f01de 0xb43538131015e 0xcaa076c081056a) (w 0x1b4c16e86cd032e 0x1364077811d01ee 0x1e7c02985b50f26 0x1a9c09880af11aa)) (q (w 0x2d6c04082b5005a 0x3b40a3825f0416 0x1a9c36388d50f3e 0x3b604082b5005a) (w 0x4746a880bd07a1 0x1a9c09880af152a 0xb446a879f056a 0x2ec46a840f18102))) (q (q (w 0x27c08a813107be 0x3c403c80750fbe 0x1e7c15a86a70f26 0x27e040802d11aa) (w 0x27c4b685dd0699 0x1f7c05488110da2 0x3c403c8075022a 0x23543cf80530f26)) (q (w 0xad43538131015e 0x3b401686cd0102 0x9c1604053816e 0x23542dc802d0db2) (w 0x2045fe40278102 0x3b60f6837e813f 0x84c26c830d016d 0xad4353805304d2))))) (q (q (q (q (w 0xb404088d50f3e 0x35407a80ae816f 0x55c12280bd018a 0x1e7c15a86a700a6) (w 0x2f6016808111aa 0x3aa078c02d0da2 0x1f3c6a8809f004e 0x1b4405b80f104ce)) (q (w 0xb4353805301de 0x1b4205bc081056a 0x23543cf84dd004e 0x1a9c13482671aa2) (w 0xb40298081056a 0x2f4013c0eb0f9e 0x35404e40bd813e 0x55c36880bd048a))) (q (q (w 0x1a9c46a879f00a6 0x9c04082b5005a 0x1e7c26e80b7013e 0x75c013c08111aa) (w 0x14e0138054805b 0x14a02ac027017d 0x6d43be40818186 0x1ce41af872c813f)) (q (w 0x9c1e340b78aaa 0x3ae1dd8052817b 0x7f205fc0bf0e59 0x11e436a803119fa) (w 0x20a405580a91026 0xc405f40a98182 0x1aec41484790156 0x7f2054c0270152)))) (q (q (q (w 0x30636a80bf88f2 0x39a077c4d70605 0x193c0c680f90ab2 0x3c600086e90b12) (w 0x2de05f854f016d 0x2fe05b8c0d0d75 0x3d6129828d0505 0x3c207dccd30365)) (q (w 0x2fc05486310196 0x2dc35d40a98e76 0x10da054c6d50152 0x6ea05bcbe50842) (w 0x9c0dc40bf804e 0x40e013817e81e3 0x12e2082c0270379 0x9c43b4107804e))) (q (q (w 0x44e0138c7a8217 0xfca00bc027002d 0x9c0354117804e 0x47e01386f880d7) (w 0x1032094c02702f1 0x9c080412b804e 0x436013810c8203 0x382096c027084d)) (q (w 0x9c02e40e1804e 0x1763c88052804f 0x193a098c0d30231 0xa8c0274145824a) (w 0x2860508b6a809f 0x36a0a3c54707c5 0x423540db8002 0x59600082ac82ab)))))))) (q (q (q (q (q (q (w 0x4ca0b3c393143d 0xe2c1ca41338002 0x2c600080b082d7 0x14a088c00b0221) (w 0xbb4029417985ce 0x1aec3b686a882ff 0x62e65d8052830f 0x2fa0c6c54b00a5)) (q (w 0x4120cbc10908ae 0x3f400f41058492 0x35401687328353 0x1f5c26e8753021a) (w 0x14a016c075023a 0x8d432a410d8f2a 0x6ae37781d10db6 0x18dc3b382570759))) (q (q (w 0x1c440d5808702ce 0xccc39140878dde 0x104432a821d0f4a 0x21c30888bf01d2) (w 0x13343ad84d30be6 0x21e3a086db0002 0x3a606580ef00c5 0x40a0d5c54700a5)) (q (w 0x13540ce41038492 0x153c07541ad89ba 0x128c19986fa835f 0x6b42ed8189087e) (w 0x199427984df0cd2 0x254a0dcc4d9026a 0xb5c02981bb8aa2 0x4d426c84f30372)))) (q (q (q (w 0x176a0dcc1ad0bb6 0x1f7c16b805f0376 0x19454a8d448377 0x74c0d980f10bfe) (w 0x6f633480010fba 0x9840de812f0cb9 0x6940d085e70376 0x66426684d70286)) (q (w 0x1f7c0dc85f3033a 0x4d60d681350312 0x1c3a02fc05f0fbd 0x15442a287cb02d2) (w 0x50e2ed82e305d2 0x178c2b3416980a6 0x14a0c4c08512e6 0x86c0ac419986ce))) (q (q (w 0x844071419d844a 0x1ec01380e39226 0x45400980ab12a2 0xdb208ac0a301fe) (w 0x4bc0b1843500d6 0x1f8422682e10052 0x4542f48383141e 0x4563bc8001003a)) (q (w 0x58c21a83cd0549 0x4e4226812d00e6 0x46c06681550ef2 0x400e81150232) (w 0x10d40968162822b 0x24641c888eb025f 0xa402587d7171e 0x2a84628866701c6))))) (q (q (q (q (w 0x400e8115001e 0x17e4090863e822b 0x69626d81988343 0x10d402983ef00f5) (w 0x4b40d28163035b 0x3f404681a10b12 0x4540b68001003a 0x58c6b281ac811b)) (q (w 0x46c03b8001003a 0x5b408a8121011a 0x6946b0812c834b 0x5b4000801d0242) (w 0xb2c32441a5822a 0xfbc22d807b0342 0x10d448d843707ce 0x694007816d02c6))) (q (q (w 0x454046811b00ee 0x283203bc001003a 0x1da046c3e702ba 0x1de000801d035e) (w 0x46e30581210c9d 0x183c272823f0c0d 0x10e41ef83ef09b6 0x2c40328450834b)) (q (w 0x2cc21680a30c0e 0xe1c1f3836f086a 0x2c626881a50ff6 0x2cc05184c50c95) (w 0x192a059c7fb07ce 0xfbc26d8653037e 0x754059843907be 0x134408d80b10242)))) (q (q (q (w 0x4540b68001003a 0x20dc09840b180ee 0x6d405880a300fe 0x190a03bc077022a) (w 0x1dc051c5ff0242 0x1c4203bc11502da 0xdb41588189020e 0xb8c17582df07de)) (q (w 0x2c62f4800105ca 0x29417c82a9004d 0x6d41f788eb00f6 0x58c1b98320804f) (w 0x9c21a8439083e 0x7403b80b1006a 0x1952013c1150002 0x183a03bc6110242))) (q (q (w 0x602059c6530242 0x45617583c106da 0x1c940f380711195 0x4c00481350002) (w 0x2c4051411b801e 0x9c2f9816d0236 0x2ed405382d48147 0x129c2b3827f0d0e)) (q (w 0x19a40a0813d002a 0x10642f38139026a 0x171c05283530696 0x41f683ef11d6) (w 0xaec5ac80350bd2 0x58c1068aca814b 0x29421a8439014f 0xe8c1904035806a)))))) (q (q (w 0x2ffc08f40a58412 0x21403b80a50166 0x28c01a81a102c6 0x10e40b680270be6) (w 0x17cc26f84350822 0x1e440354077804e 0x1dc1f780b309b2 0x5b4000801d006a)) (q (w 0xd605180270be6 0x38c44681a31195 0x30fc0f380710706 0x28c01a87790e4a) (w 0x9e00080270be6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(3,98967590600839),(6,810745251450986635),(8,9335047882586253582369),(10,657604719695413264),(11,16949685328359529442341665865445228578),(13,1139547609016713330),(14,12214255649),(15,138551351279677),(16,12215099446),(19,118210453241889),(20,13893189777),(21,118761148924061),(22,138550210289788),(23,702645114417717281),(24,14430126233),(25,10537255051),(27,616568192985699061862599409712),(28,126458401308791),(29,968374536943755379),(30,107212048482320),(31,4169256927072885145629),(33,14362001441),(34,119311441264664),(35,9298276030114096889970),(39,1139547610627449013),(41,999542),(42,8187994167),(44,702645109116059681),(46,1917046),(47,80273610948726),(48,878307490923741217),(49,8486470661086043594866),(51,475416127140564098874016751663),(53,8188272695),(55,1116978477548396571),(61,16643973175),(62,128103306305670),(64,2039926),(65,129207449084018),(67,138554639835260),(68,114910240563337),(69,118761417466009),(70,65592158687829977543671948),(71,14161666199),(75,824258247879999602),(76,5111761500860208628427939373244448),(77,1974318),(78,9187559539076125843607),(79,8486326530504804843567),(80,995412080043081874),(83,8154429269412297588893),(84,16107331696),(87,1753174),(90,136904701567183),(91,139102651023554),(93,76473745654659724179161202),(94,8188223575),(95,26391433494542),(96,16107094128),(97,2039931),(100,100616656593031),(107,1121514518675570802),(108,9187469458837106868369),(109,100615851221056),(110,9298240005715929563200),(111,9335174016364524871794),(112,16644489331),(113,139102650908817),(114,120960709050513),(115,292766415130435609),(116,1035946124077326450),(117,966771),(118,76473745650166571254595698),(119,968387731620257906),(120,26391433527310),(121,972877035583225992),(122,626465971271593633750669525106),(125,72544182757550839889780753),(128,508942496047759407),(129,101709188038688),(130,101709188136992),(131,8389599347),(132,62129386946608),(133,544983387358937113),(134,136354878636154),(135,14362787926),(136,6936786505969716887691),(137,508942495779258400),(138,14430003320),(139,16913350774),(148,12885868608),(149,7084333429812051099662),(150,8188223543),(151,972895730837438519),(153,9150458859502760444038),(154,94018043199622),(155,873796743799586950),(156,124804368777350),(157,1035913683047768091),(158,873791246241448070),(159,873793445264703622),(160,873797843311214726),(161,69520835564681746829066359),(162,8855139778499468075025),(163,544983388365709337),(164,7919722555),(166,100617462112370),(167,8855364976076176875535),(169,134155586912370),(170,12953477266),(172,134154512908402),(174,995414829090488477),(177,121510464962674),(178,76473745587108477003858034),(179,136905372483741),(180,69520835564681746829066362),(181,75264524637600319951880306),(182,14429650968),(183,134705409581170),(184,1139547609688113266),(185,1121522765482541251),(186,7158165463545855164550),(187,126455515504777),(188,126458199490675),(189,124808731189362),(191,136354877882483),(193,76473745650166568704155762),(194,1080969473349263407),(195,76171181937668212268646432),(197,126456052007027),(198,8188223591),(199,139104933027954),(200,118211661160562),(202,4612208499212188868637),(203,35969712561610621612056590),(204,15436038199),(205,134704335839346),(206,115461137539186),(207,4612194984014454849553),(211,563017030879117372),(212,1135012669616644157),(213,8188272727),(215,942135),(216,136905641074802),(217,355820107844632593),(219,100617327632498),(224,11745280145),(226,292766965087731744),(227,8523364136590689583238),(230,1139547609687761010),(231,3947959048583220944913),(239,1139547610761887858),(245,139104060350578),(246,1139542662825287794),(252,118761685893234),(254,8188248123),(256,124259646742642),(257,118211526967441),(258,544992736429408312),(259,127005875036275),(263,1099002568255373426),(267,118210386133016),(270,138552357912721),(271,8855473096552094556231),(275,124259378307186),(276,824250001341431923),(282,292766414593564689),(283,69519986919880963575111795),(284,9298280537015010918515),(286,119309226369078),(287,544997684231733304),(293,121510196109427),(294,64877293428783),(297,1139547610090455154),(300,12349530247),(306,9187523495984113393817),(320,1139547610761625714),(322,1117024664419229808),(323,136903157891229),(324,549472143847866394),(325,1117021365884346474),(332,508963937799643153),(338,124258908258418),(345,98967590600871),(348,1007736),(353,1139547609687883890),(354,1139534962821079154),(355,508950193568604177),(356,1121520564311597170),(358,76473413581729653935284369),(359,98967590600827),(363,13087719538),(364,100616455118963),(365,136353804116083),(366,15705358563),(367,14497276099),(371,126458199466099),(374,136354877857907),(383,1117005965272440910),(391,508963937799495697),(392,833228057832972320),(393,9335174024612338483314),(395,7158165463546593362034),(400,72543703606147162779549811),(406,9187559539076192968818),(408,8486470661088258408595),(410,1017931725567844466),(411,1040449725516931207),(413,76473745650164368942637170),(414,453131393597983050157349142554),(415,7933041317829701451890),(417,69521167655616869062197363),(419,15436046438),(427,571983612963129057768741756960),(430,9335174026808475754610),(432,4868323061667661309640852731199628),(433,68727396327483),(434,43985767284750),(435,15436013623),(436,7084297404314104045593),(437,414381198463688730),(438,119311441690744),(439,1139528917117927618),(442,1116998273120706712),(444,963869287847886962),(447,9335174021863425343602),(460,1139547610090717298),(463,139101241286801),(466,76473745587108479151554674),(467,995411529817456834),(468,1139547611097440370),(469,117661972979858),(477,1007731),(484,126458199982199),(485,9187564044872695849074),(491,119311172780147),(496,9335110966519497171059),(498,45943719589395722869792800),(500,1121515618656944322),(509,9335173996571838972018),(510,1121515617918664857),(519,1139529465933963416),(533,968354193495605302),(550,80273610948731),(554,12885909568),(557,544757698065646745701106008216),(568,7969804172997873025160),(572,16107135088),(573,69521204589669852747317382),(577,623996737628375285744263356448),(578,72544182757539843632652302),(582,16980312221),(587,136355549880488),(590,139101174407321),(613,1135039063399211180),(631,4169428079254035619857),(633,1053922586415644795),(634,1058451475146006592),(642,16980246685),(643,4612194960923368480800),(644,74962034432816043828830234),(660,106114617516185),(663,7600923335263932358715),(664,508942496047685664),(671,1139531666031222972),(690,1058412439932821594),(700,15704498299),(704,67078128672827),(731,76171181892589330746490928),(733,9298240005713512898618),(739,114362632650909),(748,9335151500565276950684),(749,1035908187906162790),(755,1080944184179867760),(756,14429692051),(757,702641815480746012),(761,1425454),(762,7158165463547801387146),(766,118761685377159),(779,684627416971264024),(787,105561304514607),(793,549504033309073455),(796,1116972981198831736),(818,1053922586415644778),(819,10335953035),(820,927821796849270862),(823,4464621029225755320337),(824,80273610948698),(826,562985691509096496),(827,72544182757543142167535630),(829,1116978477884440669),(834,614087780320883600220469518383),(835,1135006073687965820),(844,139104932716738),(845,1974395),(849,1695867),(856,810742502202245148),(869,118761685434513),(888,1117019165250478158),(891,76168082564871418391527452),(922,534850550051491072194787803270),(924,14563598391),(952,47153420190272548759887888),(953,8486326530506415587471),(956,14429593735),(960,74961887021007882399752251),(962,120960507723921),(963,126456119541907),(964,702645110793838625),(965,508942495779250208),(968,1917051),(970,136354878636151),(972,136353804632183),(973,136354878374007),(976,118209782169742),(978,414381198463688733),(982,109962371203209),(983,118211527385238),(984,1769677),(994,14429659278),(995,14429667481),(1003,2064507),(1005,1134987379708313724),(1006,864771402066083904),(1008,86322065752122),(1010,644073574545883183),(1013,139102114037913),(1014,139103053611202),(1024,1135043459901522039),(1030,139101174358189),(1034,8855121781696299016225),(1037,3948067152569081397327),(1042,136353804116026),(1050,14430003350),(1051,10470252679),(1055,114358941212808),(1071,44131105699797613446176793),(1073,1035913683047817277),(1077,14430109849),(1079,972895731307430035),(1091,118761685803158),(1093,4612167953620597694493),(1114,1117019164310954048),(1116,13892763783),(1119,16175038609),(1129,475412500584520231465588883470),(1131,8523269561548874670223),(1133,14429610126),(1134,118207634554904),(1141,119311441690818),(1144,118211393167510),(1145,563012083009585200),(1149,136903694032953),(1161,139102718017681),(1163,118761685926095),(1165,1802441),(1192,136903627784342),(1193,13087727702),(1196,139104932995265),(1213,37783101309053013278023727),(1214,113809789468811),(1224,562999985160208413),(1234,9187577558973267239112),(1235,136903963369680),(1249,7600923328665922953231),(1259,1228939),(1264,10470211730),(1272,8486331036855090684078),(1274,118209245298823),(1282,120956816359563),(1286,8117522241875204046988),(1290,11745280135),(1296,139104597278893),(1302,66498742345067553988214924),(1305,118211594018951),(1323,968374534997622918),(1324,132505916858562),(1329,139104932724930),(1352,101167351849095),(1354,12282175630),(1355,136903225057464),(1360,13624287371),(1365,1121530463137489065),(1370,12282183827),(1381,121509458231453),(1382,819754099772031030),(1385,119311374639250),(1405,11745304711),(1413,8486470663288824971398),(1414,4612194960923368357905),(1421,5608490317826732245016),(1437,12282110087),(1443,12349530259),(1450,4612194984015260254237),(1451,9298276032309361516649),(1452,11745337483),(1455,16443400371),(1457,12282282131),(1460,12282183833),(1462,9187577554575019221164),(1466,16711868624),(1468,1974499),(1472,100615448510488),(1479,16913080476),(1480,136902151110825),(1482,116562259886225),(1492,131957033476281),(1498,1053941280395296874),(1504,1080981022584717456),(1522,118211460300994),(1535,4612231017210392829981),(1536,114912791191690),(1542,12282208403),(1549,481917598943272974),(1550,486447588594638895),(1556,1053942371987087403),(1561,1121523315305357481),(1563,136902218285209),(1574,11745312913),(1576,10537279627),(1584,118760276205713),(1591,4612194984015327354909),(1594,118761484468369),(1608,139104932610193),(1618,136903090782365),(1619,103916131229862),(1623,136902218064017),(1633,1139535513248047272),(1634,1117021358501781547),(1644,1053968764628787306),(1648,1117010369157455950),(1652,10201554968),(1655,12214820918),(1659,1135033564296872055),(1661,1117010365802012700),(1662,1117024663345487984),(1666,136354877857850),(1670,1116971880411979792),(1673,1080990362393010288),(1677,13825433678),(1687,1053968771004162154),(1690,13892821131),(1691,1080990368768385136),(1693,118209782104209),(1699,13893034119),(1706,1117010364996706320),(1707,15906685155),(1710,14429913271),(1711,4612194984014454841361),(1714,9664684048),(1719,1040438178900009098),(1722,74962256217145972794523792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10d40b1808b122d 0x1ac00e403587e2 0xd601a802680ef 0x11e09c8137008d) (w 0x1f1c042c0ab0061 0x92c21a408b804e 0x1f1c045803107ae 0x11c2013c035004e)) (q (w 0x34c08c801907e2 0xd41f880f2806b 0xf7201ac01901a6 0x472045c3db07ae) (w 0x22a01ac0d3006a 0x1618580d3000a 0x1943618c1b0dcd 0x306c304408b830a))) (q (q (w 0x61404581270bf2 0x1e40b68a590be6 0x22e408e816300ca 0x34c00480270ef2) (w 0x1426a8079806a 0x10d41258118800b 0x3aa045c0d307b2 0x22c1f780a385da)) (q (w 0x1902045c005004a 0x29601785fb0242 0x22e069808b0239 0x2c66b2812708a9) (w 0x9c01a816d00a6 0xdd415740b38ef2 0x20dc1f78a2d0b42 0x17f4519814d0336)))) (q (q (q (w 0x357408e87730232 0x140598367003a 0xe741a983551782 0xcfc0b187af14b2) (w 0xd43bc80d30012 0x8fa059c08b004e 0x2054303860f06d2 0xf7c03c84f5024e)) (q (w 0x8c2fe8a59134e 0x1445c811d02c6 0x2854059808b02da 0x9c01a877901a6) (w 0xca404940058012 0x2d8c23782a4806b 0x22e03386e680f3 0x24c04a817d0081))) (q (q (w 0xac05384348083 0x49c58d402b91d6 0x1b742ff88350062 0x9c1e082e3001e) (w 0x1ebc1d34095800a 0x5b2018c0c70062 0xac01880a7814a 0x2544758435004e)) (q (w 0x17e409386c28057 0x3f402d808c8063 0x217c3ee405b87e2 0x10ec1f8804500b6) (w 0x1401384230bd2 0xfc4052804480b7 0x9c0534045804e 0x1160228438811b))))) (q (q (q (q (w 0x254022805b17c9 0x1f140448470808b 0x85c46e83f10f8e 0x540a0813d024e) (w 0x25400280270fba 0x29641b040158bd2 0x108c015405b8f8e 0x34d4019804900b6)) (q (w 0x254022801501fa 0x13404280fe802b 0x23406387c50232 0xfc43654015802a) (w 0x58c21b402b818e 0x1bb45ff86ee808b 0x194a024c6c30c82 0x7c02481230dee))) (q (q (w 0x2dc21b841102ba 0x1261f780270026 0x41c2f585050fb5 0x1243ee86390246) (w 0x9c21c83ef008a 0x116015816d000a 0xfb4475834f0081 0xa421c82e1000a)) (q (w 0x116015804500e6 0x4f40918c610d61 0x9c3ee8141027e 0x21ba024c8db000a) (w 0x129c5da405b819a 0x179c0e984cb11e6 0x50409f813d0fb6 0x16c3ee8139026a)))) (q (q (q (w 0x244c02480710be6 0xdec0028027172a 0x1260b682df0736 0xdb40098d3b00ed) (w 0xe44600804911d6 0x540158045071a 0x34ec097801c8057 0x3c1c888eb0016)) (q (w 0x102005c0150056 0x10e41f688eb00ae 0x1b4007800510d6 0x141c6800a800b) (w 0x17ca002c0150056 0x23c1e9400b8392 0xb5a00ac8f10602 0xe4410188eb01aa))) (q (q (w 0xdba015c437086a 0x10840b1842500c2 0x1f5c1dd80b10056 0x9e002802702da) (w 0xeec44387eb03f1 0x1406383f10fae 0x150c0294005804e 0xae67781fc804f)) (q (w 0x14a022c4bb03bd 0xbec0a3404985b6 0x16e124810080af 0x186153818305a5) (w 0x17ca038c055021d 0x95c073407386ae 0x9e1dd802680ef 0x1e2a042c4dd0be5)))))) (q (q (q (q (q (w 0x13642f94017802e 0x23645a80528113 0x14a04ac0050219 0x14d417a40a7868e) (w 0x2ce061818c8163 0x5c2031c0cf00c5 0x62a022c04507d2 0x12dc0ef40b78186)) (q (w 0xe6426c82dc818f 0x6542818990819b 0x10dc48d839c819f 0xf240b580d681a7) (w 0xe64056815481af 0xcec5c840ad84a6 0x2b46ab82811986 0x11840308b6c81cf))) (q (q (w 0x186056818f01ce 0x17ca056c07b00b9 0x30c0cc40e789be 0x41e1b380ea81e7) (w 0x35940ea8069017d 0x5440cc84791a36 0x1d441a3806a817f 0xb5c07285f3017e)) (q (w 0x404184d709b2 0x14a4167406b820e 0x359427785f3101a 0xe7c0cc84791a36) (w 0x127403584d7015e 0x416b8367014e 0x15c15c4083820e 0x2bc0cc8d1b19d2)))) (q (q (q (w 0x15c1a3805480af 0x1ac05784d70106 0x37a02ac36700ba 0xfbc07184350642) (w 0x15202bc17316ea 0x1f5c0cc405581e6 0x7e202ac05500d7 0x133402e408387de)) (q (w 0x17a02ac05506ce 0x29e004800f0026 0x1fa05fc1570be5 0x57c2f9407f836a) (w 0x1d603a85f281bf 0x8da072c1b509c1 0x2bec2f940f3836a 0x4362fa85f2820f))) (q (q (w 0x27c208dc1c10be5 0x6d43c3411f836a 0x4be0da81c68243 0x1dca098c1b502ed) (w 0x6d41984135836a 0x4f65ac85f28273 0x17ca0a0cc4d0be5 0x6d4095414793ea)) (q (w 0x3600685f28257 0x17ca016c02d0be5 0x3342f9414d942a 0xee01d85f2819b) (w 0x33a2021c0050085 0x2c42b8410b8216 0x9d413283fd090e 0x55603481968163))))) (q (q (q (q (w 0x1520abc4db00a9 0x2b6056805589aa 0x1ec20aec16314b1 0x1c2058c0b10806) (w 0x1e440ab812d0106 0x156056800100aa 0xae353879b0055 0x43a038c0550002)) (q (w 0x1abc02b85f709de 0x1ab426b8c910112 0x435d80710d6e 0x63435b40ad80aa) (w 0x402a80710186 0x20c1e48362825b 0x1b0409684d70d66 0x402a86a7015a))) (q (q (w 0x1aca056c4cd00e2 0x15c1bd810f1036 0x1ab434c8a630d5e 0x2b435c80710d6e) (w 0x1aca02bc0550002 0x55e14e812d96aa 0x1b04010863d0d4e 0x2b435c86bb00ae)) (q (w 0x1aca02bc00100aa 0x256435786c11116 0x2b435c805709a2 0x8431e86a700e2) (w 0x135402bc00100aa 0x75403480f080e3 0x9343cc80e30bee 0x136c61486af0d66)))) (q (q (q (w 0x1aec02b86ad010a 0x15400086a700e2 0x1aec09686b8815b 0x2b4360829d00e2) (w 0x4010863d0d4e 0x55c36040ad80aa 0x15c26780ac81e3 0x13c2078acc815b)) (q (w 0x30cc00086ad0162 0x13c63786c0809f 0x18f411e84350822 0x1ae426786bb0042) (w 0x184078404f8002 0x1aec03886b9009e 0x18f402b80ad099e 0x402a86a70042))) (q (q (w 0x189a027c1290003 0x422a40558002 0x93c3c5847880af 0x13340cc808900ae) (w 0x1c608385e680c3 0x2b60a887eb0215 0x8146b283df1225 0x2b468d847709de)) (q (w 0xd1c23c8057049e 0x1840cc80890086 0x66411583bb05ae 0x66202bc06b099a) (w 0x11202bc0570572 0xea4063404582c6 0x15e26a805680c3 0x10d2035c3e10919))))))) (q (q (q (q (q (q (w 0x1ac1f0839f0022 0x2a409e80708023 0x15e02b805c80d7 0x1ce408780b503f1) (w 0x15c2aa836700f6 0x246a02bc1af0456 0x140178d75084a 0x1844093863680e3)) (q (w 0x182c035814480f7 0x14fc069406b902a 0x193a056c4250a0a 0x1872058c6310246) (w 0x49c31740318062 0x105c0d340b58c12 0x1e6c6778626818f 0x34e073800100ae))) (q (q (w 0x232078c6a302fd 0x14a046c6a30002 0x1e040e241078d46 0x354215897d01fa) (w 0x34143ca81d301de 0x3c402b8107050a 0x351c07380d3011a 0x1a8c04a408d81a6)) (q (w 0x1f8402c408d811a 0x136c268808c812b 0x40c686e4811b 0x18ca069c08d0186) (w 0x30c36a86d10a96 0x5a077c0e7011a 0x1d0c0e282910526 0x152c0e981930ce6)))) (q (q (q (w 0x15c0838d1319b2 0x34c07780e709ae 0x23c47889a4802f 0x7b416e8399041e) (w 0x14c2047c4db031e 0x2f402140d3803e 0xe400a89a481df 0x74c01b81490792)) (q (w 0x1aa435386bb0d72 0x5c07380570002 0x269201bc4d7011a 0x544a8809f0336) (w 0x566a383ef01aa 0x540578099020d 0x5c26b8037011e 0x134404680e70002))) (q (q (w 0x8401f863c802b 0x1aa435386bb002f 0x31a010c0570002 0x32942558641003e) (w 0x1ba437786e70dc6 0x23406180010dba 0x5626d8014806f 0xbc01cc26b186d)) (q (w 0x5201fcca5043a 0x26604680c301de 0x135c04c808f006d 0x9ac39a4037811a) (w 0x49c30b8b810806 0x4c1708029007a 0xdc01f82e9001e 0x351c26b8099011e))))) (q (q (q (q (w 0x540468057003a 0x31408d401589a2 0x8a406f83428053 0xde00a803b01aa) (w 0xee3c588fb0211 0x4364852f0389 0x3dc19e403d802a 0x11416e83a4807f)) (q (w 0x5402b81630d5a 0x6144e18c1a808b 0x1b7c361806701b6 0x15c00086a9002a) (w 0x1b4433785f880cf 0x23600a86d90d92 0xcf2047c0b30145 0x354606813b10c6))) (q (q (w 0x1b4404082e7006e 0x404786b70dca 0xde05180c300ae 0x23e196816301b1) (w 0x532015c0570055 0x4f4099809981a2 0x22402e409f981a 0x4cc07f814680bb)) (q (w 0x3d2059c3c112a6 0x2d7c1238243017e 0x2fe00082c50bb2 0xb2063cb0d0ee1) (w 0x2c2c3e280c7017e 0xa2c059800300ea 0x46c04f808905ba 0x58c06a80e912a6)))) (q (q (q (w 0x22d41428d050782 0xac02e86f10f2a 0xae01b80150002 0xf24022808f030d) (w 0x15c00086ad0102 0xb60158037002a 0x59407683350141 0x22416e80cd03da)) (q (w 0x2443d6800a808b 0xa40258051171e 0x2ba005c0750282 0x19c433485db1036) (w 0xdec04c866514ae 0x54606813d050e 0x7c082810c8053 0x54014804501ba))) (q (q (w 0xdc01680890002 0x16ec06e40758056 0x34005408f8002 0x35423d89a68017) (w 0x34da006c3ef02c6 0x33dc2a88719018e 0x2c00680af1a5e 0x37416e82c90006)) (q (w 0x54022808f0002 0xb4044805d0052 0x1c62001c0370056 0x33dc08d8551018e) (w 0x32c05480af1a5e 0x23c001807500c6 0x4014804501ba 0xdc0168089002a)))))) (q (q (q (q (q (w 0x50a001c05d0056 0xc004800f0026 0x84001c01500ba 0x361bd803a8017) (w 0xae2010c08d0da9 0x2a54060863307ca 0x2cec090813300da 0xae001800b009e)) (q (w 0xae46b285650531 0x1e4468d83470b12 0x304010801500a6 0x86040804f0056) (w 0x2c3ca81031ab9 0x22d4001828503a6 0x14c2015c0210002 0x1544372802d90c6))) (q (q (w 0x48469d80af1a6e 0x2c0018001195e 0x65a005c02b0042 0x1b942fd89c30702) (w 0x61400a86e90dbe 0xe040aa40378002 0x5436486d10bf2 0x154404180ae8077)) (q (w 0x1d4a022c0150a96 0x14c41478297015a 0x40c2803b006e 0xac022800b0006) (w 0xdc01680150042 0x8401580450016 0xac022874d0006 0x1134319400b8042)))) (q (q (q (w 0x4c36e87070286 0xc0058009001e 0x214001c0150002 0x22a010c0550017) (w 0xae06d86e309aa 0xb65b488d71529 0x17e201bc4d50005 0xee00a86c9058e)) (q (w 0x8601080370f21 0x193c54a80770c61 0x1a9a02acc5100da 0x15c00086a9002e) (w 0x18e03386e6802f 0x19e00086e309aa 0x1b6203ac0030016 0x343203bc5430906))) (q (q (w 0x13540718cc50366 0x150c17f82db00ee 0x1e41ee4077802a 0x1e669d81b70322) (w 0x135436983330076 0x1b2441280d50d9a 0x1e201dc017002a 0xb3467d407981aa)) (q (w 0x14c4400828f052a 0xec00b80790a0e 0x84005807500ee 0x182203cc0370006) (w 0x17ba041c64d046a 0x20c2988295039e 0x11ca01ec1d3007a 0xcdc5d4824702f6))))) (q (q (q (q (w 0x35742fe80250046 0xf4606811d025e 0x1d6201ec00301aa 0x35542a380691836) (w 0x1e401e80af19c2 0x74c03b803b006e 0xc00a801700ea 0x19da00bc00b0042)) (q (w 0x34ec26a8185029e 0x1aec37480a919fa 0x15c000800b002e 0x5e0108003002a) (w 0xfbc5ba83210869 0xa3c161801e806f 0x400f87ed0002 0x1aa40e985b68077))) (q (q (w 0xdec11c80d508ea 0x38c5ba84350d96 0x2bc1f780570002 0x2c00b80210a9a) (w 0x542a680af006e 0x44a01bc0170042 0x6c40e985710492 0x41898c7501ba)) (q (w 0x5c26a8caf010a 0x37201ec003006e 0x1e1401d87ed0a62 0x135401e83f907fe) (w 0xc0008caf010a 0x1bba01dc037002e 0x1b7c2fd86e71abe 0x6ca01ec0150002)))) (q (q (q (w 0x1aa435785f71852 0x1a600a80570002 0x40c2800d050d 0x21426a8313007a) (w 0xec0018017006e 0x4189803d01a6 0xdc26a8017010a 0x1b8a006c03b0006)) (q (w 0xfea01ec00100c6 0xb0c2368aab194e 0xdfc0c787ed039a 0x3f4188831680c7) (w 0x1a456585c708b6 0x100c01e806301a6 0x341f783f907fe 0xec26a808500d2))) (q (q (w 0x5c0018001006e 0x7ac48d8062801b 0x1e943b084a90822 0x214199888b183a) (w 0x2bc2a684d50eaa 0x32bc69d864f0e76 0x1b5400b80210006 0x1aec00a871d0152)) (q (w 0x3ea00bc057001a 0x4374800309aa 0x5c30580150e3a 0x6aa005c00b001a) (w 0x1c3c26a895309e6 0x1ab40048013001e 0x3600180570016 0x14c41cc82970e21)))))))) (q (q (q (q (q (q (w 0x45405780530a9a 0x21400685570186 0xb8c36e86c70e0e 0x4001800b05ca) (w 0x143ca805c8007 0x1e54027400b8006 0x1e12006c003000a 0x54c25382270b32)) (q (w 0xd420340179226 0x5c25281eb172a 0x12c550891315a6 0x1b454a866700a2) (w 0x24200bcb3b0266 0x7fc08f82410262 0x6a408082890492 0x2543c48589002e))) (q (q (w 0x31440258a9501ee 0x484099806d0cce 0x2cec00280010146 0x3402b8003003a) (w 0x5400580e50016 0x460088070802f 0x4ac03f814b05b1 0x2da454a8065009a)) (q (w 0x15c001801d002a 0x11dc18740218002 0x95c31685ed0c4a 0x8403d8675006b) (w 0x10c008808d0d0a 0x5c0c28003002a 0x46005800d0002 0x2b406482ab06f1)))) (q (q (q (w 0x4d44f089d7026e 0x1c40628a95012e 0x4840068005002a 0x8602b8003003a) (w 0x2d5c391830f0c21 0xde00a808d0cea 0x1340238a910492 0x3145b48a95012e)) (q (w 0xee02b801d0242 0xec01b80350d09 0x5402180110042 0x400b81850006) (w 0x2c072800b001a 0x3144099400b802a 0x1354005400d981a 0x443c880ee8023))) (q (q (w 0x7c08040178006 0xb41cf824901ba 0x21459d800d0002 0x15c001801d0016) (w 0xac36f40218022 0x21400a80010d86 0x6740ad82b28057 0x2d8c55a80ab06ea)) (q (w 0xca441f81331ade 0x244c0f68b95080e 0x19ec28440359676 0x151c670880100de) (w 0x1643c4803500a6 0x1e4400b80210056 0x459d800d0022 0x2c0218005002a))))) (q (q (q (q (w 0x4602b8003003a 0x11cc3f6816f1441 0x5e23884970802 0x3384400819f0eb1) (w 0x5c08b85471aaa 0x64003824709aa 0x9741038161004a 0xb4026807f04ce)) (q (w 0x140628b69152a 0x2140c280150086 0xc02b801d0016 0x14a003c0010022) (w 0x49c31a40178af2 0x135400b85471aaa 0x1c033807100f6 0x540058011010a))) (q (q (w 0x1e0018043000a 0x1ba459d80550bcd 0x4054875f0daa 0x2e02b8003003a) (w 0x19d41bd85050ec1 0x8c122824906ca 0x494026864f0bce 0x6140628b69152a)) (q (w 0x1ac40a860b029e 0x1ba4021821f0016 0x2a400a871d0daa 0x15c001801d0002) (w 0x2a5409186308017 0x179c006806d0c9e 0x1212008c0a91676 0x1ac0a7818509aa)))) (q (q (q (w 0x1ba436a800b0022 0x7400a8001000e 0x5d2003c0570006 0x2da454a8b47009a) (w 0x30c077400b84d6 0x5e00180070023 0x24a00cc0b10dd1 0x15c403e83f9172a)) (q (w 0x2e3c02040218ade 0x840d8818f172a 0x5d403686670096 0x2cec0058caf168e) (w 0x6c42b48c748043 0x27411d81588047 0x13409080fe804b 0x9408d8119023a))) (q (q (w 0x1400b80210046 0x1c6578057003a 0x16c06e40238006 0x7c00884d50042) (w 0x6401180851922 0x459d8caf0016 0xc0038057003a 0x3f412c81748017)) (q (w 0xe745658355141a 0x2f046068039152e 0x20543744011850e 0x7e04480288033) (w 0x436f88d30dc9 0x1941478101002a 0x4fc07e80330222 0x924021800506f2)))))) (q (q (q (q (q (w 0x3034008825f04d2 0xe400c8017003e 0x1c00a800b0002 0x8602b8003003a) (w 0xf403d88f30169 0xdec00282dd01da 0x5c00f8185050e 0x7400380390032)) (q (w 0x400580570006 0x9600080308047 0x47427a867500f5 0x6141bc80d106ba) (w 0x5c011801f0042 0xe40128001000a 0x4412f82690492 0x7400380150016))) (q (q (w 0x1a1a00fc0570006 0x4dc09f801b11e6 0x1094479807a8037 0x1f9408e4021940a) (w 0x2d4010801b01a2 0x1354042818500ce 0x97c05c801f002e 0x2f041d5801104d2)) (q (w 0x54606828706f6 0x940008019000a 0x15c00e80070072 0x187a008c0030016) (w 0xe4008802f014a 0x7400080070016 0x29c003c0570006 0x1c3c00180430a8e)))) (q (q (q (w 0x240b4400b800e 0x1c0a008c013001e 0xe6426a871112f6 0x1bec0088085017a) (w 0x30c37982e305ca 0x1b1c38380150016 0xe00380030086 0x133c00140078136)) (q (w 0x38c06787668017 0x3436c873f0ca6 0x8f459d854305b6 0x15c001839b0872) (w 0x35416d400d81d6 0x194c14a805300e6 0x1b6437680a3013e 0x3841dd8001004e))) (q (q (w 0xbb426a8cc48023 0x1c8430785810366 0x4401386d90dda 0xeec00680150002) (w 0xeec0028048801b 0x4605b800d801a 0x5e00681670005 0x1e8200cc0810019)) (q (w 0x1b4443180f3007e 0x152c06a81390dca 0x54000801905ce 0x3400380170186) (w 0x140bc40118022 0x2c00680c30022 0x14c34d8002800b 0x2c0ae87948017))))) (q (q (q (w 0x133c0028003002a 0x35c1b1400b8006 0x5426a80610d82 0xc00586a7000a) (w 0xdaa006c0570d66 0x1c03488bf0822 0x3e400686b90666 0x1abc0b3863d0d66)) (q (w 0xc00a80570d4e 0x8041bf40078016 0x2ec0c785d916f2 0x13341e580150002) (w 0x1c001800b000a 0x1602280528003 0x3600580c30da2 0x1cdc3a5888b0c95))) (q (q (w 0x21c00680050e32 0x1c26680150186 0xc00581670002 0x17a000c003099e) (w 0x3c00980090286 0xc2678001002a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h112 h114 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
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
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2400950 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R u112 Z2267 112),Z3906⟩,⟨Z353,Z1445,Z2664,Z4013⟩,⟨Z671,Z1777,Z2912,Z4093⟩,⟨(R u82 Z1010 82),Z2021,(R u63 Z3136 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1325 82),(R u112 Z2369 112),Z3926⟩,⟨(R u65 Z441 65),Z1538,(R (R Z2724 u55 55) u181 181),Z4031⟩,⟨Z788,(R u98 Z1836 98),Z2968,Z4112⟩,⟨(R u82 Z1103 82),Z2076,(R (R Z3224 u125 125) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1389 u95 95) u123 123),Z2512,Z3946⟩,⟨(R u79 Z539 79),(R Z1627 u160 160),Z2794,Z4049⟩,⟨(R u82 Z903 82),(R Z1903 u109 109),(R Z3017 u114 114),(R Z4132 u109 109)⟩,⟨Z1161,Z2170,(R u63 Z3266 63),Z1161⟩⟩,⟨⟨(R Z296 u66 66),Z1425,(R u119 Z2621 119),(R Z3986 u93 93)⟩,⟨Z594,(R u98 (R u65 Z1692 65) 98),(R u119 Z2855 119),Z4068⟩,⟨Z963,(R (R Z1979 u55 55) u167 167),(R Z3094 u188 188),Z4164⟩,⟨Z1211,Z2231,Z3641,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1251,(R Z2297 u173 173),Z3913⟩,⟨Z386,(R Z1470 u157 157),Z2682,Z4017⟩,⟨Z716,Z1789,(R Z2935 u185 185),Z4097⟩,⟨Z1023,(R u112 Z2042 112),(R u63 Z3140 63),Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R Z2380 u109 109),(R Z3930 u109 109)⟩,⟨(R u65 Z449 65),Z1542,Z2753,Z4035⟩,⟨(R (R Z802 u15 15) u48 48),(R u98 Z1840 98),Z2978,Z4118⟩,⟨(R u82 Z1113 82),Z2106,(R Z3229 u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1394,(R Z2539 u114 114),(R Z3951 u109 109)⟩,⟨Z546,(R Z1631 u160 160),(R Z2804 u114 114),(R Z4053 u93 93)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1922 34),(R u63 Z3025 63),Z4151⟩,⟨(R Z1176 u95 95),(R Z2196 u171 171),(R u63 Z3273 63),(R Z1176 u95 95)⟩⟩,⟨⟨Z310,Z1429,Z2630,Z3994⟩,⟨Z607,(R u98 Z1730 98),(R (R Z2881 u55 55) u184 184),Z4075⟩,⟨Z969,Z1985,Z3113,Z969⟩,⟨Z1217,Z2252,Z3774,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1282 u93 93),Z2329,Z3917⟩,⟨(R Z400 u80 80),Z1501,Z2693,Z4021⟩,⟨(R Z721 u80 80),Z1796,Z2958,Z4102⟩,⟨Z1037,(R u112 Z2052 112),(R Z3199 u190 190),Z1037⟩⟩,⟨⟨Z158,(R Z1363 u155 155),(R u112 Z2472 112),Z3936⟩,⟨Z471,(R Z1551 u93 93),Z2767,Z4039⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2997,Z4122⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),(R u63 Z3236 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1402,(R u34 (R u18 Z2561 18) 34),Z3958⟩,⟨(R u79 Z555 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 (R u119 Z2840 119) 127),(R Z4059 u93 93)⟩,⟨Z935,(R u98 Z1942 98),(R u63 Z3035 63),Z4156⟩,⟨Z1190,Z2211,Z3475,Z1190⟩⟩,⟨⟨(R u79 Z334 79),Z1437,(R u119 Z2639 119),(R Z3998 u109 109)⟩,⟨(R Z614 u80 80),(R u98 Z1736 98),(R u119 Z2889 119),Z4079⟩,⟨(R u18 Z985 18),(R u119 Z1994 119),(R (R Z3120 u123 123) u128 128),(R u18 Z985 18)⟩,⟨Z1225,(R u112 Z2256 112),Z3898,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1306 18),Z2348,Z3922⟩,⟨(R Z405 u80 80),Z1507,Z2700,Z4026⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1826 98),(R Z2962 u123 123),Z4108⟩,⟨(R Z1070 u93 93),Z2056,Z3220,(R Z1070 u93 93)⟩⟩,⟨⟨Z186,Z1369,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3942⟩,⟨(R Z509 u66 66),(R u63 Z1566 63),Z2782,Z4045⟩,⟨(R u82 (R u65 Z866 65) 82),Z1881,Z3007,(R Z4128 u109 109)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u98 Z2157 98),(R u63 Z3243 63),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z281,Z1414,(R (R Z2615 u55 55) u179 179),Z3982⟩,⟨Z562,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2847 119) 127),(R Z4063 u93 93)⟩,⟨Z951,(R u98 Z1949 98),Z3073,Z4160⟩,⟨Z1198,(R Z2220 u123 123),Z3498,Z1198⟩⟩,⟨⟨(R u79 Z343 79),Z1441,Z2653,Z4008⟩,⟨Z628,Z1752,Z2897,(R Z4083 u109 109)⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R u63 Z3126 63),(R u82 Z1000 82)⟩,⟨Z1229,(R u112 Z2261 112),(R Z3902 u93 93),Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1241,(R u112 Z2268 112),Z3907⟩,⟨Z362,Z1446,Z2665,Z4014⟩,⟨Z703,Z1779,Z2916,Z4094⟩,⟨(R u82 Z1011 82),Z2027,(R u63 Z3137 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1328 82),(R u112 Z2370 112),Z3927⟩,⟨(R u65 Z443 65),Z1539,(R (R Z2726 u55 55) u181 181),Z4032⟩,⟨Z789,(R u98 Z1837 98),Z2971,Z4113⟩,⟨(R u82 Z1107 82),Z2080,(R (R Z3225 u125 125) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨Z194,(R (R Z1390 u95 95) u123 123),Z2525,Z3948⟩,⟨(R u79 Z543 79),(R Z1628 u160 160),Z2795,(R Z4050 u93 93)⟩,⟨(R u82 Z906 82),(R Z1904 u109 109),(R u63 Z3019 63),Z4141⟩,⟨(R u119 Z1162 119),(R Z2191 u171 171),(R u63 Z3268 63),(R u119 Z1162 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1426,Z2623,Z3988⟩,⟨Z595,(R u98 (R u65 Z1694 65) 98),Z2859,(R Z4069 u109 109)⟩,⟨Z964,(R (R Z1982 u55 55) u167 167),(R Z3096 u188 188),Z4165⟩,⟨Z1213,Z2233,Z3661,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1264,(R Z2299 u173 173),Z3914⟩,⟨Z389,(R Z1471 u157 157),Z2690,(R Z4018 u93 93)⟩,⟨(R Z718 u80 80),Z1792,Z2946,Z4098⟩,⟨Z1025,(R u112 Z2045 112),Z3177,Z1025⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u63 Z2394 63),Z3932⟩,⟨(R u65 Z450 65),Z1546,Z2755,Z4036⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2992,Z4119⟩,⟨(R u82 Z1114 82),(R Z2112 u109 109),(R u63 Z3232 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1397,(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨(R u79 Z550 79),Z1643,(R Z2805 u114 114),(R Z4054 u93 93)⟩,⟨Z917,(R u98 Z1932 98),(R u63 Z3029 63),Z4153⟩,⟨Z1182,Z2198,Z3317,Z1182⟩⟩,⟨⟨Z319,Z1430,(R u119 Z2632 119),Z3995⟩,⟨Z611,(R u98 Z1731 98),(R (R Z2883 u55 55) u184 184),Z4076⟩,⟨Z970,(R u119 Z1987 119),Z3117,Z970⟩,⟨Z1222,Z2253,Z3866,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1286 u93 93),Z2335,Z3918⟩,⟨(R Z401 u80 80),Z1502,(R Z2696 u114 114),Z4022⟩,⟨(R Z723 u80 80),Z1798,(R (R Z2959 u123 123) u125 125),Z4103⟩,⟨Z1038,Z2053,(R Z3200 u190 190),Z1038⟩⟩,⟨⟨Z159,(R Z1364 u155 155),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3937⟩,⟨Z472,(R u63 Z1557 63),Z2768,(R Z4040 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,Z2998,Z4123⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),(R u63 Z3239 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2594,Z3959⟩,⟨(R u79 Z556 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u119 Z2841 119) 127),(R Z4060 u93 93)⟩,⟨Z937,(R u98 Z1943 98),(R u63 Z3036 63),Z4157⟩,⟨Z1191,(R (R Z2217 u111 111) u123 123),Z3488,Z1191⟩⟩,⟨⟨(R u79 Z335 79),Z1438,(R Z2644 u123 123),Z4005⟩,⟨(R Z616 u80 80),(R u98 Z1739 98),(R u119 Z2891 119),Z4080⟩,⟨(R u82 Z997 82),(R u119 Z1996 119),(R (R Z3122 u123 123) u128 128),(R u82 Z997 82)⟩,⟨Z1226,Z2257,Z3899,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1316 82),Z2349,Z3923⟩,⟨Z406,Z1509,Z2710,Z4028⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4109⟩,⟨(R Z1074 u93 93),(R u112 Z2057 112),Z3221,(R Z1074 u93 93)⟩⟩,⟨⟨Z187,Z1370,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3943⟩,⟨(R Z510 u66 66),(R u63 Z1568 63),Z2787,Z4046⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R Z3013 u114 114),(R Z4129 u109 109)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u98 Z2158 98),(R u63 Z3246 63),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z282,Z1421,(R (R Z2616 u55 55) u179 179),Z3983⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2849 119) 127),(R Z4064 u93 93)⟩,⟨Z952,Z1958,Z3086,Z4161⟩,⟨Z1200,(R (R Z2221 u111 111) u123 123),Z3613,Z1200⟩⟩,⟨⟨(R u79 Z344 79),Z1442,Z2654,Z4010⟩,⟨(R u79 Z645 79),Z1763,Z2901,(R Z4084 u109 109)⟩,⟨(R u82 Z1007 82),Z2011,(R u63 Z3127 63),(R u82 Z1007 82)⟩,⟨Z1230,(R u112 Z2262 112),Z3903,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,Z2269,(R Z3908 u109 109)⟩,⟨Z383,Z1452,Z2678,Z4015⟩,⟨Z704,Z1780,(R Z2933 u185 185),Z4095⟩,⟨(R u82 Z1012 82),Z2030,(R u63 Z3138 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),(R u112 Z2371 112),Z3928⟩,⟨(R u65 Z446 65),Z1540,(R u119 Z2727 119),Z4033⟩,⟨Z791,(R u98 Z1838 98),Z2972,(R Z4114 u109 109)⟩,⟨(R u82 Z1108 82),Z2093,(R (R Z3226 u125 125) u128 128),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1392 u95 95) u123 123),(R Z2537 u114 114),Z3949⟩,⟨(R u79 Z544 79),(R Z1629 u160 160),Z2799,(R Z4051 u93 93)⟩,⟨(R u82 Z907 82),Z1905,(R u63 Z3023 63),Z4145⟩,⟨(R u119 Z1165 119),(R Z2193 u171 171),(R u63 Z3269 63),(R u119 Z1165 119)⟩⟩,⟨⟨Z300,Z1427,Z2624,Z3992⟩,⟨Z599,(R u98 (R u65 Z1695 65) 98),Z2872,Z4073⟩,⟨Z966,(R (R Z1983 u55 55) u167 167),Z3111,Z4166⟩,⟨Z1214,Z2243,Z3756,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1265,(R Z2300 u173 173),Z3915⟩,⟨Z395,(R Z1473 u157 157),Z2691,Z4019⟩,⟨(R Z719 u80 80),Z1794,Z2947,Z4099⟩,⟨Z1027,(R u112 Z2046 112),Z3195,Z1027⟩⟩,⟨⟨Z139,Z1350,(R u63 Z2396 63),Z3934⟩,⟨(R u65 Z452 65),(R Z1547 u93 93),Z2757,Z4037⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2994,Z4120⟩,⟨(R u82 Z1115 82),(R Z2115 u109 109),(R u63 Z3233 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1400,(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨(R u79 Z551 79),(R (R Z1653 u80 80) u95 95),(R u127 (R u119 Z2834 119) 127),(R (R Z4055 u93 93) u109 109)⟩,⟨Z922,(R u98 Z1936 98),(R u63 Z3030 63),Z4154⟩,⟨Z1186,Z2200,Z3318,Z1186⟩⟩,⟨⟨(R u79 Z328 79),Z1432,(R u119 Z2633 119),Z3996⟩,⟨(R Z612 u80 80),(R u98 Z1732 98),(R (R Z2884 u55 55) u184 184),Z4077⟩,⟨(R u18 Z972 18),(R u119 Z1990 119),(R (R Z3118 u123 123) u128 128),(R u18 Z972 18)⟩,⟨Z1223,(R u112 Z2254 112),Z3895,Z1223⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1288,Z2337,Z3920⟩,⟨(R Z403 u80 80),Z1503,(R Z2697 u114 114),Z4023⟩,⟨(R u79 Z761 79),Z1799,(R (R Z2960 u123 123) u125 125),(R Z4104 u109 109)⟩,⟨Z1039,(R u112 Z2054 112),(R Z3201 u190 190),Z1039⟩⟩,⟨⟨Z172,(R Z1366 u155 155),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3938⟩,⟨Z486,(R u63 Z1560 63),Z2769,Z4042⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,Z3003,(R Z4125 u109 109)⟩,⟨Z1129,(R u98 Z2151 98),(R u63 Z3240 63),Z1129⟩⟩,⟨⟨Z276,Z1412,Z2596,Z3960⟩,⟨(R u79 Z557 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 (R u119 Z2843 119) 127),(R Z4061 u93 93)⟩,⟨Z941,(R u98 Z1944 98),(R u63 Z3037 63),Z4158⟩,⟨Z1192,(R Z2218 u111 111),Z3495,Z1192⟩⟩,⟨⟨(R u79 Z340 79),Z1439,Z2647,Z4006⟩,⟨(R Z617 u80 80),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u119 Z2892 119),Z4081⟩,⟨(R u82 Z998 82),(R u119 Z2000 119),(R Z3123 u128 128),(R u82 Z998 82)⟩,⟨Z1227,Z2258,Z3900,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1319 82),(R u112 Z2367 112),(R Z3924 u93 93)⟩,⟨(R u65 Z434 65),Z1510,(R (R Z2721 u55 55) u181 181),Z4029⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1828 98),Z2965,Z4110⟩,⟨(R Z1075 u93 93),Z2060,Z3222,(R Z1075 u93 93)⟩⟩,⟨⟨(R Z188 u66 66),Z1375,Z2488,Z3944⟩,⟨Z512,(R u63 Z1571 63),Z2788,Z4047⟩,⟨(R u82 Z901 82),(R Z1899 u109 109),(R Z3015 u114 114),(R Z4130 u109 109)⟩,⟨(R (R Z1155 u55 55) u151 151),(R u98 Z2160 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z287,Z1423,(R (R Z2619 u55 55) u179 179),Z3984⟩,⟨(R Z588 u140 140),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2850 119) 127),Z4066⟩,⟨Z960,Z1959,(R Z3092 u188 188),Z4162⟩,⟨Z1202,(R (R Z2222 u111 111) u123 123),Z3632,Z1202⟩⟩,⟨⟨(R u79 Z346 79),Z1443,Z2655,Z4011⟩,⟨(R u79 Z646 79),Z1764,Z2904,Z4091⟩,⟨(R u82 Z1008 82),Z2014,(R u63 Z3128 63),(R u82 Z1008 82)⟩,⟨Z1231,Z2265,Z3904,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1248,Z2273,Z3912⟩,⟨Z385,(R Z1469 u157 157),Z2681,Z4016⟩,⟨Z707,Z1781,(R Z2934 u185 185),Z4096⟩,⟨Z1021,(R u112 Z2039 112),(R u63 Z3139 63),Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),Z2374,Z3929⟩,⟨(R u65 Z447 65),Z1541,(R Z2751 u125 125),(R Z4034 u93 93)⟩,⟨Z794,(R u98 Z1839 98),Z2977,Z4116⟩,⟨(R u82 Z1109 82),Z2094,(R (R Z3227 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),(R Z2538 u114 114),Z3950⟩,⟨(R u79 Z545 79),(R Z1630 u160 160),(R Z2802 u114 114),(R Z4052 u93 93)⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u63 Z3024 63),Z4149⟩,⟨(R u119 Z1174 119),(R Z2195 u171 171),(R u63 Z3271 63),(R u119 Z1174 119)⟩⟩,⟨⟨Z306,Z1428,(R u119 Z2626 119),Z3993⟩,⟨Z601,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u184 184),Z4074⟩,⟨Z967,(R (R Z1984 u55 55) u167 167),Z3112,Z4167⟩,⟨Z1216,(R u112 Z2250 112),Z3765,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1277,(R Z2302 u173 173),Z3916⟩,⟨Z398,Z1500,Z2692,Z4020⟩,⟨(R Z720 u80 80),Z1795,Z2948,Z4100⟩,⟨Z1032,(R u112 Z2051 112),(R Z3198 u190 190),Z1032⟩⟩,⟨⟨Z146,Z1356,(R u63 Z2399 63),Z3935⟩,⟨Z460,(R Z1548 u93 93),Z2762,Z4038⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2995,Z4121⟩,⟨(R u82 Z1119 82),Z2117,(R u63 Z3235 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1401,(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨Z554,(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2837 119) 127),(R Z4057 u93 93)⟩,⟨Z934,(R u98 Z1938 98),(R u63 Z3031 63),Z4155⟩,⟨Z1189,Z2205,Z3328,Z1189⟩⟩,⟨⟨(R u79 Z331 79),Z1433,Z2636,(R Z3997 u109 109)⟩,⟨(R Z613 u80 80),(R u98 Z1735 98),(R u119 Z2888 119),Z4078⟩,⟨(R u18 Z983 18),Z1991,(R (R Z3119 u123 123) u128 128),(R u18 Z983 18)⟩,⟨Z1224,(R u112 Z2255 112),Z3896,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),Z2339,Z3921⟩,⟨(R Z404 u80 80),Z1504,(R Z2699 u114 114),(R Z4024 u109 109)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z4106⟩,⟨Z1052,(R u112 Z2055 112),(R Z3202 u190 190),Z1052⟩⟩,⟨⟨Z184,(R Z1367 u155 155),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3939⟩,⟨Z498,(R u63 Z1562 63),Z2781,Z4044⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z3004,(R Z4127 u109 109)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u98 Z2154 98),(R u63 Z3242 63),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z277,Z1413,Z2603,Z3981⟩,⟨Z558,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2846 119) 127),(R Z4062 u93 93)⟩,⟨Z948,(R u98 Z1948 98),Z3071,Z4159⟩,⟨Z1197,(R (R Z2219 u111 111) u123 123),Z3496,Z1197⟩⟩,⟨⟨(R u79 Z341 79),Z1440,Z2652,Z4007⟩,⟨Z618,Z1746,(R u119 Z2895 119),Z4082⟩,⟨(R u82 Z999 82),(R u119 Z2003 119),(R u63 Z3125 63),(R u82 Z999 82)⟩,⟨Z1228,Z2259,Z3901,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R u112 Z2368 112),Z3925⟩,⟨(R u65 Z437 65),Z1516,(R (R Z2722 u55 55) u181 181),Z4030⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1829 98),Z2966,Z4111⟩,⟨(R u18 Z1087 18),Z2064,Z3223,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1381,Z2499,(R Z3945 u93 93)⟩,⟨Z522,Z1606,Z2793,Z4048⟩,⟨(R u82 Z902 82),(R Z1900 u109 109),(R Z3016 u114 114),(R Z4131 u109 109)⟩,⟨(R u119 Z1159 119),(R u98 Z2161 98),(R u63 Z3265 63),(R u119 Z1159 119)⟩⟩,⟨⟨Z288,Z1424,(R (R Z2620 u55 55) u179 179),(R Z3985 u93 93)⟩,⟨(R Z590 u140 140),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2852 119) 127),Z4067⟩,⟨Z961,Z1962,(R Z3093 u188 188),Z4163⟩,⟨Z1210,Z2223,Z3639,Z1210⟩⟩,⟨⟨Z349,Z1444,Z2656,Z4012⟩,⟨(R (R Z669 u93 93) u109 109),Z1766,(R Z2911 u128 128),Z4092⟩,⟨(R u82 Z1009 82),Z2017,(R u63 Z3135 63),(R u82 Z1009 82)⟩,⟨Z1235,(R u112 Z2266 112),Z3905,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
