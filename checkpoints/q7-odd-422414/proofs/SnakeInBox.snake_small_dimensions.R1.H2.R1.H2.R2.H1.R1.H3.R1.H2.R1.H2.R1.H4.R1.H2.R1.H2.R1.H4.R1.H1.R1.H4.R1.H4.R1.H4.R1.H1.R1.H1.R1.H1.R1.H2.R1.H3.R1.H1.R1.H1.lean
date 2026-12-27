import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1597546) (lf 286739) (lf 286739)) (lf 100617059360903) (lf 183623811153934) (lf 3260681)) (node (lf 25840603750411) (lf 35737416622097) (lf 66526963769429) (lf 3162451)) (node (lf 100615985488019) (lf 101167352135846) (lf 1859683) (lf 133050571571216)) (node (lf 157232243359766) (lf 1597507) (lf 132506789224625) (lf 1335397))) (node (node (node (lf 1543626759) (lf 14362312790) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 123709085524113) (lf 3522847)) (node (lf 1187857) (lf 106114751783057) (lf 136904298930377) (lf 3514795)) (node (lf 119307817394327) (lf 106115288719541) (lf 1612345298024710182) (lf 136349643374616)) (node (lf 123705863954585) (lf 1876173) (lf 68727597867123) (lf 11677810734))) (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 783720904639398026) (lf 6241853525) (lf 3227955)) (node (lf 5570453523) (lf 102816619602099) (lf 120960373571738) (lf 3277173)) (node (lf 102815008792731) (lf 7084382990303170461848) (lf 66528037642313) (lf 131951865233436)) (node (lf 8265006124671624773776) (lf 7047094345) (lf 136905574121688) (lf 136351656640566))) (node (node (node (lf 11476885643) (lf 16241361010) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 1540279456911474758) (lf 3473729)) (node (lf 30238650343447) (lf 7852236853) (lf 1008927826794610844) (lf 86871082516496)) (node (lf 51129237069845) (lf 35738222026781) (lf 1941613) (lf 133051511095326)) (node (lf 1876137) (lf 1679437) (lf 68727329235005) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 6510223437) (lf 3424537)) (node (lf 3154370575) (lf 62126769446957) (lf 123709622509781) (lf 3424599)) (node (lf 118209782210711) (lf 1515577) (lf 827491) (lf 86871619387416)) (node (lf 122606352326811) (lf 1630403) (lf 1085498367650955440) (lf 1335402))) (node (node (node (lf 10134560903) (lf 15033253984) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 1008921229187940496) (lf 3309861)) (node (lf 6493974569610265067656) (lf 132504104607917) (lf 8265118743802991411352) (lf 3457383)) (node (lf 119307280490633) (lf 106115288719513) (lf 131407277777095) (lf 10940022812)) (node (lf 88521223381137) (lf 6912925767) (lf 136905641320661) (lf 102266795671606))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 6241820693) (lf 3424567)) (node (lf 14161207443) (lf 102816619585683) (lf 53332555767837) (lf 3375481)) (node (lf 10537361547) (lf 1531963) (lf 136905372803303) (lf 10940039198)) (node (lf 417827) (lf 7047028745) (lf 136904768684216) (lf 13087752250))) (node (node (lf 86321394720907) (lf 97318524510351) (lf 119311441649815) (lf 3178821)) (node (lf 47830836371475) (lf 16443154611) (lf 1827031) (lf 100065222246416)) (node (lf 10478164998020038606860) (lf 35738221912093) (lf 130307430383788) (lf 12214255651)) (node (lf 1026919682631073954) (lf 5436448781) (lf 3162371) (lf 12885770304)))) (node (node (node (node (lf 1597579) (lf 123159664394326) (lf 1597579) (lf 1597579)) (lf 3288670247) (lf 7583965201) (lf 3244315)) (node (lf 96216999387271) (lf 62126769446929) (lf 136904298930391) (lf 3211609)) (node (lf 7896026205551489900690) (lf 35737953558553) (lf 1876195) (lf 105563317338136)) (node (lf 999887088878043278) (lf 696393) (lf 7852679219) (lf 16643981347))) (node (node (node (lf 13355835527) (lf 15033401440) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 16309199059) (lf 3326247)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 14967087315) (lf 3342697)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 131407143297191) (lf 105563585773596)) (node (lf 123708011454621) (lf 127008023044231) (lf 1117027413064843444) (lf 117659958689846))) (node (node (node (lf 2885902347) (lf 16107044970) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 16443416787) (lf 3178809)) (node (lf 29139004497941) (lf 6863008549520194945170) (lf 12839492372788570325020) (lf 3187075)) (node (lf 102815008776331) (lf 3959840795) (lf 136904835915945) (lf 105563719991326)) (node (lf 1466531) (lf 14564335817) (lf 942187) (lf 15369453626))) (node (node (lf 112710479126669) (lf 792729753094504590) (lf 999917328870719638) (lf 3293509)) (node (lf 87421443301523) (lf 1396146674501828646) (lf 53332555800657) (lf 13087408144)) (node (lf 720662262378037388) (lf 35738222010417) (lf 131957436235950) (lf 12886237248)) (node (lf 56628540203047) (lf 14832738507) (lf 3293443) (lf 12885917760)))) (node (node (node (node (lf 1105927) (lf 14362165334) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 132506252353741) (lf 3408159)) (node (lf 783705509597364358) (lf 132503030849709) (lf 136903762043033) (lf 3375457)) (node (lf 1253401) (lf 66524816023593) (lf 1892455) (lf 15369175064)) (node (lf 106113677910173) (lf 1679561) (lf 134156727894194) (lf 105564793733166))) (node (node (node (lf 7305658333200028598407) (lf 16108003440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884532266470469812234) (lf 16309182611) (lf 3457327)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 14966939803) (lf 3457393)) (node (lf 17044376608779) (lf 106115288604825) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 123708011454609) (lf 5436416071) (lf 1693419988130136120) (lf 126456051843126))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 16443482325) (lf 3350935)) (node (lf 117108525703317) (lf 3825639475) (lf 14832803997) (lf 3416479)) (node (lf 12550627467) (lf 12550815898) (lf 8855486620552901755048) (lf 15369224222)) (node (lf 1417379) (lf 1663051) (lf 8389566525) (lf 133053390143546))) (node (node (lf 1171471) (lf 1071952929991475342) (lf 66526963769431) (lf 3440975)) (node (lf 118208171548823) (lf 101717107957927) (lf 1013431976714764496) (lf 15369109520)) (node (lf 990878240020267148) (lf 12953518256) (lf 1657386792527921200) (lf 14362001443)) (node (lf 96218610196615) (lf 14832738445) (lf 3482023) (lf 1597541))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107724912) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 183623811121166) (lf 3326217)) (node (lf 2080497675) (lf 62126769446959) (lf 66526963769417) (lf 3277139)) (node (lf 118209782145171) (lf 101167352135830) (lf 106994141370980030466244642) (lf 136349106503696)) (node (lf 157232243359758) (lf 581699) (lf 1085498367919587536) (lf 1876131))) (node (node (node (lf 2617368583) (lf 15033213024) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 132505178546321) (lf 3178789)) (node (lf 44533509398543) (lf 132504104607919) (lf 123709622395033) (lf 3539297)) (node (lf 101715631349909) (lf 101717107974297) (lf 131407277777123) (lf 10201563160)) (node (lf 106113677910161) (lf 1026937276964864194) (lf 68727597867061) (lf 131953073193006))) (node (node (node (lf 110511187435657) (lf 1015909) (lf 110511187435657) (lf 110511187435657)) (lf 837764100167843978) (lf 7852466261) (lf 3277107)) (node (lf 12013707411) (lf 133602945179827) (lf 122059885199514) (lf 3309941)) (node (lf 10671595675) (lf 9150449853405433594024) (lf 108807456308923179341512744) (lf 133051376877596)) (node (lf 1335331) (lf 5436416009) (lf 136905574121656) (lf 12214829110))) (node (node (node (lf 13624369291) (lf 16644014200) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 1540279456911474710) (lf 3506497)) (node (lf 47830836387863) (lf 7852171285) (lf 1843423) (lf 9663963152)) (node (lf 51131384569883) (lf 68723839311931) (lf 68727060930667) (lf 136350046027806)) (node (lf 1482925) (lf 6241755211) (lf 14020088509751603462204) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 6510223433) (lf 3490073)) (node (lf 87420906365067) (lf 35737416572945) (lf 136903762043093) (lf 3473751)) (node (lf 118209782145159) (lf 35737953558581) (lf 860261) (lf 10939990040)) (node (lf 122606352326807) (lf 1663171) (lf 1085497268139327664) (lf 16107462768))) (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 1080978823225868432) (lf 3326245)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 9150593986187843240088) (lf 3539303)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 131407277777063) (lf 95667980976156)) (node (lf 106113677893785) (lf 5839052807) (lf 136905641320629) (lf 105565330604086))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 7852433429) (lf 3473719)) (node (lf 12013756563) (lf 133603213631667) (lf 68725987057741) (lf 3424633)) (node (lf 12550643867) (lf 4094124083) (lf 132506789404873) (lf 95668115193886)) (node (lf 811043) (lf 14027399367) (lf 1024115) (lf 117660227125306))) (node (node (lf 95118293049483) (lf 131403519221931) (lf 999917878962176198) (lf 3195205)) (node (lf 30238650327047) (lf 16443187381) (lf 1826975) (lf 102264245534736)) (node (lf 121506840682651) (lf 68723839311917) (lf 16175194343) (lf 12215148598)) (node (lf 1368103) (lf 7315628109) (lf 3187075) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 62128917192781) (lf 3326235)) (node (lf 96217938911371) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3244381)) (node (lf 7896026202252887867526) (lf 66524816023607) (lf 1908965) (lf 13087473688)) (node (lf 999887088878010510) (lf 11953940565911115726914) (lf 134706483716275) (lf 16644333688))) (node (node (node (lf 11208417415) (lf 868453) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 16309215443) (lf 3162411)) (node (lf 7674638256168252833928) (lf 132504104607889) (lf 14967087259) (lf 3309933)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 1071984270166999238) (lf 10469531676)) (node (lf 106113677861009) (lf 1035945575462789314) (lf 2039929) (lf 123157516910646))) (node (node (node (lf 5033385995) (lf 16241279082) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 14832836821) (lf 3211577)) (node (lf 46731190542357) (lf 8929043885775664726162) (lf 15101305045) (lf 3219847)) (node (lf 10671579275) (lf 3959775259) (lf 136905372803273) (lf 13087522846)) (node (lf 1859747) (lf 15638077641) (lf 942139) (lf 126456320278586))) (node (node (lf 112711552966797) (lf 1071953480082866342) (lf 1777753) (lf 3342661)) (node (lf 100615582834835) (lf 1396146674501828630) (lf 193520556802136) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 175926223011896) (lf 62129722499121) (lf 1597475)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 3326211) (lf 14362001475)))) (node (node (node (node (lf 1006706695) (lf 131955757547606) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 123709085556881) (lf 3440927)) (node (lf 783713206245908618) (lf 106114751783081) (lf 136904298930389) (lf 3440993)) (node (lf 10330573028832560988180) (lf 66524816023577) (lf 57731273252903) (lf 10201415704)) (node (lf 123705863954589) (lf 1745097) (lf 134156727763122) (lf 13087653934))) (node (node (node (lf 9740205152083657170950) (lf 16241279077) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082665643) (lf 8929188018558074372242) (lf 3506479)) (node (lf 5570224147) (lf 8855301943827363070096) (lf 122060556353738) (lf 3482023)) (node (lf 32437673631771) (lf 136902151184553) (lf 1071983720075411622) (lf 10469810204)) (node (lf 7084274890716363292816) (lf 5973286983) (lf 1693419987324829752) (lf 12214681654))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 16443416725) (lf 3375425)) (node (lf 954862087519248530) (lf 7852171315) (lf 14832738461) (lf 3383707)) (node (lf 6862900449933387776138) (lf 12550750362) (lf 9150634525732254580904) (lf 126454441230366)) (node (lf 1482915) (lf 7181262859) (lf 8389501021) (lf 136351925076026))) (node (node (lf 25840603766799) (lf 1450033) (lf 53332287348761) (lf 3457359)) (node (lf 100615582834823) (lf 101717107957911) (lf 1013431976714764448) (lf 126453501706256)) (node (lf 990879889489035404) (lf 12953518240) (lf 1657386792527724592) (lf 14362632278)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 3514795) (lf 1876163))))) (node (node (node (node (node (lf 1138823) (lf 16241279043) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 183623408467982) (lf 3457297)) (node (lf 25840603750407) (lf 62125695688721) (lf 66526963769369) (lf 3342675)) (node (lf 100615985488007) (lf 101167352037526) (lf 1035953273856082082) (lf 9664692240)) (node (lf 157232243326990) (lf 680003) (lf 1085498367919587504) (lf 15436374118))) (node (node (node (lf 4764852231) (lf 15369764960) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 132506252353681) (lf 3195173)) (node (lf 10035389090457605750796) (lf 132503030849681) (lf 136904298930329) (lf 3162467)) (node (lf 119307817394325) (lf 136901614297269) (lf 128108608643271) (lf 86871887822876)) (node (lf 123705863954577) (lf 1630279) (lf 112434528969722038816768052) (lf 136351119769646))) (node (node (node (lf 900812294115631238) (lf 1876092) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 5973385237) (lf 3309875)) (node (lf 10403111059) (lf 102816485367955) (lf 1810525) (lf 3342709)) (node (lf 10537361555) (lf 9150418326558640242840) (lf 108807751456828358694338600) (lf 136349911810076)) (node (lf 319523) (lf 7047159881) (lf 136905573990584) (lf 105565599039546))) (node (node (lf 13624500363) (lf 1360112928808026126) (lf 1540279456911376406) (lf 3522881)) (node (lf 47832447000599) (lf 12416622771) (lf 15101321431) (lf 10939924496)) (node (lf 51131384569869) (lf 35738221977629) (lf 110016382146554406048989228) (lf 10604216350)) (node (lf 1876141) (lf 6241787981) (lf 1958111) (lf 15369502784)))) (node (node (node (node (lf 1204363) (lf 1015875) (lf 1204363) (lf 1204363)) (lf 8486322021408760414342) (lf 7584096337) (lf 3522841)) (node (lf 96216999387275) (lf 62126769446953) (lf 119311441764505) (lf 3490135)) (node (lf 6715326495144419672198) (lf 66524279136309) (lf 893029) (lf 100065759117336)) (node (lf 720663361889681550) (lf 1728707) (lf 1990771) (lf 16241279011))) (node (node (node (lf 10134610055) (lf 133055940280416) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 1728595) (lf 3162407)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 9150593986187843141784) (lf 3211625)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 131407143526599) (lf 100066027552796)) (node (lf 123705863938201) (lf 98531217821732469624815622) (lf 136905641074869) (lf 12214362166))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 14564368595) (lf 3506487)) (node (lf 14161240211) (lf 133602945163411) (lf 53332555702301) (lf 3449251)) (node (lf 102815008776339) (lf 4094124075) (lf 132506789404841) (lf 100066161770526)) (node (lf 1368227) (lf 14564270279) (lf 1024107) (lf 123157785346106))) (node (node (lf 112710479093899) (lf 131403384971431) (lf 999917878962176150) (lf 3227973)) (node (lf 47830836371463) (lf 1499191) (lf 14967038111) (lf 105562780467216)) (node (lf 86322065875085) (lf 68723839311901) (lf 16175194287) (lf 12482723875)) (node (lf 30239724216359) (lf 6241755149) (lf 3227907) (lf 133053792796736)))) (node (node (node (node (lf 1597587) (lf 15369683030) (lf 1597587) (lf 1597587)) (lf 2751782921) (lf 53331750395921) (lf 3391773)) (node (lf 96217938911367) (lf 106114751783085) (lf 136903762043081) (lf 3293533)) (node (lf 7896026205551489900678) (lf 66524279136281) (lf 1941733) (lf 117657945423896)) (node (lf 999886538786652302) (lf 1646787) (lf 134706483585203) (lf 1015843))) (node (node (node (lf 13355901063) (lf 1876074) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 14430134419) (lf 3359023)) (node (lf 1812111379) (lf 7084346957107568115856) (lf 14832787611) (lf 3285391)) (node (lf 1269787) (lf 136902151184565) (lf 1071984270166999206) (lf 13087506460)) (node (lf 123705863905425) (lf 963880284776317062) (lf 1693419988130267224) (lf 12214640694))) (node (node (node (lf 5033517067) (lf 16643981418) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 16443449557) (lf 3277113)) (node (lf 86321931657363) (lf 8929061900174174208146) (lf 15101305037) (lf 3375485)) (node (lf 12550660251) (lf 102816351084699) (lf 136905372803241) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 876603) (lf 12483117114))) (node (node (lf 918828891648401546) (lf 1071953480082866318) (lf 53332287348821) (lf 3211591)) (node (lf 118207768879251) (lf 1396146674501730326) (lf 193520556802128) (lf 123154966773776)) (node (lf 990879889489084564) (lf 175926223011888) (lf 62129454063665) (lf 1335363)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 3350935) (lf 14362894422)))) (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 3825541129) (lf 132505178579089) (lf 3473695)) (node (lf 783713206245908614) (lf 97318524493969) (lf 123709622493337) (lf 3473761)) (node (lf 10330573028832560988168) (lf 94300641405253634983526424) (lf 1612345848116297798) (lf 131951596797976)) (node (lf 88521357598865) (lf 1876169) (lf 133605831098546) (lf 117659421818926))) (node (node (node (lf 84122371432583) (lf 16242221170) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 6241820755) (lf 3522863)) (node (lf 3422773267) (lf 1466419) (lf 122060556353690) (lf 3506545)) (node (lf 32437673615371) (lf 136902151184537) (lf 1908841) (lf 15369207836)) (node (lf 8264866511433774596240) (lf 7047028807) (lf 136905641238745) (lf 131953610063926))) (node (node (node (lf 11476787339) (lf 16107143280) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 1761367) (lf 3408193)) (node (lf 1237015) (lf 4094107701) (lf 123709890928797) (lf 83572547584016)) (node (lf 1286173) (lf 102816283967642) (lf 7315742763) (lf 10604068894)) (node (lf 1417385) (lf 13758980235) (lf 8389500989) (lf 12483264570))) (node (node (lf 2080514063) (lf 35737416622125) (lf 66526426882121) (lf 3490127)) (node (lf 118207768879239) (lf 101717107859607) (lf 1013431976714698912) (lf 9664544784)) (node (lf 1302559) (lf 12953452704) (lf 1657386792259289136) (lf 15033172003)) (node (lf 127005875314855) (lf 5436399631) (lf 3547567) (lf 15436636262))))) (node (node (node (node (node (lf 1204359) (lf 16241942642) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 1712209) (lf 3490065)) (node (lf 2080497671) (lf 35737416605713) (lf 103972048106303450790821912) (lf 3359063)) (node (lf 118208171532423) (lf 100617260679318) (lf 1089996469384528034) (lf 85772107743256)) (node (lf 88521357615255) (lf 811075) (lf 1085498367919390896) (lf 868387))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 1080987069898653896) (lf 3260709)) (node (lf 10035389090457605750792) (lf 106114751766673) (lf 136903761928345) (lf 3424615)) (node (lf 101715094446217) (lf 106115288719529) (lf 128108608643239) (lf 10469269532)) (node (lf 123708011454623) (lf 5839069255) (lf 112434676543674628493180980) (lf 11677958190))) (node (node (node (lf 900812294652559497) (lf 15435907174) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094009387) (lf 7852499029) (lf 3359031)) (node (lf 12013723795) (lf 133603213615283) (lf 68725987057749) (lf 3252619)) (node (lf 102814874558603) (lf 9150449853405299277976) (lf 108807751488355205353373736) (lf 10469998620)) (node (lf 352291) (lf 5973286921) (lf 1121530463204868280) (lf 12482797626))) (node (node (lf 7453250302387237781643) (lf 97318524510375) (lf 1540278906820018198) (lf 3547567)) (node (lf 30238650327059) (lf 12148170901) (lf 15101321375) (lf 95667175669776)) (node (lf 10478164998020038606868) (lf 68723839311925) (lf 132507057627309) (lf 11678277678)) (node (lf 1876149) (lf 7315529805) (lf 1949918) (lf 126456722931776)))) (node (node (node (node (lf 1335435) (lf 1597564) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 6510223377) (lf 3162395)) (node (lf 87420906365063) (lf 62125695639569) (lf 123709622509769) (lf 3539287)) (node (lf 7895918115861830975622) (lf 35737953558569) (lf 958565) (lf 102264782405656)) (node (lf 999887088878043286) (lf 1859779) (lf 7852679251) (lf 16241680498))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 12470512450370236071954) (lf 3211559)) (node (lf 7674638256168252850316) (lf 132504104607913) (lf 9150593986187708924056) (lf 3309929)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 131407143526567) (lf 102265050841116)) (node (lf 106113677893777) (lf 127008023060679) (lf 1103514964915290292) (lf 13087719478))) (node (node (node (lf 5033287691) (lf 15436054630) (lf 5033287691) (lf 5033287691)) (lf 4094009357) (lf 14832804051) (lf 3522871)) (node (lf 14161436819) (lf 133603213598867) (lf 68725987057693) (lf 3539321)) (node (lf 10671579283) (lf 4094124059) (lf 136904835915977) (lf 102265185058846)) (node (lf 1400995) (lf 15638012103) (lf 1024059) (lf 12483076154))) (node (node (lf 95118293082253) (lf 131403384971407) (lf 999917878962077846) (lf 3260741)) (node (lf 47832447049751) (lf 31339772698647) (lf 1843297) (lf 9664225296)) (node (lf 121506840682645) (lf 1581121) (lf 16040911023) (lf 12483584058)) (node (lf 30239724199943) (lf 14027432139) (lf 3285391) (lf 136352327729216)))) (node (node (node (node (lf 873787397950750854) (lf 126458199326806) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046766631) (lf 62128917192721) (lf 3359007)) (node (lf 711647915559436422) (lf 97318524526737) (lf 119311441666201) (lf 3318163)) (node (lf 7896026205551422750854) (lf 66524816023605) (lf 2007269) (lf 123155503644696)) (node (lf 88521357631641) (lf 1745091) (lf 134156727894226) (lf 1335420))) (node (node (node (lf 13356032135) (lf 16107044965) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 133605092909203) (lf 3440943)) (node (lf 3422724115) (lf 8855301943827497320616) (lf 14967005339) (lf 3375473)) (node (lf 17044376608787) (lf 136901614280857) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 123708011454617) (lf 1035937878814244998) (lf 1693419988130267192) (lf 15369420854))) (node (node (node (lf 11476770955) (lf 1015914) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 14564368533) (lf 3326265)) (node (lf 99516339658901) (lf 1482805) (lf 15101304989) (lf 3391869)) (node (lf 12550627475) (lf 12550815914) (lf 136904835670185) (lf 123155906297886)) (node (lf 1384611) (lf 15638012041) (lf 8389566557) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 1071953480082833550) (lf 53332287348809) (lf 3359055)) (node (lf 87421443301511) (lf 1396146124410372118) (lf 193520556769360) (lf 9664503824)) (node (lf 990879889489084556) (lf 175926222979120) (lf 1657386792527921232) (lf 1597603)) (node (lf 100617059377319) (lf 15906513101) (lf 3449251) (lf 15033983072)))) (node (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 7046897705) (lf 132506252353737) (lf 3490079)) (node (lf 783713206178758790) (lf 132503030849705) (lf 136903762026649) (lf 3490145)) (node (lf 101715631349911) (lf 94300641436780481642561560) (lf 1612345848116068390) (lf 133051108442136)) (node (lf 106113677910169) (lf 1745101) (lf 2007157) (lf 123156980039726))) (node (node (node (lf 92918464454791) (lf 16643981413) (lf 92918464454791) (lf 92918464454791)) (lf 102816082649227) (lf 7852433491) (lf 3211569)) (node (lf 5570256915) (lf 92487031319405306755432466) (lf 122060556288154) (lf 3539313)) (node (lf 10404224881745549475850) (lf 136901614182553) (lf 66528037642343) (lf 10469851164)) (node (lf 8265006124671624773784) (lf 4899528713) (lf 136905641107641) (lf 133053121708086))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 11142049619144025096206) (lf 48934106488855) (lf 3440961)) (node (lf 17044108140563) (lf 3825639445) (lf 123709890863261) (lf 85771570872336)) (node (lf 33537051025429) (lf 35738222026805) (lf 7181262891) (lf 131951999451166)) (node (lf 1482921) (lf 112163810721930) (lf 8389369917) (lf 13087801408))) (node (node (lf 3154255887) (lf 35737416622121) (lf 66526426882073) (lf 3539279)) (node (lf 118209782161559) (lf 100617327796375) (lf 1013431976446263456) (lf 131951059927056)) (node (lf 17044242358287) (lf 106115221553312) (lf 132507192074449) (lf 15033720928)) (node (lf 127004935774343) (lf 183623811153990) (lf 3383707) (lf 868419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e62432c43308d5 0x1bb2433c2850522 0x219e43386e70506 0xe8a434c40d07fd) (w 0x1ec130486b87a2 0x21be36d861690db 0x21ce0c088718cb6 0x196a31bc6cd0c6d)) (q (w 0x121438e48758db6 0x199243bc85b1056 0x17ec33146658bfa 0xd6243cc61f06ee) (w 0x1b34365487b826a 0xe8a43fc65f10fb 0x1b6c31a4497892e 0x1b2c366869a9103))) (q (q (w 0x16e4441c4f70d97 0x221e29f85b4910b 0x614444c86f0d31 0x223636d86c89117) (w 0x1aa2447c6db0d31 0x21d431a46a98bf2 0x2236446864690eb 0x16e2435c3ef10d5)) (q (w 0x1a6427b48918d96 0x18862fe86209127 0x1a8430348958306 0x225e11a835a8c0f) (w 0x18d40c18261026a 0xc0a2ffc5ff0c2e 0x80418246178596 0xa0c1bb463581f6)))) (q (q (q (w 0x18e435d861c9133 0x8de11b82609137 0x5a44ec74b0e9e 0x65244fc1d1059e) (w 0xc4c17848a18212 0x228e17585b085e3 0x60a452c89b0305 0x18e42fc861d10f6)) (q (w 0x22a60708184914f 0x13ea455c2e505a1 0x113443548ad836e 0x12fc25e84fb09fa) (w 0x21c40c2486b89c6 0x3e40c9487186ea 0x1fd43bd8016915f 0x22ce350869e9163))) (q (q (w 0x1aec33d48b58cc6 0x22e6157837e916f 0x19f245dc41f09fd 0x100c33ec63b0d42) (w 0x17dc32448bd84c6 0x22fe44484f48bef 0x1dbc0a28149002d 0x5a460c14b0f92)) (q (w 0x5a461c797101e 0x5a3b8c7df0ee2 0x5a3bfc77f0fee 0x19ca3b7c7c90ede) (w 0x1f2631583930bea 0x18e2246c48d092d 0x198413184978bf2 0x4400a815a8c73))))) (q (q (q (q (w 0x1e0e3c1801682b7 0x23161c5838d0975 0x16e2463c6db0c8d 0x231c32d487f90fe) (w 0x232e2fd864c9193 0x186c344c6cd0d11 0x1a1a467c465119b 0x234636486878db6)) (q (w 0xbda469c5f70c35 0x45a46ac61f1196 0x1dac00b48d7818a 0x17f431e476b8f5e) (w 0x1ec4189881e8bfb 0x80c183463d8fc2 0x1ec423c87c091b3 0x1a1c34c48db8f66))) (q (q (w 0x1b5e36c86d691bb 0x17122fdc5fb0c3d 0x8940f4461f8932 0x1f8c189882e91bf) (w 0x1b4c31248e18f66 0x7a2329c1d50ca6 0x21143cb87a7052a 0xafc2f7864291c7)) (q (w 0xa6c3d345ef8c4e 0x1dec0f448e391c6 0x19a41c9477b902a 0x21143cb81e891cb) (w 0x7542fa862a8f2f 0x18ae02d82788beb 0x63a473c0930321 0x23ae0a688e981e2)))) (q (q (q (w 0x23b61bc825106ad 0x172428b85ab11bd 0x166246fc1cd0b8a 0xd5a477c5110a2e) (w 0x1a62478c35900c2 0x22d41ba48f39102 0x23de0aa819491eb 0xc1a47cc43508d9)) (q (w 0x65247dc1cd03a2 0x23fe0a888fd8126 0x24061c4838d08e1 0x1c72481c2a306f1) (w 0x18e41ba49058afa 0x19de36d86768c73 0x241e20186db8d32 0x2426427854910b9))) (q (q (w 0x205a485c8b70c39 0x1922486c81b0a92 0xaa41be46378c6e 0x243e0db837a8c93) (w 0x233c0c249118652 0x80c2b785389227 0x245e1018278922b 0x173c3b082cb0e9d)) (q (w 0x1d1a48cc7650b96 0x215a1b0c36306c2 0x14ea48dc73f06da 0x61248ec389071e) (w 0x194c18e487990f2 0x8fc315835a8ca7 0x1e6c00b462b8bca 0x23ec00b47678ece)))))) (q (q (q (q (q (w 0xb9c06d479b9202 0x144428b859685cf 0x247e11f827491f7 0x2486131889b0309) (w 0x156a105c1cd0415 0x156e2c3858507a6 0x248e0fb829b04ed 0x170a492c2c106ad)) (q (w 0xc0a493c5130a2e 0x1622494c0f30592 0x1ae2495c3d107aa 0x11e43d2492d8bf2) (w 0x78c1a2479d8f3a 0xa041bb47a583ba 0x15c02e80a8925f 0x7740f183429263))) (q (q (w 0x15a628a85689267 0x9d249ac2e506b1 0x18dc13249378476 0x24e636885e88c6f) (w 0x24ee0ea80030c46 0x1fa206dc45701b5 0xdd249ec8550626 0xa43ac26110ea)) (q (w 0x16ea2f4c5eb0bd2 0x13822f5c2f5111a 0xc4c390488d889e 0x55425e493f8622) (w 0x250e18a85b89283 0xdda4a2c1f10a41 0x17e433049478626 0xc4c40545f98d72)))) (q (q (q (w 0x3240c746b98fbe 0x252e46482f29293 0x55c25e494d86e6 0x25461108274929f) (w 0x130a4a9c32706f1 0x1a024aac38b071a 0x167c2dc46818da2 0x25660d3818e92af)) (q (w 0x1e8e3d182810dfd 0x1e8a4adc25b0506 0xc543f747a390ce 0x257e21984c292bb) (w 0x1a9a2b1c5630af5 0x13541d146a78d9a 0xcc01b847092c3 0x259622983a292c7))) (q (q (w 0x1226244848f0745 0xd1a4b3c4a10745 0x134c4b0496983ba 0x25b623f85b892d7) (w 0x17224b7c2bd06b9 0x125c13049718a7a 0x1c4c385801692e7 0x1c4e2fb82f28e17)) (q (w 0xe4c00189390cd1 0x24e6455837a8cd3 0x5a4bac56f0a09 0x89c1a241d783ae) (w 0xe8a1a2c37d06f6 0xb2c183441f883e 0x13fc1fa84fa92ef 0x25e6165835c87eb))))) (q (q (q (q (w 0x14123e4c7c903a9 0xf341da45058a22 0x23d647a84f292f7 0x1af24bec41709ed) (w 0x10cc23646bd8d42 0x260622c859692ff 0x13ca4c1c431097a 0x8bc2e2498588f6)) (q (w 0x23241bb49878b82 0x17bc0ea48c985e6 0x118a16dc2db0b22 0x12f22c8c181119a) (w 0x6022f7c4c307e2 0xb2c2ce498981c6 0x6e420d84fc9317 0x12ec03183de931b))) (q (q (w 0x234c0c2498f897a 0xdb41b9499185e6 0x21fe43f83729327 0x16224cac15506b1) (w 0x26662f289978a92 0x237623288dd09ed 0xe8a4cdc1ab06f5 0x16224cec4a3093a)) (q (w 0xddc2dd827b0a7a 0x126c4b3499f8636 0x106620c841e92cf 0x24ac2c285670745) (w 0x24ae1748356883f 0x60c4d0c88909ed 0x269603e840f1347 0x14fc24288830b75)))) (q (q (q (w 0x38c23d88ce9107 0x254413c49a79312 0x1a7e35e869e92a3 0x15ea35ec2cb0b31) (w 0x50c0c849a9881a 0x26b620684f49357 0x232e17988cb0d19 0xbca4d7c2bd05e5)) (q (w 0x26ce0c089b191a6 0x26d623188cd0309 0x15da4dbc9a10301 0x233c0c049b9881a) (w 0x13da4ddc0ef119f 0xcb418249bd8816 0x19cc1c949bf83f6 0x270609a81808ce7))) (q (q (w 0x13cc323c88f0c8d 0x1a84346488f85e6 0x270e0da84fe8d1b 0x264a4e2c3b708d5) (w 0x193a4e3c6a30cca 0xd4236464f8cce 0xfc05649c988d6 0x272e32782f6807f)) (q (w 0x13ca4e2c9c91389 0x124427c49cd88e6 0xc0c019820a939f 0xea423049d18602) (w 0x2756077818093a7 0x169c33886970d85 0x1a2423149d78726 0xc9c18049d98d36))))))) (q (q (q (q (q (q (w 0x14d411185c893b7 0xb0c2cc49dd8aa2 0x19b41c949df8b56 0x14d401b83b48cdb) (w 0x15242e049e18a66 0x279622885c093c7 0x17244f3c2250ab1 0x19c6338839293d3)) (q (w 0x165c2ce82e90b61 0x27b62fc837493d7 0x151a4f7c6cb0b69 0x85e28e8521042e) (w 0x147620086db09e9 0x19ec35d861d0305 0x19ee03e84030a8f 0x12ea4f8c90709ed))) (q (q (w 0x56426149f388a6 0x27de07188dc93eb 0x13ca4fcc0ef05e5 0x15242c149c7938e) (w 0x27f603e818293f7 0xc024ffc31106ed 0x1712500c3030066 0x30c1734a038656)) (q (w 0xb9e0e985048187 0x82216ac1d105a9 0x145c2d74209839a 0x141e0e985068a0b) (w 0xed21d9c3890765 0x74416943b58712 0x90e0e7824285a7 0x10ea120c1cf0481)))) (q (q (q (w 0x734106443b871a 0xede1c483b6841b 0x228a168c1d105a1 0x145c2d845af8a2e) (w 0xf7e1c583de8b63 0x22aa2acc5130ab1 0x13a44af48a383a2 0x1e8e1b787a29157)) (q (w 0x25ea4afc1d312e9 0x13944e749758712 0x150e285854292f7 0xeb22d3c50f0b4d) (w 0x71c11c43ad8706 0x151628585448473 0xafa2d2c50f0b49 0x14342b242bf8392))) (q (q (w 0x10be1c2842e8acb 0x7ca0fac1c503e9 0x72c28141f3838a 0x140e07d89be8397) (w 0xb6a49cc1d11271 0x17c400142db8a1e 0x17ce2f980028be3 0x752001c5ed0005)) (q (w 0x18940ea45ed8c46 0x189631381d48c47 0xe4a0eac62903a9 0x19bc1c946278cd6) (w 0x185636c86148727 0x1812304c6cd0c11 0x1a8430546058d76 0x1836333860c8c17))))) (q (q (q (q (w 0x183a314c6d10d49 0x1b44316460f8da2 0x18ce36886328c5b 0x189a311c6d30c45) (w 0x1b1c32046278da6 0xe36380028c83 0x1802333c6c70cd9 0x1ad431246018d6a)) (q (w 0xe4e35a83928c4b 0x17c2335c6970d29 0x1a5c33845f18d2e 0x180e32c86028cdb) (w 0x18c2309c6590c25 0x196432b46318cb2 0x17ce32c85f28caf 0x5a0e6c1cd002d))) (q (q (w 0x74c00b41db83b6 0x70e0e1801683a7 0x5a0e7c1cf002d 0x76400b41d183a2) (w 0x19663ba801683b3 0x5a337c781002d 0x1e1400b46718e92 0x1a5e3c780168d2b)) (q (w 0x5a350c78b002d 0x1e4c00b46a58e52 0x1aee3c480168d6b 0x7a200bc6e5002d) (w 0x3c0f440098012 0x4e00981e8801f 0x72a0f4c77703d1 0x1e0a0e5c509070e)))) (q (q (q (w 0xe3c17343878ff6 0x141e288850685cf 0x74a284c51112bd 0x1dcc0e141d3871e) (w 0xe061c086588387 0x7a232cc7f90cdd 0x1d4c33841e98ff6 0x19c63fe86948cdf)) (q (w 0x1a8234ac8070d2d 0x1cd435246979006 0x1a9640586b48d43 0x5a35ac8010d75) (w 0x72416d40178de2 0x3c00481d085b7 0x1b1e03082408d77 0x1912366c0cd06b1))) (q (q (w 0x17343d346458be2 0x186c43e85ba8da3 0x1b6632782f28da7 0x1672372c44f1301) (w 0x179a228c59908a2 0x9642b446f18ad6 0x17ca394c5830b12 0x1cd60c280ed01d2)) (q (w 0x278a3a4c36b0be9 0xd8c4f647738b52 0x1dde2d8859a8eeb 0x10442a3c5470801) (w 0x404181478180fa 0x3bc43c4783859a 0x1b443d0478580fa 0x1e2611083008da3)))))) (q (q (q (q (q (w 0x12ea3c5c2cb06b1 0x138c4bd843307de 0x38c2c8478f89aa 0x1e861d884708f27) (w 0x119a3fcc49b0ee5 0x3640ba47fb81ba 0x257e1848378900f 0x7324c0c0e508c5)) (q (w 0x19b435949bf805e 0x1ab42a145658aca 0x23c0c946b38c46 0x21f432d899e939f) (w 0x13ea4f6c61b10de 0xc244c94a0589c6 0x28261ec84ba940f 0x15f2505c13513a9))) (q (q (w 0xd622fcc3770bf2 0x283e09a8a0d857a 0xdea508c03108e1 0x941d64a138652) (w 0x285610f8542875b 0x285e27680f908d9 0xdf250cc2e906b1 0xf4c2c24a1b8566)) (q (w 0xeb41ff4a1d8b0e 0xacc2c443ad8802 0xf941f183fe943f 0x13c01085f29443) (w 0x10ba010c40307fe 0x13e23084650176 0x2ec21780210d09 0x16e2010c46108ca)))) (q (q (q (w 0xdf205dc5b5142a 0x1a4c2684a15835e 0x13a42f346678cce 0x288e159837e8d27) (w 0x1ac23d0c10b0f41 0x22d427946b18bea 0x1242f44a2586e6 0x28a60aa818e944f)) (q (w 0x28ae29d83cf0a69 0xd6a516c0ef1299 0x27642794a2f80ca 0x28c6032824093b3) (w 0x602519c14b06b1 0x193c4d74a35917e 0x51e0a3835a935f 0x1b3251bc41909f9))) (q (q (w 0xb2c18046cd819e 0x1fee21687fa9473 0x28ee26d84d90745 0x82251ec32b06f1) (w 0xde29a8533006e 0xe8a104c5530745 0x2782245c4950916 0xe8a51fc533079a)) (q (w 0xdfa520c4a7093e 0x14142e24a43867a 0x291e19e85c8948b 0x85e33686af042d) (w 0x40c524c2c9060d 0x293619285c49497 0x15f2527c2c106b1 0x16ac52647758eea))))) (q (q (q (q (w 0x294621c859c949b 0x162e2b382ab0b15 0x166a529c40d136d 0xd6a52ac5ab058e) (w 0x13ac0c84a5782aa 0x296e16589d094b3 0x82e2aa85490415 0x17024c0c47b1301)) (q (w 0xc242e34a5d87a6 0x60c09c87348b8f 0x297e06e81848e6b 0x13ca530c68708c1) (w 0xa342fa46cb8d96 0x4d40c142898512 0x298e0778184851b 0x1692532c32b06f5))) (q (q (w 0x2592361c66d0d86 0x16a42cb4a6787e2 0x29ae23c84f694d3 0x17224f7c9ef09ed) (w 0x15f2536c551067e 0x227c1ac469f8d3e 0x29c6080818e94df 0x2642539c4590745)) (q (w 0xcec2e44a7581c2 0x29e622a850494ef 0x10342be4a7b8b86 0xfcc03a4a7d925a) (w 0x29fe29e857c87e7 0x32601980c90399 0x271a540c23f06b5 0x133c47a49c7899e)))) (q (q (q (w 0xc6c3e04a8386da 0x26612d8098950b 0x1ef2543c6a309e9 0x1840e74a898522) (w 0x2a3620784f49517 0x2892547c8b312f9 0x1eea512c4850636 0x9fc2f64a918b9a)) (q (w 0x13741d14a9384fa 0x9fc0ea44dd89be 0x3c3b544df84fa 0x1ba254ac7b70026) (w 0x52c1ad4a97881e 0x2a560048a949533 0x113622a844d0b2d 0x65254dc09104ed))) (q (q (w 0x258254ec14f01e2 0x38c489496188a6 0x2a7e15282769227 0x2a862f783df0985) (w 0x1002551c2c706ad 0xe6c25646db8db6 0x1edc54a44ab8956 0xab419c837e895b)) (q (w 0x2a56199837a8f6f 0xd62552c2a706f9 0x227c5284aa7859e 0x1662554c7af0ed6) (w 0xd5a555c2c70b56 0x13ca556c35b0196 0xb2c4164aaf8d32 0x2ac62e785cb0f9a)))))))) (q (q (q (q (q (q (q (w 0x17aa559c1eb04c5 0x14cc29d853d03d6 0x31c01681d0956b 0x2ae606381d0956f) (w 0x16742cb82e905a1 0x11b41e683b69577 0x10cc2ce43b788e2 0x165c174859c957b)) (q (w 0x91c49d4abf8866 0x2afc168859c9277 0x80c1824ac18866 0x73c0e682789587) (w 0x2b1e1d783a2958b 0x25be17b823512dd 0x17b2564c9271081 0xa0c4ff4acb8c66))) (q (q (w 0x2b36154837893ff 0x2b3e01780310a75 0x27d421d844f097d 0x140068112889f) (w 0x2b4e1b587c895a3 0x1b8233dc4110cf5 0x100a56ac07f0112 0x10442be4ad78752)) (q (w 0x2b6e20886f495b3 0x244a36dc6db09ed 0x3bc2314add8752 0x1d7c09d874095bf) (w 0x133c2794ae18fae 0x2b96077899095c7 0x1002573c4330b2d 0x2243a84ae9881a)))) (q (q (q (w 0x3c004869495d7 0xa540044aed907a 0xa5435d4aef8536 0x243b74af18536) (w 0x64a579c7d1001e 0x23a257ac0f7012a 0x73413948e9829e 0x7a40078009039e)) (q (w 0x9cc02d89be95ef 0x4c57949bf84ea 0x26fe55689be95e7 0xd6a57bc01315ed) (w 0x2bee11d8af9937e 0x1d64004800f0cdd 0x1dc23acc7590026 0x1f94004800f0026))) (q (q (w 0x80407d83068fcb 0x166422885ae95fb 0x2c0604a877095ff 0x16142c483f70ad1) (w 0x15a60498b0087ef 0xd0a365c6cb0b71 0x2c0611182e505f2 0x2c0e3f383a90fc1)) (q (w 0x2c16113822304e5 0x29824e7c19d139d 0x8ec1ad4a618752 0x2c261728356960f) (w 0x2c2e113822304e1 0x1662586c40d09ed 0x15bc1db4b0f8a12 0x65604a8194876f))))) (q (q (q (q (w 0x2a82083c4ed020e 0x255408381cf086a 0x41e11f84ed02aa 0x22588c201060d) (w 0x13da589c3350676 0x16843804b15881e 0x1741ad4b178e0a 0xb9a58cc1510322)) (q (w 0x2adc1ac4b1b8ad6 0x4aa55bcb190322 0x7a206dc13101b6 0x3c40c64b198536) (w 0xfe403a40f1829a 0x2a820c6c17102ea 0x252600684eb1292 0xfda58ec33b06fd))) (q (q (w 0x27240864b1f8ada 0x7e454d4b2188da 0x2c9604882709647 0xe8a593c29d03f2) (w 0x9da20dc41b0842 0x1794594c02d0066 0xc141808ab91657 0x2cbe2e6875c965b)) (q (w 0x170c2e283d513cd 0x11541cd89e89663 0xd624f4cb310a0a 0x2cce174892b00c2) (w 0x2c1413b805d0485 0x90e113822303ba 0x100c1e3801f0075 0xee20780a709ee)))) (q (q (q (w 0x2cd62a4856b0b09 0x2cde3a785d50eb9 0x22f259cc41909f1 0x22f61d481f10502) (w 0x98a59dc4230745 0xcac180467d8cfa 0x1e763ce879e967b 0x1c5a3cfc32b0b91)) (q (w 0x20ba59fc47908fe 0x1c8659f872108f6 0x2cfe40884850e29 0xfd427d83d314e5) (w 0x147a539c4e709fe 0x2cfc40f4b418752 0xba418047218e42 0x245e2b78916967f))) (q (q (w 0x2d0e23583cf1389 0x2d16414847b0e35 0x9ca5a3c29506f1 0x31c16a4b4980ba) (w 0x9da16ac3050602 0x267445d4b499692 0x22743ae48bb8732 0x9da3a5c74b15aa)) (q (w 0xfda44ec22b044a 0xf3c2e4499d8aaa 0x17243904b4b88d6 0x8fc55c4b4d88e6) (w 0x179a5a7c35906b6 0x131425e4b518ade 0x2d5619e837a96a7 0x21aa2d6c5ad0745)))))) (q (q (q (q (q (w 0x35c0994b5789ae 0x2d6e044818496b3 0x2d625aec0890305 0x25825acca41066e) (w 0xe7c2544961891e 0xe3c2834b5f8732 0x14261c785088a0f 0xfca064c38d0191)) (q (w 0x144c4f3405980b2 0x2196274886487e7 0x22824f3c56b13f5 0x6ac54a48a189da) (w 0x2d860d987b693f7 0x2d521c5c38b14cd 0x10742c54a678356 0x2a762758a9c8b17))) (q (q (w 0x1aea4d5c4eb1355 0x3dc4e746bb8026 0x23a627588e8939f 0xeda588c10b1621) (w 0x12545a543b78bca 0x263e462898e9697 0x1b0a4f5c8fb13d5 0x11ec4fb450f8a1e)) (q (w 0x27de2898a728d87 0x2522539c9271661 0x7744ce414f829e 0x2cc60f38b589293) (w 0x27220fc1e5083d 0x45204dc09b000a 0x1aea04ec111000e 0x1f44579411183d2)))) (q (q (q (w 0x11442d88598822b 0x1aee0168a1088a3 0x1b7a508c40f0e09 0x7ac13b4af3881e) (w 0x173c4104b5980f2 0x144c28a858496c7 0x2d961d4884e8b0b 0xc1a5b3c02d0609)) (q (w 0x15a62b48101059a 0x1bfa5b4c1e90399 0xe9448a4b6b881e 0x25662738958922b) (w 0x2db6427853f10c5 0xdea5b7c05f04e9 0x1ac42a24b718332 0x2dce28385328d63))) (q (q (w 0x2dd62e182e90605 0x2dde423853f10a9 0x3c562c0131589 0xa5414d81e915de) (w 0x3c00986a496f3 0x2d425bdc8410012 0x3140864b7d89c6 0x2e0627184be96ff)) (q (w 0xd625c1c2a91479 0x1b1c1ac4b85818a 0x2e1e0f189250d8f 0x2bfa4a9c2af12a5) (w 0x7f41734b898596 0x88451c4b8b88a2 0x16844224b8d94b6 0x2bb25c7c841107a))))) (q (q (q (q (w 0x4c35288c30b42 0x2e3e5c78009001e 0x24007801303a5 0xb040884b918a22) (w 0x2e5600981cc9727 0x2e5e492826706f1 0xde25ccc3ef07bd 0x2e7619d8b9b8536)) (q (w 0x12fa5cfc4331391 0x18d43374ba18296 0x24413c4ba39252 0xa9c1568b92974b) (w 0x2ea61658356974f 0xc0a5d5c25106f9 0x2eb61658a390066 0x25925d7c2eb0b31))) (q (q (w 0x11b42388901079a 0x259607d812e879b 0x2d9a5d8c8b31619 0xf442e44b67805e) (w 0xb042824bb387a6 0x80c1804bb58596 0xc140fe8b92976f 0x2cbc3b24bb98606)) (q (w 0x2ef653d879e9777 0xea40104bbf8aaa 0x27364e685c88043 0x29e62e18a790b91) (w 0x2f0619c81b706fd 0xc5423f80e50bd5 0x2f0e27483b48bd7 0x2f1603080651155)))) (q (q (q (w 0x1c6400780130e15 0x1f2238cc7190012 0x93c10e83c708ea 0xddc27b84f507da) (w 0x1a6405280a706ea 0x187443786050cb6 0x3c00486b4814f 0xc1210ec8350026)) (q (w 0x73a127c32d03ee 0x11421e3c0130012 0xfb619583271722 0x2f1e08a85d50439) (w 0x1f6201bc549006d 0x1f525e4c5d50ba2 0x2f265e488530ba6 0x1c525e5c56d0da1))) (q (q (w 0x1ec238ac0ef01c2 0x1c5638a870d01c6 0x9825e6c00f002d 0x4c57648f391e6) (w 0x1f040f8884c979f 0x17bc1e684bc97a3 0x21921e6c4e90866 0x21921e7c3cf07aa)) (q (w 0x2d0a1e8c3cb07a2 0xe2c37288650a4a 0x255445583cf0746 0x10cc27484bd0bde) (w 0x2d0e044888a879f 0x23040ad4bd3935a 0xa041ba415b8016 0x10125eac7e30dea))))))) (q (q (q (q (q (q (w 0xbd2202c3a90112 0xb40c74bd781de 0x2f6e141837497b3 0x29da5eec31106e5) (w 0x2244904a778aa2 0x20c42e5882c9243 0xa0403d887897bf 0x1d5c077881097c3)) (q (w 0x17225f1c4eb09d2 0x27de25285c513ee 0x2f9628b85130b81 0x219e4ad88670fd5) (w 0x2bc0558229056d 0x8a6150837c815f 0xade1ab82f904e5 0xe3c1c6839713d5))) (q (q (w 0x2f9e11e8ba892b7 0x27fa5f4c2cb0b35 0x11b24a5c3111296 0x142412049ff818e) (w 0x25a60f1896897d7 0x9da5f6c4c502ed 0x69c0c841f983f2 0x131c3364bef89ce)) (q (w 0x1d261b3874897e3 0x50455bcab7031d 0x132c263867297e7 0x26f624189bc97eb) (w 0xe8a5f8c4cb17e1 0xf2c4f049839306 0x176c27a49e18a66 0x22cc330892d0af6)))) (q (q (q (w 0x10e44a74bf78cc6 0x2fe607d812c929f 0x28ac29d8acf0769 0x247e046891e876b) (w 0x2fd2434c3d910d1 0x133c39b4a2b8be6 0x2ff62a485c297f7 0x1cda5ffc4a50b89)) (q (w 0xa4456c4c018276 0x30160f582f69807 0x9da20cc7f90831 0x15b42f347f980f2) (w 0x16ac19a85c4980f 0x302e07585e89813 0x108c52087730745 0x240a4ccc999083a))) (q (q (w 0x2d8c3e54c0d85ca 0x303e437818296c7 0xd4643783510301 0x60430d834b0e25) (w 0xd4432d434b869e 0x1c4e27184bc86a3 0x13ec27e849d0835 0x304e19f877a9823)) (q (w 0x107a60ac3d90f01 0x15ac1fb85c908aa 0x1fd440d890d17fa 0xbbc0c2441f902e) (w 0x39e0738c0a85df 0xdea40bc1f105ed 0x72c290490d866a 0x14864b384fe8397))))) (q (q (q (q (w 0x169a605c4470b4d 0x6cc0584c178d82 0x21404085f08163 0x306e38a87549833) (w 0x98260ec33d17fd 0x2bfc1814c1f9136 0x308e2e5881c9843 0x121e3138691090d)) (q (w 0x161c2c485670411 0x82420e8b3a8413 0x220455983048acf 0xdd4438865b01ba) (w 0x2ace16189d08d23 0x2cee15882ab0ef5 0x2ae2612c5cd1031 0x2b0c1808b491652))) (q (q (w 0x2243484c278406 0x29cc17489e89853 0x2cb65a48b2c94e7 0x147a4b8c47312e1) (w 0x110c2d3451f83d6 0x1622221c5b70b76 0xe8a2a5c54b0846 0x129c2e445a7900e)) (q (w 0x29422dbc3310a9e 0x7dc16a4807859a 0x7ac06e830494a3 0x6d46084c2b830a) (w 0x152415189d0836b 0x1fc1304c118656 0x30be3f88c2d8502 0x2154618c5cd10c5)))) (q (q (q (w 0x30d627581c09867 0xbc2322c645057d 0x193c13b81eb141a 0x298a61bc4f30d46) (w 0x30dc3a88c3980fa 0x30de27986a30c42 0x21fa61dca910f85 0x17842dc4c3d8bae)) (q (w 0x231c32d86c906e6 0xc4c1ac82bd05e2 0x1fa2178c27703d6 0xbc61788c3f8b9a) (w 0xc4c27b864717ad 0xbc43f88a110eca 0x30ec13b81eb186e 0x224e207889285e3))) (q (q (w 0x65c0a582f11865 0x30de23c8c3285e3 0x2b92178cc3505e2 0x31061898a0d941a) (w 0x1d7c1ad823b07ed 0xddc2dd82910a7a 0x2a4453187510626 0x1a6c332862110fa)) (q (w 0x310e03c8b150d46 0x1fc43e18c410ec9 0x224a620c0791886 0x310e531889390de) (w 0x3102622c7c10ec6 0x310603c8c450296 0xc2c187828703a9 0x29a623c37306ea)))))) (q (q (q (q (q (w 0xdac1b385f50516 0x13d45fa8bf1188e 0x298c43786990cb6 0x218c3b1840f1893) (w 0x202441f87910fde 0x310423c847711b6 0x65c22e82f100f2 0xa044a342f1986a)) (q (w 0x310644b8260928f 0x103c27b86a30bfa 0x1eac3a6828100f6 0x198c4598b149897) (w 0x251c6218750989b 0x312a4a3cad5189a 0x31124a3c9470296 0x251e4a3876300f6))) (q (q (w 0x1054185830f15a5 0x3bc624887910e2 0x1d8c140807b15a7 0x20fc3c887ef10c6) (w 0x11dc23a88db1012 0xbc4368894708f2 0xbc661a819708ba 0xc4c621cc4d06ed)) (q (w 0x313644584f69897 0x1d44077840f00fa 0x312e13d8a911896 0x1f0c3b283130f09) (w 0x1e1613d8c4b0fe2 0x1e143b1807d1889 0x1d8c03e8ad28f0b 0x20fc3c887ef10c6)))) (q (q (q (w 0x11dc23a88db1012 0xbc413d878508f2 0xbc661a819708ba 0xe1c1ad823b1725) (w 0xc0c182824f0402 0x60c0c2813501ba 0x7ac12f47859252 0x3741ad8305046a)) (q (w 0x18840c18185026a 0x2a043c2425f8bfa 0x2c52449c8930296 0xa04569c25f0d46) (w 0x2cbc449c8930da2 0x8fc03e8ba2988b 0x1e456a86d104ea 0x97a622cc3f188a))) (q (q (w 0x8045964c4b8502 0x8fc0a34b2d8016 0x313e59688c3028f 0x1a8c628ca1109ed) (w 0x1b4403d828104be 0x31143f88765189e 0x1f43c24c459252 0x1a8c31081471746)) (q (w 0x9441ad4785962a 0x2b4a15ac2b5189f 0x2b4e368827b00f6 0xad411089190601) (w 0x31143c28ad30296 0x1fb62e587ec8f0b 0x2cb4569c1470d49 0x117c2ef8870988b))))) (q (q (q (q (w 0x1a8c20784f50806 0xa0403d825f0cfe 0x11e43b18c450da2 0x24a431a8ad288bf) (w 0x21341d2853895a7 0x8842078ad70806 0x19fc0a582b50456 0x2b4c368807b04be)) (q (w 0x218c3b1845f04f6 0x24a43c284790fde 0x2b4e61a819705e2 0x16e41b985e109e5) (w 0x21f432d86990bc3 0x1782622c61b10de 0x231c459865b0d92 0x2d645eb45e18c9a))) (q (q (w 0x283c1794b5994c6 0x1b840778a0f93aa 0xc4c62285e109d6 0x11e437687050dd2) (w 0x31560a3801698a7 0x185c3804b2d965a 0x18840c285cb01ba 0x172c38046178d46)) (q (w 0xd6262cca3918af 0x8941ad82551726 0x1bfc2c3858918b2 0x185c27b8407081a) (w 0x1b9c0a58ad50df2 0x3152373c6e1165a 0x3162596c9290c6a 0x2cb40a582b50442)))) (q (q (q (w 0x2cb649481c10dce 0x62c18182cb18ad 0x1c0c23c8c53165a 0x282a0c5cad30e0a) (w 0xd0c32d893510de 0xc2413d822706ee 0x2b4e62987029417 0x103c44242f185e2)) (q (w 0x25dc11d8b8f971e 0xbe41ac4c5384e6 0x314e0a5830918a6 0x25dc576829910b1) (w 0x23041ae4a499492 0x292417c820104ce 0x22cc2dc897d0b42 0xddc32f866310fa))) (q (q (w 0x314c184834904f6 0x1b441408c428b43 0x16860e083090b42 0x2bdc15bc23b056d) (w 0x3c0e683069493 0x2e4c0f480130012 0x217454786629887 0x292413d829906ee)) (q (w 0x1622524c8450612 0x14f442e8407056a 0x16ec4be84f7026a 0x21bc43e88b30306) (w 0xddc32d865f0cc6 0x2924368828100f6 0x168442287651886 0x2a6215ac30908f2))))))))) (q (q (q (q (q (q (q (q (w 0x94c0bc45a18476 0x60c09a897d86b6 0x1ec1bb865b10de 0x2dec2d086d10502) (w 0x70418482b50ec6 0x29260a5897c8b43 0x16860e085a10fca 0x2e4423c8b89171d)) (q (w 0x1682547c30916f6 0xcb4091811f09d6 0x16860c582f10646 0x310c2758a490381) (w 0xcb419185a10df2 0x62c08f812305e2 0xbc6046876a8317 0x2754279816306e5))) (q (q (w 0x231c2fd88b30cb6 0xc4c54841638c9a 0x29262e6873e8b43 0x2a445ac827b1506) (w 0x1c9423c85e1188a 0x168623c85a1138e 0x15d413d858910b9 0x196c2dd83770a7a)) (q (w 0x186c437840710fa 0x21ec2bac181136e 0x3bc0b182f3057a 0x1d1c3b2831302c7) (w 0x11e42d08a998f86 0x6740d48c330b43 0x30fc3f84b8f8316 0x3a409c85f098a7)))) (q (q (q (w 0x31560c2818301da 0x1a8c0ea86210112 0x13cc13f827d062e 0x1cb42678a83138e) (w 0x11e43da87690f5a 0xc308813e98b3 0x20462ec0bd18b7 0x604399872703de)) (q (w 0x271c5eb82f3030a 0xc4c0778c450bc2 0x271a62cc47918b2 0x31643a687250626) (w 0x11e454c8c5f88f2 0x4dc60c4a998692 0x137c3108a6313aa 0x271c279830b0d46))) (q (q (w 0x298a630c4cf1506 0x172c2d24c638112 0x19b436283e70bc6 0xc3c18584df0bea) (w 0x13d44c985a584fa 0x1b5c32d869906ea 0x11d4631861910de 0x133c1b68c6108ee)) (q (w 0x218c3a287c10ec6 0x2a64404883f0f22 0x6a46298b8f0da2 0xd72362c18b033a) (w 0x7dc14b8b9302b2 0x8fc046827904ea 0x1cf639e86a1171f 0x319651c8b490d29))))) (q (q (q (q (w 0xd641658b0715d9 0xd5413a4c67949e 0x60c06e80790606 0x2e8a634c1350302) (w 0x7dc6338c6902b2 0x1a8c31085cb18ca 0x133c54184f304f6 0x1cf631a89290e7a)) (q (w 0x1cf44228b8f1185 0x1cf631a892908f2 0x21bc4e0c0dd1381 0x2e4c32d830306ba) (w 0x7dc13d829706ea 0x8fc046827904ea 0x1d143b186a506da 0x18d439e884110c6))) (q (q (w 0x172c3a1473d9252 0xd645c7c2cb1083 0x61444d82649747 0xd740f580dd046a) (w 0x2e3c44dc3010606 0x21025c7c6d10112 0x2e3c0ac86a1175a 0x2e3e39e89290e4a)) (q (w 0xd64632c2cb10a5 0x20142f884de98cf 0xc0c165878d1076 0x20404280dd01d2) (w 0x19ba040c1830302 0x2043b08159175a 0x172c2e68c67026a 0x13cc18b86a30c42)))) (q (q (q (w 0x2e3c2678a83138e 0x11e439e86d11252 0x1d862168be88103 0x215a3c6c25506b5) (w 0x20ee43088058ba2 0xe9c4de840b120d 0x2e3e165883a920f 0x1cf436880891136)) (q (w 0x20ea635c0810eca 0x31ac0ac88c3175a 0x226a040c9290102 0x1b44165889b8112) (w 0x31b62e5885e98d7 0x218c3b1873d18d6 0x1cf60d4819d0102 0x28e45d681590399))) (q (q (w 0x218c39e8c6d1016 0x24a40ce81a90102 0x202e16587ec8e7b 0x202c18189c106b1) (w 0x11e427986a30c42 0x1fbc3f88731099e 0x1b1439e87510e63 0x1b160c5819d0352)) (q (w 0x1cb43958a0b16b1 0x31142f0834918be 0xc2423c89c70e4a 0x1cae4e38ba28bc3) (w 0x21f41b985d90b71 0xc24351869b0cca 0x20c2058a2a9017 0x3a440584f309ee)))))) (q (q (q (q (q (w 0x4d40c0818301da 0x1c9c39285e10e56 0x271c62287330e76 0x178662984790612) (w 0x1fc423c830902c5 0x2e3c1ac41638e8e 0x306449b87a68e57 0x9ec10d807903aa)) (q (w 0xddc0c185bb06ca 0x1994310887d06e6 0x210c40686a30d36 0x60a399c2450f2a) (w 0x1624041853d0da6 0x19cc42e85f30556 0x1334203840b081a 0x1ccc27984f70992))) (q (q (w 0x4d42ba80ed01d2 0xcb41918c430e56 0x1d1c3b281630f86 0x210c3f888450f2a) (w 0xc2423c85e1101a 0x282c5ac879c82c7 0xc2422e87c118c6 0x12c33445758fde)) (q (w 0x3b4025c0e907d2 0x4d40c0818302d2 0x15d463682cb06b2 0x231c30a88b309ea) (w 0x198c23b847510de 0xdb44e3865b0cba 0x1d143b18993099e 0x20fc3c887ef10c6)))) (q (q (q (w 0xc2408f81631012 0x62c0d4819d0d8a 0x21bc4638a0e8317 0x238407789930cb6) (w 0x1f8c39c87570f66 0x2ac41ac45759062 0x173441445e19062 0x62e0c586c59062)) (q (w 0x1b4e25685550f79 0x10bc09f86130d09 0xa443694613817e 0xe1423347338dd2) (w 0x71417b43838706 0x18443208003057e 0x13405f8025027e 0x275456f838308ca))) (q (q (w 0x1eec077830b14c6 0x1994327868706e6 0xd2427986a30d32 0x1b4c5fb83748007) (w 0x1b42308ca970e66 0x1e40f5825d04ee 0x2f4322425d84f6 0x227410e40bd8392)) (q (w 0x22cc1fe84f48c83 0xbdc12e83750cc6 0x1341a4830b017a 0x71462e4645804a) (w 0x943228bd705e6 0x231c343838308ce 0xd24026861301de 0x15842c386fe8c8b))))) (q (q (q (q (w 0x9ec20380a30ae6 0x1b541ba84f50bc6 0x2754322865b0d32 0x17242cf861114c6) (w 0xc23984750b8a 0x2f2001c5cb0b9a 0x28c17b86ef010e 0xdcc27b825d0616)) (q (w 0x1994327869906ea 0x3bc56f868f0d0e 0x19043684087809a 0x21c23985c915aa) (w 0x275403c804d0c26 0xd2400184c714c6 0xe2e687bb0b96 0x10bc0008c470df9))) (q (q (w 0xee45f888e50d02 0x119427b84cb098e 0x3bc1c184f315be 0xf9c2b240019066) (w 0x178c27a824d0ae6 0x172c2e68000810f 0x214420b8c488003 0x17242aa88330dfa)) (q (w 0x974000847308ee 0xbdc1c18375038a 0x17dc344865b0d32 0x3bc2e6861b10de) (w 0xaf449381110006 0x2b5414088708003 0xd6c11d86d10dfa 0x17340ae80ef0002)))) (q (q (q (w 0x62e683590f76 0x16424f843b0981 0xba416281790b8a 0xe0f180d7058e) (w 0x14f42aa857916d5 0x13cc1b884730b92 0x24b434c82f309ea 0x186c30e886f0bee)) (q (w 0xb1603e86fc80b3 0x1eec077805914c5 0xa0460f8a6280b3 0x8ec36886fd0f76) (w 0x8d416280590222 0x42ef85dd06b6 0x249c22e85cd0006 0x2aba001c359057a))) (q (q (w 0xa21dc86f08e6 0x132e0c581970352 0x132a2b0c28b06ed 0x132e0cb8b2f0296) (w 0x159607789b113a9 0x15c08883a100e9 0xd641ad817904a6 0xcfc091814b00eb)) (q (w 0x6a40c584cb066e 0x14f460189088997 0x2b5c27b84730b92 0x21bc49688b70d32) (w 0x284403e8a630c3a 0x1d940d487050316 0x132e26587c3032e 0xcdc19f812300e9))))))) (q (q (q (q (q (q (w 0x6a40c5814b0996 0x29cc14c8b9280eb 0xc146348ac303ee 0x60403d80dd0da2) (w 0xb2c09a89270306 0x8944be8b928247 0x170c0908125060a 0x49619889270b8a)) (q (w 0x132e281897d0011 0x7441ad805702f1 0x2ed41cb80d90996 0x24a449382c1024a) (w 0x62c0a583590662 0x1ec438407580ea 0x4bc2d480c2824b 0x1e1c63041798b8a))) (q (q (w 0x1cfc3dd87ff1066 0x211a265c4730b9a 0x17dc2e687bb102e 0x14ec2b9c1810c36) (w 0x5e42c980dd006a 0x2e9436884cb0b8a 0x26fa308c03d057a 0x5e426586d1052e)) (q (w 0x4d408886110066 0x32c1698355124e 0x15ca019c03d0016 0xaf40bc8a6d01ba) (w 0xdd418584de8997 0x1c9c396866d129a 0x133c26385df0e76 0x1a6423284f30772)))) (q (q (q (w 0x21bc1c286890cb6 0x6044db85910c36 0xe1407787ba870b 0x11cc52083e10b9a) (w 0xcc59386d10996 0xd5415e8927026a 0xf400580cb05a6 0x227c2e688008067)) (q (w 0xce06582d30066 0xe162e685cb10a5 0x564019c033058e 0x62c0c480750382) (w 0x21440778bd28997 0x94436885670f76 0x26e43a045738476 0x21a308c36d0bba))) (q (q (w 0xdd42f1c5e30a1a 0x172429e85550c22 0x13cc239847708ea 0x24b432d86990706) (w 0x187443786d70d12 0x3bc4ea86190c36 0x1b4c1fb46118b9a 0x190613d82830f7a)) (q (w 0x15cc00486110f75 0x25122b9c5cd124e 0x133c39f46118752 0xe3c2e685730c8b) (w 0x166c0e9859f0b52 0x12dc0ab83850b3a 0x15ce09a835700c2 0x15cc25b8a550709))))) (q (q (q (q (w 0x1d40e0818b0996 0x24242e444cb8312 0x1a0627989ad08e6 0x14ec2de803502f1) (w 0x24220bcc5930a6a 0x17142e1847314a6 0x1b440f8884f02f2 0xd5417b81eb174a)) (q (w 0x5e601e8135057a 0x102423a83a9042d 0x13cc4d686810816 0x210c40685b3146a) (w 0x8ec14186d0842f 0x24243cb857d0a77 0x13c4173851914da 0xea448446d38a7a))) (q (q (w 0x1b4c4db8465081a 0x7fc3cb46d38b92 0x2d9442e85390b16 0x26dc232840d074a) (w 0x1b4c23985bd1482 0x166c280821706ae 0x249c52a81790b3a 0x1a9c34485f701de)) (q (w 0x1a6430e892d0c36 0x2c09a89d510de 0x55c0bcc8c31076 0x132c3e18159096e) (w 0x62403a81c10316 0xd5c29d874083ff 0x2e442d4827b0ace 0x166c4c98377071e)))) (q (q (q (w 0x21bc15e865b0b3a 0x85e47d89d50aca 0x60c0b4804b09e9 0x21bc30a88b30302) (w 0x11d432d865d0cc6 0x271c4c9801908ee 0x1cb43b584cf06da 0x12e3da87690f5a)) (q (w 0x56425b8157042e 0x264c4204217826a 0x12c4ea886f0cb6 0x4d410b815902ae) (w 0x217459a884e8097 0x954368828303e2 0xddc13d83570476 0xaf42fb865b17ae))) (q (q (w 0x27542b2861b10de 0xcfc02587c30f2e 0x62c0ff8309066e 0x62403a81c1026a) (w 0x27620ffc1891776 0x29542e2842d08e6 0x9744e542178b56 0x11cc27988f50d46)) (q (w 0xaf417485c504bb 0x22458386d08997 0x18741b889728a77 0x11d428780868b17) (w 0x13d4279840b0812 0x1b5c32d869906ea 0x178a043c61910de 0xfa423b84750a1e)))))) (q (q (q (q (q (w 0x5a41c1837509e6 0x1b5c344865b0d32 0x186430d886f0c2a 0xdb407789d5146a) (w 0x17142cf85e282d3 0x13cc239847708ea 0x196c34c838306ea 0x186c43786d70d12)) (q (w 0x227451843e98c32 0x130429d811106b6 0x249c2e285c90b2a 0x298c12e807906b2) (w 0x1734524836d07d2 0x3bc10b8359057a 0x133c524425d870a 0x1d40ff825d0a1f))) (q (q (w 0xfa40c245e38316 0x178e2f18a908cbb 0x231c32d89931491 0x1b4e15e80ef05e6) (w 0xc2436ac3591522 0x178e0ff80750bc6 0x1722392c4eb0e49 0x67459747278aae)) (q (w 0x178e2f18075186a 0x2b92392c4cf0e49 0x162c53147338a76 0x162e07780891322) (w 0x1e5c461829d1645 0x162c3d3823b047e 0x8d42e88861059e 0x1cee15e835b10ae)))) (q (q (q (w 0x1a044d681f10525 0x21bc2fb869905ee 0x298c438863f0c36 0x210c122853b0c46) (w 0x230a149c0ef0f2a 0x174443082cf1646 0x18fe11f829d10ae 0x21bc2aa86991399)) (q (w 0x2245e98a6310ba 0x1e5c1ad863f0da2 0x2534187830b0526 0x3bc1ac82bd0e76) (w 0x10ec53142938142 0x3bc17484cb0b8a 0xa4c10b883a8877 0x102c46e421781de))) (q (q (w 0x21c2149c3a708ee 0x18fc368808909be 0x754122879706b6 0x1cec4a6830f0616) (w 0x1e544218359057a 0xb1c41d43a781de 0xa4c33683a706b2 0x203410b84c9099a)) (q (w 0xe9e07787471086 0xd643cb82bd0e65 0xe9c1848337067e 0x178c3e1817d0382) (w 0x7fe0c5807503fe 0x178c0ff84eb0ec9 0x74401e896483ff 0x17145da839708b6))))) (q (q (q (q (w 0x9921cbc3311252 0x1a8222dc1eb00a2 0xfa2265c743175a 0x3ec3378181099e) (w 0xdb4632830301ba 0x4d40c481590996 0x172c2e683311252 0x132e2e685cb18ce)) (q (w 0x230a2f1c2ab0acd 0x24a418180fb02b2 0x132c5c784cb0662 0x1d40ff84cb0e56) (w 0x222453140758316 0x62e207807d09ea 0x7fe572853b0fc9 0x301203ac07518a5))) (q (q (w 0xa04092453b8bee 0x1d603a86c4824b 0x7c41d486290395 0x266418588271526) (w 0x1a9c32d882b1326 0x186c437827b0506 0x208c0448a6310e2 0xdb43fb88250efa)) (q (w 0x186a0e5c82d01de 0x1e4531453b8a76 0x17a405f84628c53 0xc7c2e2865108e6) (w 0x9dc5bc82d705d2 0x7ac0e282130046 0xbcc1c18079009a 0x3bc53189d505ee)))) (q (q (q (w 0x249c2d982bd06de 0x2ff42c985348047 0x1a0648485388c7f 0x1c0a350c47909e5) (w 0x2a34279872b88f2 0x1d145798a6a8e77 0x218c5088a6a8ec7 0x1d8e39d8763099e)) (q (w 0x1df6207840d0dfd 0x1df42a4840f0df5 0x13d42798473148e 0xbdc0f886450f3b) (w 0x186c43785f70d32 0x2b543dd80ef14c6 0x155408847ad857a 0x1df42398c0d148e))) (q (q (w 0x1eea404c4f509e6 0x188432786870046 0x2022011c6a30d32 0x1b445a380230c8a) (w 0x2b2408c85cd0f5a 0x2422011c33d0b66 0xec29c81f3050a 0x84c42783a50756)) (q (w 0xbdc56b840303d6 0x17dc30288b70d32 0x187443786030c62 0x132426686730c36) (w 0x62c1498a6315ca 0x1c1450880ef00fa 0x203442187470f86 0x8e08c82bd0046)))))))) (q (q (q (q (q (q (q (w 0x7c4523853d1681 0x1a64279879d08e6 0x298c30d886f0d4e 0x1df21d5cad50f76) (w 0x180e19e84f51206 0x18163dd82c514c5 0x1b4430186a30c42 0x1c121d5c5cd0756)) (q (w 0xeac301c7c30316 0x93414785f48757 0x1e5c4dc857d05ae 0x291c53b853d1212) (w 0x2b5c27b884f08e6 0x21bc49688b70d32 0xa4c53186730c3a 0x132426680ef00fa))) (q (q (w 0x1d1c3e187051422 0x143c40688430f2a 0x6ac01188ed0756 0x2eec19e819f0366) (w 0x17343024023833e 0x1f0c61c8704849b 0x1d8c3518621049a 0x6cc0d580231776)) (q (w 0x15545c94023833e 0x313c1bc424d9706 0xeae599800e851f 0xa3c06e8bb91095) (w 0x48c287c18515ae 0x1a8c34c86210cee 0x103c03e84cf09ea 0x249c2e587430e02)))) (q (q (q (w 0x2ee442741238596 0x61456b828f01ba 0xb2c091883a8c0b 0x8c19481b30356) (w 0x172c34a412380ea 0xeac34ac8c30c8b 0x291c50188df044a 0xc04476812101f6)) (q (w 0x24a449381230606 0x48e03a80230652 0x2d1c4918b7915ed 0xeae03c807b0da2) (w 0x188433b81350a1d 0x1f43518699134a 0x20f43b18479081e 0xb2c2e5885f0e02))) (q (q (w 0x19dc09a86048a1f 0x1a8c34c89a50c42 0xeac23c87631422 0x143c422870510c6) (w 0x8fc5b443ab8582 0x1b441ae8923172e 0x60403c8ad5026a 0x1d8c3518621030a)) (q (w 0xc0c06e88ed0602 0x48c1d5830301f6 0x24a40cf81b30356 0x48e03a80230652) (w 0xd641ab80fb1515 0x48c3a989190606 0x8c1948929033e 0x152431f407580ea))))) (q (q (q (q (w 0x1d603a86c48247 0x1eea287cab11061 0x18ec2e685fb14c6 0x1b4403d828104c2) (w 0x162302c2350476 0xaf408880010bba 0x1662e682c5124e 0x164163818b0f7d)) (q (w 0x16626286050b96 0x164162c5cd0df9 0x1314629860300b3 0x1d40e0816b06b6) (w 0x1d4262818a8bbb 0xc4c447418b9522 0x1f0c43180ef08f2 0x17740c586038fe2))) (q (q (w 0x2b4c03a84c5057a 0x7e435a418b8bba 0x4441ad829d047e 0xdb432e8079160e) (w 0x249c16382cf1492 0x173442980ef0b9a 0x22432e45dd8b96 0x17342628a4906da)) (q (w 0x13142ee86d101de 0x17762e687e90966 0x62c0d485cd0f76 0x85c3e1460580ea) (w 0x12cc26286050fe2 0x1b4210bc0750316 0x314c1a48c590b42 0x6a410b86031866)))) (q (q (q (w 0xaf403a84c50316 0x12cc1ac418b9776 0x1d4275818b042f 0x9542c387a28317) (w 0x28c37c81110476 0x13d41bb840704f6 0x193446388b30cb6 0xaf40778ae505e6)) (q (w 0x314c0b5835b1876 0x1d427584c50382 0x62c19f83370612 0xaf436981fe8147) (w 0x1ccc3cb41ff9522 0x6a425981ff0f86 0xc2403a82bd0146 0x85c0c5833f066e))) (q (q (w 0x1ec39540a380ea 0x9dc45986d109e6 0x2b9417980790c9a 0x2a241bb41ff81de) (w 0x1a8c3688665163e 0x1ba446d84f3128e 0x11740d481ff0f56 0xc2403a84eb098a)) (q (w 0x89c58082bd1266 0x28c1728343045e 0x58c61941ff8316 0x47c27581ff0382) (w 0x85c5dd80a30316 0x2ed2051c07509d6 0x312c3f4418b88b2 0x1a8c37385cd00f6)))))) (q (q (q (q (q (w 0x1b4441d81ff89e6 0x8945c982510476 0x170c2398121060a 0x16cc1988ac90b8a) (w 0xb2416584eb098a 0xd6c0d480a30316 0x1c0a0b5c07502d6 0x1b440ff847908be)) (q (w 0x1e120ffc2510476 0x5c352822f88f2 0x1cea0a3c635028e 0x1ec140825f0d46) (w 0x2cb2172c4790e06 0x6a405184eb0f0a 0x11e417287ee8687 0x51c36884c50686))) (q (q (w 0x1d427580a30352 0x1c141178862828f 0x28c2758147045f 0xb2c63641478352) (w 0x13cc58b889085cb 0x13141728479056a 0x1d40d482c109d6 0x51c196811f0612)) (q (w 0x28c164816b0596 0xad443142e5987e 0xcb417287f10e0a 0x6a40b58147023e) (w 0x28c16082c909d6 0x28c26587ec828f 0x51c05182cb1076 0x28c39e873082d7)))) (q (q (q (w 0x5ac27581470382 0xad663688628353 0x6a408f82e582c6 0x51c0e080a30596) (w 0x1d410b816b09d6 0x13ac48c80a2828f 0x28e03a8217028e 0x9341828bb907e5)) (q (w 0x170c4938121094e 0x24620a3c3290b8a 0x13ac0c581470756 0x6ac259828f0366) (w 0x28c011832900ea 0x1b1403a84b306b2 0xc44072894c8047 0x8ec14b827480eb))) (q (q (w 0x51e04482648147 0x1c8c0b5c5cd0e35 0x24fc542870c8317 0x24fc4ae87108353) (w 0x1c540728708842f 0x9462d424d88ba 0x118c23280bf009a 0x18843438989030a)) (q (w 0x9607186a30d32 0x9da05fc0e316b5 0xf1a1a1c29d03ee 0x7521d5c1e9001e) (w 0xc2449743c786d2 0x117e140866504be 0x2162265c6c706ad 0x180e42885a18ba2))))) (q (q (q (q (w 0x13d2302c83d179d 0xc4c374463f91e6 0xa0c4d4465d8e06 0x15f44b884f68d4b) (w 0x1984331892d1166 0x1b1e141840d06ea 0xc02380c2cb0c05 0x24007870d839a)) (q (w 0x1cae1658bde8e23 0x1cc60e9898b0d29 0x26b2399c5e50045 0x208234fc40d0d3e) (w 0x1d4e274873d984a 0xa0c34f47338e66 0x1e1659d85868d3f 0x1e7614185671035))) (q (q (w 0x1b443be88670c7d 0x206c3c687848c7f 0x13d44d68135080e 0x198c43788b30306) (w 0x133c04489930cb6 0x1f8441087550e6e 0x21723c2c1e30bca 0x22623d6c74106da)) (q (w 0xd723f6c9ad116a 0x98a404c1110756 0x17f4310892f05de 0x121a177c2810cca) (w 0xf8c26384878776 0x100420184f509ee 0x103c177867f0d46 0x1dec2d58c2287c7)))) (q (q (q (w 0x14f434f881b0aaa 0x131e26785c90b8a 0x60c2e680510471 0x17f431081f104ca) (w 0x2a4c351841f0c66 0xc2c13d828304fa 0x11cc4e38a8309e6 0x133c3bc8813098e)) (q (w 0x304a20fc0891042 0x1d5439b841f066e 0xd2427487e10f62 0xd6c310828c883f) (w 0x18fc27a82350d46 0x1024334428d8efa 0x13d409b813901d6 0x21bc4598183030a))) (q (q (w 0x196c33184810906 0x2244c984cf138e 0x1d5440f863d0e6e 0x1de43f087b11042) (w 0x2a1a075c7f31026 0x196a240c40f05de 0xd6a241c3770bfe 0x132433944c78482)) (q (w 0x131427a45ff899a 0x20742e888188c7b 0x202e07781248fc3 0x1ecc37a87cd06c6) (w 0xa4c62448179062 0x1f7440ec0ef081e 0x1db43e387cf0dd6 0xd3409248238f52))))))) (q (q (q (q (q (q (w 0x173c24b8705185e 0x2b540778a630c3a 0x173c3e1412582fa 0x2b544118125104b) (w 0x4965b1817d102e 0x2b5a40bc34d04c1 0x281a33ec1f10cfa 0x173443783e90cb6)) (q (w 0x224267836d030a 0x1d3c3ee872f01de 0x175442b48238f52 0x208c420c5cf105b) (w 0x214e42087cc9047 0x2b7c16dc0c105b5 0x9fc43e86890b72 0x21e4572861b04fa))) (q (q (w 0x22423c831314c6 0x1fa2447c0ef0fb6 0x1f523e2c7c50baa 0x1cce39987dd0b9a) (w 0x13dc279840b0bfd 0x22462fd88b30e6a 0xd941b482130ca5 0x198c1ba837704c6)) (q (w 0x173c382489d8c76 0x23961b08c28916b 0x23ce2aa8ab30f2d 0x303a399c8410e65) (w 0xdd443a865b06a6 0x240e3108c5486a7 0x1a8a445c88b09e5 0x205a481c4f31206)))) (q (q (q (w 0x60a40bc61d092e 0x22440b8923869e 0x205c0448352902f 0x205e2ea885486a7) (w 0xddc0f583090609 0x125c32d893384c6 0x172249bc61d10de 0x1ed4329493f8a92)) (q (w 0x1ec14086908ca7 0xe3c1c485328d23 0x13c453f85c88a67 0xfe452044f188e6) (w 0x28640ba81710b8a 0x2aa4a2c0d7066e 0x177c61e495d80e2 0x9742ee835892cb))) (q (q (w 0xc241858169026a 0x172c26785b30bca 0x8f41ad425d8b9a 0x17765c989d0847b) (w 0x1eb24b8c06f02ed 0x21524b9c3731132 0x25f62f288190102 0x4c409584570185)) (q (w 0x1bc12880a88187 0x140c5b3800906b6 0x82222bca4f007a 0x136451d828d1766) (w 0x94c1288177098a 0x2c4a2800906b6 0x826493814b0bca 0x1964458881d1185))))) (q (q (q (q (w 0x5c3b583810386 0xe0607787c28387 0x179443388710002 0x6368808902fa) (w 0x28ec43880030701 0x17241fb84a704f6 0x5f42f280010aaa 0x249c0a586d10112)) (q (w 0x164001400183ba 0xaf411a858b0f86 0x1794000835906b6 0x1b44044820902fa) (w 0x249c0a5800b128a 0x121c27b40038e66 0xf8c41043818806 0x1fcc40986f30f62))) (q (q (w 0x94c0b843e38112 0x3540c6848786b6 0x1b440a580890386 0x5dc02c87c2894f) (w 0xaf411a80570b16 0x3c000835906b6 0x129c0088945047a 0x16cc49383e30006)) (q (w 0x1b4439981190bca 0xa32000c17d0296 0x5dc2628a3b143a 0x1e341ad825304a2) (w 0xe0a585e503ca 0x1663e0880b0e05 0x3112146c31315c9 0x1ba43828a630626)))) (q (q (q (w 0x129e0be8479128e 0x218c02c85df0901 0x22425387c10e06 0x1b4400080598e7a) (w 0x3bc5f086f88003 0xc2568009094f 0x63232cc6d10016 0x70c00a80d50006)) (q (w 0x6360a586d10112 0x8f425684a7001d 0xcfc1f18659031a 0x1b4404481190b66) (w 0x1640a589350612 0x636887330002 0x94451d8bb30165 0x24037835b02ee))) (q (q (w 0x249c0a5800b007a 0x6362e686b480b3 0x8f406a81c39186 0x16440483e3890e) (w 0x10ea253c9270296 0x8d4262876b0b16 0x2c0088015057a 0x25141ac835b02ea)) (q (w 0x10ee49385e501ae 0x8cc2a885551091 0x992119c1eb03e2 0x9ec141823312de) (w 0x18742fb84971882 0x8ce0778a630c36 0x194a320c5e50c81 0x120c43a82dd06d6)))))) (q (q (q (q (q (w 0x19663b4835b046a 0x21bc0c1805118b5 0x19623b5c0e90cb6 0x19063e185b30c82) (w 0x21c41ba80ed0ed5 0x8cc320465990ea 0x129c0ee820f0082 0x52c04481190876)) (q (w 0x8f406a81d88467 0x25143bd8059090e 0x166493814b0fea 0x9ec141899d1035) (w 0x131a21dc1dd0bca 0x35445844a7800a 0x374073812b0092 0x18ec2f685fb030a))) (q (q (w 0xc2c43a826106d6 0x1fcc1ad8483046a 0x10ec25387791026 0x1640ee820f0082) (w 0x22411987b11042 0x1ef202cc14b0da2 0x944141856715ca 0xd6c24180d9057a)) (q (w 0x17940f2848706b2 0x172c2cc883c8467 0x2428b8ae5057a 0x8cc5c884ad0f2e) (w 0x12b2119c0890016 0x22411983e3141a 0x364128879c8467 0x1dec243835b0906)))) (q (q (q (w 0xcfc11988150fea 0x179402c8309126a 0x1660a586d10112 0xdc42ef85d90d95) (w 0x316c02984048467 0x60c0c281f50172 0x17f4310867704ca 0x18b427986a30d32)) (q (w 0x22426f8a9317e2 0xc5c2d1887e83eb 0x17345f8808687c7 0x1e4443184df0b96) (w 0xdcc189830b107e 0x21bc344865b0706 0x298c14988710c36 0x2252043c08901de))) (q (q (w 0x13cc11c86a300a2 0x2a4c0fa8bf10c66 0x7d613e808909be 0x310415e837115c9) (w 0x21c30e849706b2 0x222a21dc08914c6 0x137c0fa8bf101da 0x10ec61d41f58112)) (q (w 0x16602c814b0da2 0x108c20e8a3b0b4d 0x120c141881b0b12 0x108e3fa814b0bca) (w 0x1ccc00080590e79 0x2e4c11e86948003 0x16cc564814b0412 0x16616583311252))))) (q (q (q (w 0x1bbc3718a27002d 0x61401d80b901da 0x181c2fd86010306 0xc7431d86510caa) (w 0x98433f86a305ba 0x22412f848310ea 0x25243d1403b85da 0x83c281803b04f6)) (q (w 0x17941ad823500b2 0x24a42d980890232 0x1b440a583311136 0x7541dd8bf08077) (w 0x83c20184f509ee 0x2e4c33f86a306ce 0x103c22f869106d6 0x1fd437988210006))) (q (w 0xec3f988130ef2 0x226c2d98ac90112 0xee19886d10296 0xe5c04f81290151) (w 0x1bc243823d04a2 0x2b2422b835b1726 0x2cc3310b66 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2497987029667466841896397735283457711952896031),(1,2486797180658160268818169594832223219369631758),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,56831271426894235268499945912483201058),(17,71939351412820989820739671),(18,7159908493832525694645148326264857),(25,12505445732591994470804805225544629561879079495313922783191071),(27,616566986126441793164238241960),(29,186344292805553554870362305976324481554126533781102623),(31,62870636635062723996123271),(37,12505445759530666681646370481502076382002734341311416194498591),(39,103375628089503363965288518),(44,2776697338837240828844786230237461772422553745),(58,3210026235790281293849),(64,22655929421869406789148175067680015375816213585985),(67,614047579146700506897733509151),(76,648596970684858415),(77,95668115996815),(78,963870386419859607),(81,8781492448434943303822),(83,3200293065054567012813739536248985118822244366),(87,4868293345967603203088656224075916),(88,62871263855890825760325768),(93,931039717331005828323848421448),(94,282270278373146871828672757766),(95,1288077325338140697),(97,55617192357313042611093640),(100,116009685147786),(109,455616342022563348727372857480),(115,117570471175457090184601610),(117,5030567478077583075896115348553775),(120,6899802946929194852494),(131,968376735967305887),(136,1026919683100868776),(138,837768498281513018),(145,616567590700063592867387826342),(146,4543789647590090667753762833424415),(163,1360112928808026143),(167,10738720915),(173,878304192523100218),(177,22655929428675552628630182887703209831187572596823),(180,11419319741545964440368408191282558592987844288538),(181,10201571352),(188,102444611582385453513440924378629738678410551238342930222530617375),(197,1245208),(198,80273610948733),(202,8191142586083341156487),(212,1116992773347090489),(218,68917073752787108832157841),(225,9799024774),(229,1526533195773592784210487912417602591702294879544986034205),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(244,107214464712872),(249,10847144907794660253702),(250,421292777567273821188355283014515236603126308426046092165906574860316),(252,8781442908838773768327),(255,6847334526176108854036326382659191748401524877873058695689358656345219103),(261,9187564044322335940742),(262,1035927981128999046),(267,1116998270905163831),(270,98967590600810),(276,106114617442449),(279,185597374225378483691135944125335044287772833193140311),(281,37783396411920546150195249),(283,11142315338119512449038),(284,10994736881380184383498),(286,102815948292235),(288,95669055742090),(289,1071958978312134825),(294,6715326495140123959319),(295,824254950418882710),(302,186344292560238546887657696081507527517751299979599901),(303,1072112598092432306224916324366),(324,123616834470152191827386402),(326,36573216069575573701386254),(327,869297544769151130),(329,53332153016342),(346,16644980856),(347,71937986182620551457398957),(351,11289920815357093109778),(354,9664700432),(360,837769598330101906),(361,1089971177462849682),(362,8929061902373466046630),(365,4316911943906366947368),(370,22655974092778736011458177382819602942813782417495),(371,1884387),(375,130868618297737010512797710),(376,55012581810496695578968118),(417,8781474434036165386382),(418,9150454355355659141272),(421,2250768520160596975638),(424,1445687919401754646),(425,292766414593712159),(432,85766269542459),(448,3925385792124044464617939370959963093668659214),(449,188022327369750),(450,1982589),(451,125903880405126),(453,1026942225639629000),(457,14794739153262386675778),(459,616559428458285107590938632330),(467,22747273274202587673900939225199267287788388016159),(469,1026919682631098536),(470,100957333674372041076719688),(473,126458200129735),(474,8781690634858845749391),(475,8818512056613516525702),(483,1000285777286429105597358293021),(486,1094500068206264470),(487,1094502817858248858),(488,133605092892873),(495,13691871370),(497,4612231002365173923893),(500,390685533178879045684340185918411769348118),(502,73449364818067722708861100),(505,1080992019110232231),(506,1013431976446238880),(507,1085498367650693292),(514,12322888959833321889823),(524,616567590700032066023480500418),(525,8412728724089973784721),(527,2776746340993621218326634007150819798489415727),(529,11651698623698909801969781833987320966550742301722891331559438),(535,1522279351851835410),(545,931043344219167655751412285492),(550,133605831155925),(551,599230082293228958457462407307),(552,1117026313418735794),(555,37886791146083233957060343202818695303),(557,11142585547498675355659),(559,1072112598055007392770637832206),(576,240188175313539363203799195662),(577,56519680395941466725408782),(579,6899861494274374975636),(580,8412728726839155589314),(581,9187505488733838868674),(582,8412692696941886718105),(587,3481903),(597,1117015867454570648),(598,819754099772031030),(613,102816284000428),(622,8412728729037172129949),(623,122105197422654854925770786),(632,911199131335221672207444549680),(641,100616656593031),(642,134706416484532),(643,1982691),(644,16040878255),(647,123157584699488),(654,436899746759131150),(655,1612380482799722566),(656,616563056637872157412197679264),(665,130857454854339),(669,1292624905967648790),(673,13282160193960348811304),(674,13282196222757367775272),(675,360328654200455182),(677,8892402627246401388689),(684,1080992019110232232),(685,614091106047893552814687125672),(688,1441187618644893713),(689,13577366650333239574576),(690,3209985700644520189978),(691,5050916750347700426093199841665169),(692,601696894284332867983982583872),(697,12505445759530666703949839933256276198803436831523021513039903),(698,5030592236878553359029844954579031),(706,132507124932784),(709,215421214130975408019552419871),(712,3247018815222519644182),(720,133057014005867),(722,19083155613149738475282599925326104287671187353715767102529570),(726,75264672202539662455619765),(727,136355885252793),(728,136355885252788),(731,1121523314298642585),(739,1121530463204868153),(750,569521333742904006832356163752),(752,1008909133150371936),(753,616566986126428274669580034193),(756,14351864145614343323654),(757,4464580488031405129753),(758,14315123789751604543522),(759,122059885224090),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(763,3449143),(764,4169432579004432842800),(765,3514655),(766,3547439),(767,123314123386407213708361757),(769,16242311280),(770,1089970077414260850),(771,3514641),(772,3449113),(773,3514649),(774,3547417),(775,3186971),(776,13208332681419566800943),(777,34457485285851971472023562),(778,3416349),(779,7160153635281072251067179607392270),(783,1121530462063755417),(784,3547423),(785,14499591230488700059682),(786,14794739135668052885538),(787,14499591248083033849922),(788,1288108114348269599),(789,1004405532986228875),(792,3350823),(794,828762948495417479),(795,1400645325454360590),(796,2398346971951317434382),(798,193528878342224),(799,594269253716439543481719144462),(802,1089951383434608765),(803,2892087),(804,132504104575136),(807,3547447),(809,3691695670703217920504174458716184),(811,3350841),(812,118429231137957005414474126515137293811726),(814,9150404794861318774800),(818,3547457),(819,307039356319737415769300418588),(820,2028448957264014187361744988487686),(821,3318109),(822,14942313105852063088706),(823,711649014735487006),(824,1035908187906162790),(825,15052993570294320398402),(827,3383631),(829,508945242880426001),(830,31133049948863736691679246),(832,616566079173674013383478607974),(835,3383639),(836,3449175),(838,3514711),(840,55617339503370884014661649),(841,1949911),(842,133050705985670),(843,1080944184179867760),(847,4169432588352093691951),(848,1585333595798208599),(850,13577312604388260847663),(851,3449191),(852,3481959),(856,2434149150677748454006948261855266),(857,2271889873848535090615370251567138),(858,80273610948714),(860,1116999922856960055),(861,999917328870269063),(862,1099011914909311159),(865,3579060207452397232153),(866,1835104),(867,75262421181789879809835055),(869,4464634536726975152184),(870,14161502355),(872,1425454),(873,443229686783208976284555599903),(874,3793261253210951372841226166796319),(875,3416445),(876,1950089428668399638),(877,436897547735875598),(882,133605831188693),(883,178113115283034959754378256182231495408570231616634896),(888,16175128798),(896,1080966727188504688),(901,684627416971264024),(902,58639691477385238230941830),(904,4624869765985163605556354891448466),(905,123709823795354),(906,963870386016215063),(908,810742502202212376),(912,1117015867252736089),(914,8227950487142316875806),(915,1121515067961442473),(916,1085498367650955468),(917,1008909133150576736),(920,7748474784703442927750),(921,123160268906649),(922,1012721393541574235948121825294),(925,12987624799770459734103),(926,1753174),(932,123617277192009961460531234),(933,91280762353413128888647710),(937,1826902),(940,810742502202261534),(944,1099011912292032595),(945,12987624806370683658327),(947,783706608773414958),(951,837749804301860922),(952,864771402066083904),(953,9187573055923462799573),(954,37783101295536166142435376),(955,9150679551831715512498),(957,963869287847886934),(958,131951059804241),(959,1008886590141939808),(960,508947441903681553),(961,1094475876803010707),(962,2486824403247513941414832966778480727157047343),(964,828762948696940713),(965,133603213631642),(966,130304678666394),(967,1121529912979284173),(969,3247018815222519644185),(971,98967590600828),(973,67103315912804819283296390),(975,1121523865061171383),(976,8523395679382683443335),(978,1116994424628682904),(982,1080949679992610877),(987,869287647553724561),(994,12886425664),(996,2028448957264014187371642338213922),(1008,16242098262),(1010,864790096045736000),(1014,4169401060404111015983),(1020,1071953480082833423),(1021,1540347081171591238),(1026,1015923),(1027,133605830877331),(1035,16643981371),(1041,5050780560015834763232921734619183),(1042,12214296630),(1046,1015867),(1053,1982588),(1056,59),(1065,15033909344),(1074,133605160050886),(1075,8855301942176215605295),(1076,1504313883556061254),(1077,8412728728487013384346),(1078,11142049619144025038865),(1079,3383583),(1080,2398346971950243561486),(1081,176473696845846),(1082,2398346971951317467150),(1083,9150666047626010296409),(1084,2398328957551734079502),(1085,12550815771),(1086,3449209),(1087,4464634531777360658488),(1088,3383599),(1089,36574175471427284195803161),(1090,4464634536726706651192),(1091,13872496542763753201752),(1092,2892063),(1094,1008927826727501980),(1095,5030498124719889578490629049409567),(1096,71281879755113446050935068599582433294),(1097,254561786412834740621263955872383382986766),(1099,12550619179),(1100,1441214007528063023),(1101,56524071293059637711331359),(1102,582583352616985332079934690775999503859726),(1103,8965991420966902775942),(1104,968374535870169230),(1105,837771247731761298),(1106,166578092195854),(1107,1364693503376089102),(1108,1288059732078305294),(1109,133605092835482),(1110,8302034753247350628505),(1111,8191322730618527359118),(1112,963850593868234838),(1113,3514721),(1114,9664159760),(1115,3481935),(1116,1085473625417785504),(1117,596756016009306069164849627289),(1118,255041945181136770822800809998),(1119,157786428899408),(1120,86322065752122),(1121,80273610948732),(1122,14899970243),(1123,3383607),(1124,2398328961401300058134),(1125,1544765462205054998),(1126,2810143),(1127,3247018808625449877526),(1128,3088727),(1129,2547999),(1130,1292563332980850710),(1131,7896026205551691227270),(1132,1040432131183337622),(1133,9150593984536427307062),(1134,3579064714900986707990),(1135,9187573042176412975271),(1136,9150593972441799458873),(1137,869293696008290350),(1138,455617248568944227859594338335),(1139,8191142586633432547467),(1140,87971601784979),(1141,8191196629828960985235),(1142,869297544769192109),(1143,16309330098),(1144,12550815883),(1145,41377150591096721250920895438914945148),(1146,3579082729848245289008),(1147,999901932284985486),(1148,999917878961684627),(1149,16309330130),(1150,8191142586083341156491),(1151,8191196638075298168971),(1152,122060220686486),(1153,67294134908150487084358572827996299278),(1154,111230030526305587991805976),(1155,544988887064846350),(1156,1121524408642306150),(1157,2744607),(1158,136902151151776),(1159,123708011643033),(1160,123708011634841),(1161,3247018808625449869326),(1162,1044962119425318983),(1163,1040432130981970062),(1164,100617327722526),(1165,85769021038653),(1166,130857387450534),(1167,8781492448984833335435),(1168,216198623187427350),(1169,1288063032492285966),(1170,102816619602090),(1171,16711983288),(1172,842274297670213779),(1173,134702725243050),(1174,3481969),(1175,1441187618644942865),(1176,6494024117452704669832),(1177,792372905794208187097280798734),(1178,102816753819802),(1179,86747179741256302436147214),(1180,7121280982050149761170),(1181,16616688737389691836617105506075492358),(1182,1116998267818156087),(1183,1121528813870317752),(1184,999920077649698975),(1185,13872496542762075086873),(1189,34154552728568326877552662),(1190,2398346976349900914710),(1191,1094496770007195795),(1192,1071952929991499918),(1193,132504104657065),(1194,14899765402),(1195,1693488158186602552),(1196,1013416029702013078),(1197,16644989123),(1198,62871706505693199774892168),(1199,12953452601),(1200,8412728729038313152706),(1201,999917328870465671),(1202,4612231005115496538168),(1203,9187505493132019597506),(1204,1116998273120706712),(1205,1026944424931295426),(1206,13872496542762007986201),(1208,8117346603139205382289),(1209,11806997156850951454767),(1210,119311374540934),(1211,1094477526070509718),(1212,1094477526070542490),(1213,1121520017039089872),(1214,22655762203031411917778694157479332794824305418305),(1215,1094496769738989718),(1216,12618009843415447429145),(1217,601707776203341080061535600794),(1218,1585320401323089945),(1219,136905573990569),(1220,1288077324264357913),(1221,1094498968359362743),(1222,8302034753246612430993),(1223,122060556353740),(1224,2066283061724846407694),(1225,1441220604597829661),(1226,12550815903),(1227,9187564047074940551344),(1228,41377150591096116714399758262404849809),(1229,106115221397657),(1231,7626978365444732941555844298317849),(1232,157786428866640),(1233,3579064711049407315982),(1234,436897544447148049),(1235,3579060201952221806617),(1237,87971601817742),(1238,193521630584924),(1239,1950157048700657686),(1241,2066283061724846440470),(1242,3247018815222519611406),(1243,3579064711049407315990),(1245,3247018808627060531226),(1246,193522167455817),(1247,71938244446040934288015515),(1249,8302034751047790174353),(1250,69521425955105635693035714),(1252,999917878962176135),(1255,999886538719502471),(1256,8486331036855090659496),(1257,1540287703315832914),(1258,1288077325875011610),(1259,2515308503280075497729613917339700),(1260,3579082729849721864214),(1261,869295345343209638),(1262,9187550532427432263849),(1263,1121529913046130869),(1264,71939646596776410226499778),(1265,1121530463808970968),(1266,1121523865061335251),(1267,1121528814205984976),(1268,616567288431679170616388649127),(1269,1117026313418997970),(1270,710650429112027053534472577049),(1271,4464634540575601393744),(1272,436897547735842830),(1273,999918428583772362),(1274,999914579554689163),(1275,75263934179643328942039193),(1276,11437373169657520209951),(1277,106115020071065),(1278,157232243359761),(1279,8191327264458147258515),(1280,101167352135815),(1281,1121530462130938039),(1282,123709823844512),(1284,122060556353611),(1288,79173159493713),(1289,106115154313369),(1290,106114684526737),(1291,972895731106177177),(1293,132504104468625),(1294,1085498367919333552),(1295,8892402627796627103889),(1296,183624683593798),(1297,1085473625417711761),(1298,4464548965583463874585),(1300,999901932352168086),(1302,26296534923594534450774047),(1303,111612980838539),(1305,12550815901),(1306,3579082725447916797974),(1307,596756016009306079611418329248),(1308,1094477526137757862),(1309,1026942224498704541),(1310,136902151168176),(1311,71939646596776410427867330),(1312,9187505488733100589209),(1313,1121502421899804825),(1314,9187568538578664751284),(1315,1121523865061171353),(1317,968376736504135827),(1318,1121529912375042229),(1319,102816619602074),(1320,73146875104243433854066857),(1322,1121529911972421813),(1323,12550750367),(1324,87971601793166),(1325,73450729886136926427529384),(1326,1121530462131069129),(1327,157240296464398),(1328,1860043276859138130),(1329,1288077325875011598),(1330,136902151168160),(1331,136902150955161),(1332,1121529913046376658),(1333,1585333595798167632),(1334,1121523315305160857),(1335,8965991420965225054342),(1336,8191178615430451511443),(1337,616567288431679170616388640935),(1338,2066283061724846432270),(1339,1121523315305357481),(1340,1121529363692978356),(1341,9187568547375093317812),(1342,1914091971019546672),(1344,102816082509963),(1345,4612122915974116933661),(1351,41209861138021404455827946038933250065),(1352,12214837302),(1354,106115020095641),(1355,819734303528853558),(1356,39548326135855062706939875979457732655),(1357,8781442908838572466311),(1358,87421443268750),(1359,8892402596457726746766),(1360,122059884806282),(1361,133603213615274),(1362,106114483224721),(1363,133603213394067),(1364,73450582312183234219262006),(1365,1121529913046163637),(1366,12550750355),(1368,1008906933858443360),(1370,4827785482278861670450123736801302),(1371,8191228169869826711706),(1372,873796744135131270),(1373,8966135548799832473746),(1374,133605831139506),(1375,133605831139509),(1376,8966135551548611543186),(1377,1040432681274695830),(1378,39549157744366023161490262293113553030),(1379,69823878766432928203858114),(1380,15369437304),(1381,11031603344631304355874),(1382,132504104665261),(1383,1071983720074961031),(1384,963870386017198219),(1386,86871082655759),(1387,1504258906229702670),(1388,1657386792259026961),(1389,1008885488952279121),(1390,3800425643782212624398),(1391,12617969311018801094687),(1392,8855274911783164182555),(1393,1585335794821431325),(1394,3209985700644520189966),(1395,134156727894231),(1396,1504264404458881038),(1397,864777994169081871),(1398,8929034874177625145458),(1399,8412584591307564245127),(1400,564559297937638673671957897362),(1402,8191142586633432539271),(1404,8781523980229606236330),(1405,8781523980229606236333),(1406,824256600088977543),(1407,1117026313418776754),(1409,1035945574924869696),(1410,1071958427885191337),(1411,102816082665626),(1412,102816753819818),(1413,833262149740863630),(1414,193521630584920),(1415,9003105614084372316335),(1416,968374537145409671),(1417,9187505475537685807239),(1418,193520556769297),(1420,7195099482442733838508),(1421,16175194339),(1422,1121502421899878560),(1424,549710667370013839713662861458),(1425,8781442908838773792903),(1426,6494042137350181625991),(1428,1071953480082710663),(1429,1004399485672153223),(1432,616555801939071663091001532552),(1434,1121528814205984944),(1435,12483543070),(1436,596756016009306079611686912194),(1438,1121502422369714342),(1439,1103483076057931942),(1441,194066956673046),(1442,1008889886528970839),(1443,106115221545133),(1444,1071953480082833547),(1445,9187478466036227449016),(1446,8560298174177856389209),(1447,7158178969947227742342),(1448,15503966383),(1449,122059884806237),(1450,136902150979737),(1451,8412728714191080497306),(1453,157233317142550),(1454,157233317142554),(1455,1008925627905581208),(1456,106114214731921),(1457,14362820694),(1458,126452159406151),(1459,101167351849095),(1462,1117019159747502185),(1463,8781564506578871468171),(1464,106115221414045),(1465,1090001967278514374),(1466,9187523484988258820246),(1467,1117019159009247337),(1469,1116991675178483832),(1470,15503990959),(1471,6715326496793754263686),(1472,123709823729818),(1473,1121528811319910573),(1474,102816283811987),(1475,842273747780386990),(1476,9150679559526753444023),(1477,74962366757984531475931303),(1478,73450729886136926427553966),(1480,124806650757288),(1481,8412557571359201657000),(1482,564559297457987292910505246854),(1483,58337570707452373950128295),(1484,14027415690),(1485,106115221545129),(1486,136902151102633),(1487,1094496769738989703),(1488,999920077112828061),(1491,68915893003520062491336849),(1492,133603213631658),(1493,106114483314848),(1494,1094477526137757831),(1495,1094498966681591986),(1496,235852828254296),(1497,136903225057464),(1498,1103498469489172659),(1499,1040432681274720431),(1500,69823878640316744065187990),(1501,1294366),(1502,75264561540083570320007348),(1503,616567288468406001388272124073),(1504,1013416030842986649),(1505,122608969900166),(1506,133605092581515),(1507,102266662387880),(1508,1982650),(1509,16175194158),(1510,564555065922452710034360025104),(1512,9150620988537844391975),(1513,4169401060402902851606),(1514,96722330575285655590895663),(1515,11437373169657520111647),(1516,8191075032088930541703),(1517,1441214007528095791),(1518,1441187618913443865),(1519,16242180192),(1520,2398328957001978265617),(1521,1008928918520389655),(1522,16711983320),(1523,1094477526070567051),(1524,1099011913835569335),(1525,1076485117055426698),(1526,720662262377971805),(1527,1013416029702013070),(1529,8191228169869826711709),(1530,123315045737123898500644930),(1532,65288783485255803557019783),(1533,7895909093815544946774),(1534,1121530463808970936),(1535,1121530462734844057),(1536,7895909072372517560347),(1539,16175055023),(1540,1121529912375124149),(1541,13724936101522781741108),(1544,616566985941803192001534238888),(1546,914292848843767825),(1547,14757953769650516557876),(1549,7896026205551489368087),(1550,1121530462734917785),(1551,1292559484488859662),(1552,9150679559526484951190),(1553,133055269281878),(1555,71939609536631984769859759),(1556,55617339503370884081901599),(1557,10552366373101231136782),(1558,1360122824748253201),(1560,16643981419),(1561,2031736),(1563,136345952133207),(1565,1490998),(1569,68915671624575129729958038),(1570,86745039788356957804961848),(1574,3579064711049407283214),(1576,1585346241993908312),(1577,1572928),(1579,133050571661328),(1581,163425615864559321056148537350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12402984050ce1 0x2e406e813f1772 0x19440c181850c1e 0x18ec16e831d0bf6) (w 0x21d413084830cfe 0xbb4044834904be 0x155453d40499592 0xa0c4988697072e)) (q (w 0xd6c11a804904f6 0xb2c49485b30232 0x83c0ee83311136 0x2ecc51d40498082) (w 0x1a402e81770156 0xd6c02487f51162 0xec22b80590082 0xcc456489291136))) (q (q (w 0x574368817d0b66 0x1be201dc14b149e 0x2dec5c984791126 0x7fa024c14b149e) (w 0x8bc024825317da 0xd6c0be87330bca 0x1260a583590592 0xa04029cc570e09)) (q (w 0xb2c02483090906 0x2240a586d106b2 0x11e437340498da2 0x179413d82810e06) (w 0x1a8c2ef873a80b3 0x8bc02c825f1852 0x1794024832d1252 0x126368808902fa)))) (q (q (q (w 0x13d4348874917e9 0x1a8c107832d137a 0xc207845f0ef6 0x1fd4379881f1042) (w 0x1243f988130ef2 0x52c52786d10112 0xe39980010076 0x172c2ef86a110bd)) (q (w 0x22412f8c290d46 0x8f422b818c8093 0x20e202cc92903ca 0xa0c02c8b930b0a) (w 0xb2c2f2804904f6 0x8f446140599136 0x293c422879708ae 0x216202cc0591252))) (q (q (w 0x27c567855b0b96 0x8f409385070152 0x794037878d090e 0x2bb2034c17d0bca) (w 0x28ea034c0690b96 0x28742ad8177123a 0x1e5c42e806f0f1a 0x9ec1418069108a)) (q (w 0x120c16582c905f2 0x293c04485e506b2 0x1b440a580590612 0x9ec498864480b3) (w 0xb2c1ad883b0092 0xcb428189291136 0x52c36880590082 0x226c1658c228083))))) (q (q (q (q (w 0x108c1e98a3a8093 0x9440bb81270166 0x1dec1ad806f090e 0x20840248309065a) (w 0xc02088150fea 0x52c0008a4f0076 0x636880890e66 0x84c32984810dbd)) (q (w 0x71c123836d0bbe 0x9841ba826305ba 0xfa2001c0890906 0x1b7c07784cf06da) (w 0xa04001403b8dd2 0x125c2d985cd0076 0xe437865b0c3a 0x24bc05382dd06e9))) (q (q (w 0x20343ca88430502 0x196c04487051422 0x60c001803b90de 0x2272020c089026a) (w 0x133c14084f51166 0x1da439686e9152e 0x2240018a630f6a 0x59427a40038b66)) (q (w 0x1cb43748a97014a 0x18ec2c586071166 0x126044826110ea 0x8d402482810e09) (w 0x1b441ac835b057a 0x240098bcc8093 0xc020804880b3 0xea001c1190da2)))) (q (q (q (w 0xdcc49786df06da 0x4d40c1886f0cb6 0x2b9437440418112 0xd6424182bd0502) (w 0x22400183090082 0x13241c040038da2 0x120433f86a3099a 0x1ec439b840f05de)) (q (w 0xc3f988130de6 0x436880890232 0x133c0b440038b66 0x172c2e687430f7e) (w 0xcc2b982d714aa 0xce09a85b30bca 0x12dc2f281790f85 0x564019815702b2))) (q (q (w 0xce0018001096e 0x1b4c2e6825d0e7d 0xe9a020c3591522 0xcc02087c30bca) (w 0x2cd2019c0030002 0x7c41ab884f04aa 0x1e5c5728bd7057a 0x9ec02587ad0f86)) (q (w 0x196c1b983771132 0x60c30d886f0bee 0x1f0a020c5e5026a 0x2241ac82bd15ca) (w 0xcdc19f80410daa 0x1b4404480330612 0x1692019c0030002 0x13cc27a84450816)))))) (q (q (q (q (q (w 0x196c34c816706ea 0x186443786150dae 0x133c1b680890306 0x6140f788d48083) (w 0xd6407385f1057a 0x10409a81370272 0xc3c18581d50bda 0x107c41082450f0a)) (q (w 0x204c3bc87b10e6e 0x16cc00180330fe6 0x4368808902fa 0x21bc34c87628007) (w 0xdb443140338306 0x179454c80870e8a 0x1f02020c6d102fa 0x1b442f280411532))) (q (q (w 0x3ac001800102fa 0x4368817d0006 0xc1401580c28007 0x1a42020c0fb1402) (w 0x564398404986da 0x20ea025c929096e 0x21e1658069870a 0xcc4020804b1136)) (q (w 0xc00086d10e66 0x12e020804a814b 0x29e3a2899310c5 0x58c62280fb1185) (w 0x12c18480a708f2 0x5640be85e50ec6 0x21bc34c865b02ae 0x22439981350306)))) (q (q (q (w 0x185c382404b8da2 0x29e3b186a308be 0x29c0408c3112f9 0x29436880890bca) (w 0x2060be80010006 0x1d8c351845f00a5 0xd6416582fb05ca 0x1b4404485e50102)) (q (w 0x400180a50096 0x1f5a000c73d02fa 0x12e42e80038b9e 0x2e4400780370ce1) (w 0xde2f280090026 0x76c01e895d1661 0x10c2d685c480a7 0x45a040cb311482))) (q (q (w 0x29609880ab005a 0x96409883fb1481 0xf405580b3005a 0x177c2c0885c814f) (w 0x2a413d837509e2 0x11cc2e48131005a 0x29c20384f509ee 0x177c42e40a7807a)) (q (w 0x101c06c84f50ace 0xdcc13d80b302f6 0x29c184889906ee 0x1bc2f281d9007a) (w 0x5f4420815a814f 0xd342ef87dc8187 0x11cc130837509e6 0xb4059813104f6))))) (q (q (q (q (w 0x5f4057809f007a 0x235a057c6d10112 0x290409681330052 0xb9a073c07102da) (w 0x14142ce8b9114da 0x35c0bd40eb85a2 0xe7c23985c501d6 0x101c5d9842709ee)) (q (w 0x5140928733015e 0x187424b84b70966 0x60c43786990cb6 0x43688089026a) (w 0x154c2e440af8292 0x171208bca410746 0x2404f40eb81d6 0x4a405980ab0562))) (q (q (w 0x27e0bd80d901d6 0x76c01e802d0255 0x14e04f80d700a6 0xdc04fc5550b91) (w 0x107456b80811482 0x39c0578053080e 0x30c05388b7096e 0x24b4437865b0d32)) (q (w 0x22409a81830c3a 0x5240a284b30972 0x45b1812502fa 0x45201bc7330da2) (w 0xcfc1b9879706c6 0x29c01b8309066e 0x24b425c84b30e66 0x21bc34c865b0c3a)))) (q (q (q (w 0x30c04481350306 0x40928149028a 0x21043e840378da2 0x10c5d980a480a7) (w 0x5dc26d8a3b1482 0x5c2052c06f02fa 0x29603780a501aa 0x13643f685e30095)) (q (w 0x2941848971098a 0x29636880530bca 0x4400a8abb0d29 0x29e1c7800b071a) (w 0xa0c3cb87750229 0xe8c0258557081a 0x5d429e80d9022e 0x1c40408a410b92))) (q (q (w 0x14f434f40ab82ee 0x290408b85c90096 0x2ac26284db09b2 0xcdc19f8bc68157) (w 0x14c01b80a50156 0x29c3688733024a 0x11409940378002 0x290408b839b01b2)) (q (w 0x290404f8045924e 0x2fe2029c331124e 0x290408b804501b2 0x14c2818331124e) (w 0x155c08889d0808b 0x14e19889270b6e 0xe8c06c845902e9 0x29042e485c500a6))))))) (q (q (q (q (q (q (w 0x14e19889270102 0x20626c80d902e5 0x1c4204fc0d70255 0x3ec49b40a58222) (w 0x5240a2818303b2 0x3ec09840a7826a 0x1ac1d181d907ae 0x1ae0ba817701b2)) (q (w 0x18fc34f834d0fad 0x35403540ab8da2 0x29c05584c502ea 0x1724433853d1852) (w 0xcc44938a41008a 0x1baa035c6d10112 0xa0401d80af8b9e 0x22409a80a70306))) (q (q (w 0x136c03981768187 0x1ae368806b0186 0x1dbc46183630d21 0x2c0088015002e) (w 0x1ae368833100d6 0x9ec01e8b670151 0x5240a280a703b2 0x8dc428403d80de)) (q (w 0x187434f84970fae 0x3740bb8185098a 0x2ecc059813104f6 0x14f408b83a30086) (w 0xcc44938a410b92 0x1ce03786d10112 0x1cc053c4db02ed 0x224198803d0102)))) (q (q (q (w 0x230a01ec06f0da2 0x54037c76f0b9e 0x1aa039c00b0022 0x27a01ec073007a) (w 0x140c18280090056 0xec491402b81f6 0x30a405585df0fba 0x1142e488670a7a)) (q (w 0x1b4404489271482 0x1c3201dc33100e6 0x5240a2804583a2 0x3540eb80a480d7) (w 0x5dc036817501ae 0xac035803b09b6 0xcc40398927007a 0x14c03880a68077))) (q (q (w 0xf4015806b0076 0xdc198892700e6 0xae0008b630e66 0x2d8c368817d1045) (w 0x1cba01bc02b0002 0xee3ee86eb0092 0xec1b086911169 0x16a416a403b8da2)) (q (w 0x127c2e485c50416 0x249c2f281e30ace 0x172c3ec403d8662 0x152408a89d10586) (w 0x9ec01e83f70aaa 0xdb43638c290fae 0x1b442f287dd0e5e 0x23ca024c33100e6))))) (q (q (q (q (w 0xf443083f71332 0x9ec2e985cf10ba 0x1241b088e50d8e 0x1b442f2803b00e6) (w 0xcc40208331124e 0x4399802b006e 0xde44787a88057 0xd2c1b983511299)) (q (w 0x3bc2ea88550626 0x2d8c3688037104a 0x188452f8932806f 0x13cc35186650bfa) (w 0x22454186590bbe 0xf623c82328077 0x7d426f84cf1205 0x17341f1827f0112))) (q (q (w 0x11e4176803b007a 0x1f3c3ee8089120e 0x17c201dc76d0f8e 0x3b4074830508b6) (w 0x18840c1818501ba 0xec3ed403d8bfa 0x1061a986d08077 0x12636888170075)) (q (w 0x14e20484470ccd 0x1a642dc8c0b09e5 0x60c30d886f10fa 0x189436085d3069e) (w 0xdc423c87951086 0x9fc13e835f06c6 0xea405d406b8112 0x134421e844708c2)))) (q (q (q (w 0x13dc27984090bfe 0x1ab434786a30d9e 0x188c2fa866b007a 0x11e4184831709be) (w 0x241c13f827d0506 0x14c279403d8112 0x198c459889109ee 0x11e401e837310fe)) (q (w 0x1ffc4198089120e 0x1ac2ea85cf0f0e 0xdc01d80490082 0x1b440008b630056) (w 0x161c3c68b928003 0x627480008057 0xd5c4788a01039d 0x14d40918506806f))) (q (q (w 0x7ac0f888270a92 0x17dc14182f71056 0x186c41788710612 0x298c146858b15ca) (w 0xaf404485e501de 0x143c3d9403b846a 0x1b441ac835b0076 0xee000814b1022)) (q (w 0x17341b681cb17a9 0x196c2ba88310b96 0x5f43d98a6310de 0x439c86d10112) (w 0x1ce41b68830807b 0x24a439580368083 0x4d42f040378fee 0xdcc32d886f0306)))))) (q (q (q (q (q (w 0xf402080370612 0xec36880890002 0xbda01bc0011022 0xdc429403b8c6e) (w 0x2ed42e240018002 0x62748000806f 0x600084eb1775 0x100201ec5e50769)) (q (w 0x1a1c01040418abe 0x175c2dc40218cee 0x21742e688508093 0xc4c23c85ba80a7) (w 0x1b6163835880d7 0x3c00480130d2d 0x166406788a280e3 0x16ac5fe40738b2e))) (q (q (w 0x27e2d585c28103 0x314a053c5930b85 0x9441d540018002 0x2ce2e588048157) (w 0x1cfc044813b0305 0x2f1a05dc7d50eba 0x298c3a740c3855e 0x2ee05d85d50f52)) (q (w 0x2ea067c8170fb5 0x35e56a877d1342 0x1bf440c807f0cf9 0x982073c7bb108e) (w 0x1a642fe86770082 0x222405d40418d46 0xdec00040eb8ec6 0x1cc28b8110822b)))) (q (q (q (w 0x1924039cb9115fe 0x2d5408a83390666 0x13da08bc0690002 0x1f52020c0e70082) (w 0x39e50885cd0b9e 0x2ff42e284730082 0x16ac06140418c3e 0x2b541bc827b0082)) (q (w 0xcf4368819f0366 0x45c034833d159a 0x3ac5b140418002 0x104061cad509d2) (w 0x45c0d581b3033e 0x1f72020c6d10002 0x2075c5d50b9a 0xccc039411796aa))) (q (q (w 0x5c4259817a8247 0x12dc2588176824b 0x36406a82d10eee 0xce40398257024a) (w 0x44fd837d022a 0x35641287a880e7 0x1b44067847901ad 0xa9c091837a81b3)) (q (w 0x1cc06c87b706fa 0x1a40008b6309d6 0x1ce2748041022e 0x13d414285db0e09) (w 0x24b434c857d0aee 0x14c05d861d10de 0x291c29e8ad50efa 0x13a45b180d708e6))))) (q (q (q (q (w 0x6ac0d9819f0186 0x1b44000804100e6 0x144c21487288083 0x1d4a039c39d0742) (w 0x173410e40bb8046 0x8742e687968187 0x35c19c837a81af 0x1cf206bc001152a)) (q (w 0x52c2748bbb0066 0x94456a835b026a 0xdf45aa80d7054e 0x104368800109d6) (w 0x1b142f280410176 0x7a400980a48067 0x29619483788083 0x35e0ef81e30571))) (q (q (w 0x215a06cc1b31445 0x45607587d50b9e 0xdea039c5e500e5 0x10208bc329033e) (w 0xaa41578b93170e 0xca406c8073014a 0x1ce08a80010066 0x29619481b306f5)) (q (w 0x208439b84cf17a5 0x48e06e80ff1036 0xca42f280bb06fd 0x3fc09187548177) (w 0x60c392876481ff 0x17ec459813509ea 0x98c15c863b051e 0x3fc18281eb0442)))) (q (q (q (w 0x2ec13d837b0046 0x45c052877d15aa 0x179408a899b00e6 0x401983290da2) (w 0x2052c85300e7 0x13a440880231426 0x17940198073014a 0x8e2748b628003)) (q (w 0x1cba019c5cf0f99 0x30043e540738b9e 0x1d9c490866e814b 0x280447880dd03d6) (w 0x2dea05dc3030602 0xdec15382ad0642 0x6f207fc1af06fa 0x45e1bd83790566))) (q (q (w 0x2682038c83900e1 0x268a091c0bf081a 0x1c3c044840d0276 0x2d72092c7070e3a) (w 0x2e1405d40a5814a 0xde413d8ba70606 0x49e0d78aa48177 0x17f43108c2b04c5)) (q (w 0x4ae3be84f68253 0x162096c3ab06ad 0x49c37040598df2 0x49c36e41338eb2) (w 0x49c37941378e32 0x1d9209cc4e90ef6 0x9209dc723017e 0x1d3c387876d0f8e)))))))) (q (q (q (q (q (q (q (w 0x1a8c310813b0b9e 0x3fc381402582ba 0x49c0248a1081ff 0x2fc30d8bc710fa) (w 0x103c09980ff026e 0x9427984f70612 0x4190832b0046 0x1c82011c4ef04b6)) (q (w 0x1d52012c4ef09d2 0x2082024c4e9014a 0x122052c4e917f6 0x29427986a30c42) (w 0x1d3c05f870e8093 0x1a8c310813b0b9e 0x4012804901ff 0x1c1a024c4ef04b6))) (q (q (w 0x4ec2678725017e 0x4fe277825b0002 0x1ca0a2c4cf0e89 0x13cc0758857099e) (w 0x401280230092 0x8e19584ef04b6 0xaa460882e90081 0x126501879f124e)) (q (w 0x3ae09484e90ea9 0x43518ad501fe 0x52613d84ef04b6 0x56e20784e90de5) (w 0xdec0d7840f015d 0x401284f71422 0xdec0d784ef04b6 0x124274881a82bb)))) (q (q (q (w 0x13dc27a84f108e6 0x9ec075815b0d7e 0x39c27b40eb95aa 0x14f43be890481cf) (w 0x11cc23d8b4d0092 0x409486bf01ce 0x117413d84ef04b6 0x1b8423d8b1481cf)) (q (w 0x57407580e70e12 0x13bc12d800115aa 0xde41bd81af0292 0x133c3a040e78046) (w 0x13cc092812310ba 0x1c3c2e9871e81d7 0x3ac239847b149a 0x496277825b0002))) (q (q (w 0x1d943af87251359 0x11ec09287188293 0x422e80eb0e42 0x12a075c4ef04b6) (w 0x52407580a5135a 0x2cdc044812881d7 0xa9c07586a304f6 0xde40738117037a)) (q (w 0x96c000802306f6 0x1e7c012402389de 0x13bc12d800108e6 0x2b54094874a81cf) (w 0x4ac35185fd04b6 0xab4157822b01ce 0x8c193837904f6 0x10420786f88047))))) (q (q (q (q (w 0x92073c14b149e 0x39c27b84730092 0x52c14740498552 0x40de80490572) (w 0x20e2024c4ef04b6 0xacc27b80bb081a 0x2f9405d40e786f2 0x1240738473004a)) (q (w 0x8c277825b0002 0x2082024c37906f6 0xaa05dc72308f6 0x310a015c5e50b0a) (w 0xac1548a8f0df2 0x1d8c0a5835905f6 0xcac190812b02b6 0x1c2015c4f7080e))) (q (q (w 0x4e41be81230566 0x6bc09381370266 0x284277825b0002 0x3ae0a2886281cf) (w 0x14f42eb8a1f10b9 0x21f407585bb0b72 0x294206813f0c36 0x13cc203802b01ce)) (q (w 0x42f2802509ee 0xc2401184ef04b6 0xae024832b0642 0x246405f816b0275) (w 0xd6416584e90fc2 0x4d45ae8bba8093 0x13bc12d80010092 0x8c01586a30c42)))) (q (q (q (w 0x9840a588968057 0x9427b86a30bfa 0x1df4277825b0002 0x6f451c8bbd15aa) (w 0xab415782210456 0xc9c1bd837904f6 0x96c000802b03be 0x1812011c02309de)) (q (w 0x28e45de40258b96 0xc9c0ef82210456 0x13d420688768057 0x8a024c4ef09e6) (w 0x43a011cc5309d6 0x27441808303040e 0xa9c154877c814b 0x6bc511800281cf))) (q (q (w 0x103c20680af00e6 0x2852001c4f7099e 0x1cc5e380af01ce 0x13dc0018321081e) (w 0x46407f4003899e 0x442001c00300e7 0x1cc27940af9592 0x1bc45b240038006)) (q (w 0x224091891310ba 0xe001876500e7 0x39e56a877d1899 0x3ae23d812310b1) (w 0x29429789df0025 0xb2c51c8a5b11da 0x4e2f3832b124e 0xc0c08780c50f15)))))) (q (q (q (q (q (w 0xa052c2cb175a 0xe23d836f0046 0x179c52d8b1b1711 0x48c02940ff8de2) (w 0xdbc01180ff08f6 0xb44bb411784b6 0xc00981168247 0xdbc011811908ba)) (q (w 0x172c075400384b6 0x212c0448adc81d7 0x1cc07586f10b96 0xc23d836f0046) (w 0x1f4c2ea88468007 0xab415780e680e7 0x38c001832706f2 0x2b34088400388f6))) (q (q (w 0xb0c5b18ae70a2e 0x3ae37882e713a2 0x13140c088890091 0x167208bc4bb026a) (w 0x49e59e81258a5e 0x2192053c523014d 0x11c2094c79f0a52 0x14da095c3050a62)) (q (w 0x4a42de82ff08d2 0x10cc09380a715ce 0x4960928300824f 0x138208bc1170985) (w 0x11cc07381af08a6 0x14b44c140e789de 0x263c0738865075e 0xdec08b83dd00c6)))) (q (q (q (w 0x49c4ad81251572 0x1e8447d812b01ba 0x179c2b88b630866 0x39e1b7802304b6) (w 0x1262628b430091 0x263a094c44d13d5 0x4ce2d7839f08b2 0x46400180eb01cd)) (q (w 0x39e12d836f0046 0xebc03189f3095d 0xf34238846d0f36 0xb9c16682fb0f42) (w 0x23ec09985970b36 0x39c1958b630866 0x4641b7802309de 0xc5b140e78006))) (q (q (w 0x18c02484bc81d7 0x49c08b895b1572 0x1e84095812501ba 0xc9c12d85e70ae2) (w 0x3ac1b780230866 0x12608c80e712a6 0x18e190811107d9 0x39e0ef8b8b13b5)) (q (w 0x2742075c32107d9 0xb2c1958013024e 0x1c8458640138bce 0x21bc08586991036) (w 0x4d4062818103a6 0x11445c88be706b2 0x13bc06e801301fe 0xb9a009c2cb170e))))) (q (q (q (q (w 0x25dc1958b890a5e 0x4c07fc2cb0606 0x10cc05240138bce 0x276c0fe82e71316) (w 0x1241658013064e 0x4641b7802304b6 0x943cb40038006 0xcac5ba8bbc8027)) (q (w 0x249c5c185dc8093 0xc03441178656 0x2242068c4c8007 0x4ae1608b86824f) (w 0x15641cd83d51489 0xcac4e882c1177a 0xc9c0ef8bbe8267 0x4e612d8570826f))) (q (q (w 0x3c0f480091729 0x274411083788277 0x15341fb413f8602 0x45a0a2c1dd055e) (w 0xc5dd4117826e 0x4de1738b888007 0xd601a846912e9 0x1e7a06cc0d90df9)) (q (w 0x35c51e41498a92 0x249c4f482d481af 0xe001818a82b7 0x4ac092800f0191) (w 0xc0c56485e711da 0x49651c81fd0596 0x454001832900d2 0x57612d836f0046)))) (q (q (q (w 0xdfc090879f01cd 0x296c5c68303044a 0x57412d82cb1472 0x58e08a80030652) (w 0x45c099802b06f1 0xad408a832904b6 0xae0ae800302c6 0x179c095852f08a1)) (q (w 0x1a408bc2cb1472 0xac2d980030652 0xdbc011811504b6 0x11445f38b908267) (w 0x256c0738b87039a 0x296a0aec2cb1472 0x16cc12d82cb01ce 0xc19481330056))) (q (q (w 0x982001c069022a 0x4ce044802b914a 0x6420b1cb451031 0x18a045c08b02a6) (w 0xc9c195895b03b2 0x13a45cf4063870e 0x5a612d886682cb 0x2f8a0b5c513079d)) (q (w 0xbb4126416d89c6 0x5ce2b5854a82e3 0x2e12045c4eb0115 0xe5445d4175818e) (w 0x5ee2b78c2682f3 0x1ac20bec5551821 0x7942b3418d8a16 0x6f61958bbc835f))))))) (q (q (q (q (q (q (w 0x29ca0e5c92713d1 0x13b445741d5924e 0x5e61ce817883af 0x6ba0ecc321172d) (w 0x103c56b41af8556 0x7d602f844e83df 0x179c1ac818701fd 0x45403481878596)) (q (w 0x7fe001836f0046 0x8260828101039d 0x7d410481d106b9 0x6440c78a71005a) (w 0x4540ff815512aa 0x7d61b780230006 0x5763c18bad02b9 0x16cc0928b8d06fd))) (q (q (w 0x8c12d81f502ba 0x7fc08a800306de 0x3ac5d58ba8824b 0x7fc09281f50596) (w 0x5340314125822a 0x2f9c09b8359040e 0x25dc18180eb0656 0x49408480690596)) (q (w 0xeaa084c003022a 0xb2c4ca412584aa 0x5761288240826f 0x1aea0fac2070ae1) (w 0x42436241ff8866 0x4240d38bde8417 0x83c09b8852841f 0x2f7a09bc109034e)))) (q (q (q (w 0xb14382420f8212 0x4d401582850443 0x2b545d48359046a 0xb2c2288b1b00a6) (w 0x179c12d81150256 0x1a410581b91776 0x224489402b826e 0x4840c380a4826f)) (q (w 0x28e418188ed11be 0x20c4019832b0596 0xce084802b041e 0x2b5a052c32b0149) (w 0x29408a4121916e 0xcc48881a700d2 0x127451b402b8056 0x8ac0de403389f6))) (q (q (w 0x94407540a583be 0xdec08a82cb1752 0xae034802b06fa 0x1c6a075c3830fe5) (w 0x5ea0c3c81908fe 0x6f6101856f123a 0x2e2422881d91471 0x179c16586d10a12)) (q (w 0x20c423c882083b3 0xac0ec81148417 0x4ac228402b80d2 0x76603482cb05ce) (w 0x28e4136892508a1 0x1a45c485e70596 0x76608a81d905ce 0x83e3b2807d0e09))))) (q (q (q (q (w 0x1d7c57089fd0dfd 0x13fa117c1a70372 0x2942119c48f07a2 0x2f9c031423783be) (w 0x42c08184511722 0x3fc073812b022e 0x4542f382cb0ade 0xae01581d900d2)) (q (w 0x2742031c327046d 0x103446e40e78f12 0xdfa08bc3a901ff 0x6c411741d98536) (w 0x540628b4e8363 0x99c1ab422f821e 0x8ec1d542378602 0x8de5c98236847b))) (q (q (w 0x114451c826d1255 0xb2c2848b0f1712 0x2ec4331424d92b6 0x17642eb88f484ab) (w 0xd6416481ce84af 0xb241ac425d86b6 0x99e0ab869684bf 0x12fc21684c513b1)) (q (w 0x298434c427d8986 0x26b414485fe84ff 0xa3e18c8560851b 0x974032800d089d) (w 0x972153c95514ae 0x3342ce425d9502 0x17445042ab8196 0x8f202ec2a714ae)))) (q (q (q (w 0x8f613b8279044e 0x12ea153c23f06b9 0xe2423542b187ba 0x14542c142b5871a) (w 0x56425f42b98a26 0xac44c742d187ba 0x5c60b88c1a8563 0x2b1a16ac155156d)) (q (w 0x1a5a16bc865056a 0x11aa0a6c14d02a2 0x85c3d542e58796 0xc4016846e85df) (w 0x2f74070887285f3 0xc6621084fe85ff 0xc762e085250b2d 0x270a0ecc33903b1))) (q (q (w 0xa940b943298842 0xc5e18b85ec82e7 0x2c7218cc1b90631 0x8ec08842ad855a) (w 0x27fc590434b858e 0xd6c1a58358869b 0xd461028a9a8697 0x73a1a9c0e116b5)) (q (w 0x69427f435f847e 0x182432f43618842 0x211c441871a86c7 0x1e2c0308ba886cf) (w 0x2c4408181ce80c3 0x5c43a64103860e 0xea442341718e2a 0xdc616180ae86d7)))))) (q (q (q (q (q (w 0x119a1c0c8cd08cd 0x27944c743838752 0x2ce427c839f0afe 0xe1627188c517ca) (w 0x6121c3c02f0419 0x5ec368439580fa 0x2f6c1b9830904f6 0x2cfc2e2417b86ea)) (q (w 0x242c5744397864a 0xe7e60f8184873b 0x2d4334407b80f6 0xd8c08d43a18892) (w 0x84c49d43639132 0x98405c8051004e 0x17f40c2818304c6 0x265a013c2dd0c42))) (q (q (w 0x2e64f382590ad6 0xdd20c6c21f0319 0x9e3328377004e 0x37c08d80b50301) (w 0x37e12a8898816b 0x111c171841313ad 0x13dc279854104ae 0x21f445985bb0b72)) (q (w 0x22641b1865f0cc6 0x27c212ac2830636 0x67c0c74257881a 0xb8e142886c84b3) (w 0x8f21b1c155097d 0x262c5f4850905d6 0x28a1d3cbad047b 0x3141ae43af811a)))) (q (q (q (w 0x23444b640c58592 0xed62cf87608593 0x2b12011c0230fc5 0xeaa1ddc00f0012) (w 0x14ca19bc33f066e 0xbba1e5c5490ad6 0x106c27e41a98352 0xa6457d42ef834a)) (q (w 0x38c23143cf8ada 0x21ec4c443d788fe 0xc9c5cd43e38c42 0xfa411b837887d3) (w 0xfa60f38237968e 0xfb60bc84dd0065 0xfee11d829515f1 0x12a204fc335013d))) (q (q (w 0x157417144058002 0x187449684970af6 0x138c0004409850a 0xd6425b859c883b) (w 0xe1c139441f858e 0x139c000427584ea 0xca62518328870f 0xfb210dc21b0d65)) (q (w 0x78c26541ad835a 0x11dc33943ed858e 0x1b244cf442188ea 0x163c02744238cb6) (w 0x109e3428461087e 0xb4e21a843305a5 0xdf41bd82270155 0x10a623d84f68157))))) (q (q (q (q (w 0x83613c89510419 0xdcc143828b062d 0x56434b428786ea 0x200c12e8aad0517) (w 0x8fc13343178402 0x804401825d062e 0x9744bb860284bb 0xc8c196807084bb)) (q (w 0x1a5c0a682a684cf 0x53612e8101020a 0x2c2c18bc05b06b9 0xb241eb4435847e) (w 0x2af4216859f1036 0x174442c859d0b32 0x214442d83090a12 0x97417d814d0ebe))) (q (q (w 0x2ca4081822e8593 0x53440182c9160a 0xbec21a871d044e 0x99c038825d05fa) (w 0x292c080822e829b 0xc5a164c25d005a 0xb416481db047e 0x97417d82fd1006)) (q (w 0xc5e11f8b088593 0xe9c21ac42d0f25 0x24d41178859026a 0x206c3af847f0ba2) (w 0xc5c58481030412 0x216c0a682c910a2 0xbec17e88391006 0x536133871d04ba)))) (q (q (q (w 0x534192832f00e1 0x1c411d835680e3 0xc04038c25d05f6 0x534100828a829b) (w 0x1c0412e80c506ba 0x324173898a818b 0x32611f8a390406 0x214412e80710b42)) (q (w 0xc841f44071818a 0x2d1c14a82b6818b 0xf542ac414d8bca 0x55c3668aa0845f) (w 0x24d4055425d801a 0x5041ad819916e2 0x99e1888a748283 0xbd2145c6871301))) (q (q (w 0x1b4215bc0e10622 0xe0453142c996b6 0x223426142fb81de 0x4242874317897e) (w 0xf5401b435d8da2 0xb2c53c85590736 0xa6408840378582 0x4274810e8583)) (q (w 0x1c8c5b28136821f 0x20c43b280bb1042 0xe9e1418562826f 0xfa642e87810e09) (w 0xdd221dc4eb1281 0x15e4222c7eb0f5a 0x1874437892d0cb6 0x217414187f0888f))))))))) (q (q (q (q (q (q (q (q (w 0x1df456d882a889b 0x3140fb8040889f 0x1dfc08487668083 0x280418188f102ea) (w 0xc044768041010e 0x1af40124041810e 0x78447681e70a22 0x21c0208517108a)) (q (w 0x79435e8012804b 0xc9c19085110a2e 0x5340964013804a 0x1b12020c3270642) (w 0xd6405581890006 0x21c00983570642 0x4c02086d1004a 0x2b8a001c087004a))) (q (q (w 0xc08a40139112 0x2ff424f8340804b 0x15ac0d785a90ee6 0x2e2020c1dd03c6) (w 0x632062c1e50832 0x1f4374412d8782 0x2061928080829b 0x11920c4c2a106fd)) (q (w 0x77623d81af81ca 0x27c59e83d507e5 0xda04fc2c31812 0x28f409f8b8d014a) (w 0x249c11b40378656 0x21c59e40a58656 0x7542958048827f 0xbc09140498656)))) (q (q (q (w 0x74c1c6898a805f 0x2ea40ba8123839e 0xc1c0fa85e682eb 0x2fac5d741cf8596) (w 0x221a0eac969068e 0x55c12f41f588f2 0x97e2b68588846f 0x97a183c0870601)) (q (w 0x41c52b425f8aaa 0x2fa425b85e6820f 0xc9419182eb03aa 0x1843c581df0642) (w 0xc0a175c0691752 0x132c17580c98192 0xbae0f180691752 0xc8640c818708c5))) (q (q (w 0x2e0425f84eb021d 0xc8e0ac86b4821f 0x1d7401784350479 0x8240ba8819030e) (w 0x25dc08188550e36 0x8740fb832f065a 0x200441a823b0192 0x4d45d4806105d6)) (q (w 0x1cfa064c0690f16 0x215c32d814b1326 0x4d43f4898910de 0x20a2081c71b0612) (w 0x424195802b09c6 0x42c07d88190206 0x200410481750eba 0x1a45d480610f16))))) (q (q (q (q (w 0x51c04488a68207 0x40c4bb81eb046a 0x1a406486d11752 0x3240aa875c8193) (w 0xc0a064c0690f16 0x1840648bad02ea 0x1840ba40c980d2 0x1a45d683030207)) (q (w 0x5d65d48068828f 0x1e5c0fc832f0499 0x61e01780050482 0x2a40568425037d) (w 0x1b445f089730e0a 0x9ec0c382530476 0xbc18487f106ee 0xa054cbbb00d2))) (q (q (w 0x2b6195802b09c6 0x9ec0ea82770481 0xddc0ef81e3064a 0x196c05687f10152) (w 0x1c8c0a5898910de 0x3242e68bbb1042 0x51c17e80dd0612 0x1a4017800502ea)) (q (w 0x41401480fb0216 0x14540924029826a 0x1a4014878a8153 0x4da014c0690206) (w 0xcc42f381cf070a 0x2af425a84b70b7e 0xb9c4c585991842 0x73410082070da2)))) (q (q (q (w 0x203c0ac815702aa 0x25dc0a380c90b9a 0xa603480290f16 0x57c3b687c718b5) (w 0x46c1a7804d0036 0xdcc0c280b5023a 0x1a3c33286210c1a 0x6e071859108c6)) (q (w 0xae01584e30049 0x2b62718bb70001 0x30a014c0290229 0x30e12d88e30536) (w 0xfb2064c4eb06c5 0x15ac0a241038ada 0x42e2738360820b 0xb52092c56f06a1))) (q (q (w 0xf2c062413789d6 0x51615a89c4818b 0x8ca0a3c533147d 0x14cc4f0415f89ca) (w 0x61e0f483ba82eb 0x86a0dfc4e705dd 0xf2c02041cd8a16 0x1760a8805c8083)) (q (w 0x1720e7c48504a9 0x13a416b405d89d6 0x7a6249816483ab 0x2af423883b105cd) (w 0x1cf406e84e90866 0x7e603489d50302 0x20a2100c49902c9 0x82623984a515c6)))))) (q (q (q (q (q (w 0xa4436881250df9 0x9ec49f80530506 0x167421683828437 0x82410d82e7108e) (w 0x2154100873d01de 0xdd41b983090626 0x21bc344865b0d32 0xbfc38d81f90c36)) (q (w 0x215c39f87bb06da 0x4d401480690fd2 0x5640ab81c30296 0x2d942334209822a) (w 0x1a4173859d085a 0x70c0fc861b0d12 0x4d408a815902ae 0x173410dc7c301de))) (q (q (w 0x1a02119c0290412 0x1c1413b82910062 0x9ec10281250ade 0x15ac1fb40318a32) (w 0x113448487050082 0xc436882830502 0xa413d82330a32 0x4540ac81570386)) (q (w 0x1a410485cd0fe2 0x111c2ae81328063 0xef41e2804e8083 0x20c2027c5450722) (w 0x30456f842116fa 0x1e9c0f982f7057e 0x15f4223804107ce 0x146449f8053009e)))) (q (q (q (w 0x4d41a480690b1a 0x5640ab81c30032 0x186c34485f7101a 0x3bc2d9861d125a) (w 0x1a0c32185f50612 0x188c356862f0c4a 0x1d1c1ba836906ca 0x1e5442181150296)) (q (w 0x21bc32d8377061e 0x86a020c5cd0fe2 0xee42ff404f8052 0x233c41884f3136e) (w 0x13c0208473094a 0xda41b2830f0bea 0x3bc018837506ee 0x20343f882010e7a))) (q (q (w 0x210c3ca814b0e8e 0x7e443786990cb6 0xa410485cd0f86 0x4540ac81570386) (w 0x46a020c069026a 0x59415f8473016e 0xc4312873d0c86 0xddc12583650422)) (q (w 0x2f7415b80e105e6 0x163402087230622 0x1d1c3f8834900d2 0x182442187950296) (w 0x21bc32d861b0bee 0x8242e687c303f2 0x5640ab81c30052 0x255a018c135022a))))) (q (q (q (q (w 0x10cc0b2859b08e6 0x73414181f28083 0x2b7c233847d0a36 0x18bc15f84430182) (w 0x189431186430d82 0x3bc5eb85650422 0x92c1b280410e7a 0x218c189837706e6)) (q (w 0x17dc344865b0062 0x7e430d886f10fa 0x1d1c3e187951086 0xa410485cd0fe2) (w 0x4d41a480690b1a 0x55c0e180190296 0xdea018c11502b2 0x12d4269859b0b5e))) (q (q (w 0x138c39181b709f6 0x1a4239820b08fe 0x150a020c86308ba 0xbdc28d81f3024e) (w 0x1abc341842f0182 0x17fc33683930c62 0xef427984cd087a 0x13c4878830809f)) (q (w 0x87c18483150e46 0x166c2cf85b50b72 0x10423188cf085a 0x64034858d10c6) (w 0x1a642fb887d0062 0x186c34480eb10de 0x5640ab81c303f2 0x1d1c22e80ef026a)))) (q (q (q (w 0x6642181150296 0x13544c68a0907d1 0x148c58d85c912ce 0x2c09a859d05ce) (w 0x21140ac81570386 0xc403484e30bce 0x15445b24041822a 0x11cc60485c90f2e)) (q (w 0x13e2168adf08ce 0x1a2407788ed0082 0x55c0e181f90c36 0x1a409a811502b2) (w 0x2172020c0310032 0x7c4171884f018a 0x8ec0dc86d10e0a 0x2f5c1ab82350156))) (q (q (w 0x10418483351626 0x125c30d85f700d2 0x55c0e181f90c3a 0x211409a811502b2) (w 0x1f22020c0310032 0x10f410a83bf01a2 0x261408e811b099a 0x2ec12281dd1302)) (q (w 0x3ac19e8b130e46 0x210c3ca884508ba 0x14c2398b0c816f 0xb9c5c8810514ee) (w 0x1a408a859d14aa 0x2dc027c8ed009e 0x17dc30480ef17ae 0x21bc34c861b0d12))))))) (q (q (q (q (q (q (w 0x5640ab81c303f2 0x4540a58747026a 0x20c4018801900d2 0xc2402740b78082) (w 0x640208831016e 0x1a24077803100d2 0x7e443786990c36 0x4540ac81570386)) (q (w 0x15441b54019826a 0x11cc60485c9043a 0x186c3448adf08ce 0x1a4077813503f2) (w 0x12ec60a86fc8083 0x138c4b384d5131a 0x14c2398b0d1052 0xb9c5c8810514ee))) (q (q (w 0x104216859d14aa 0x21bc34c800b11da 0x5640ab81c303f2 0x173441a8135022a) (w 0x10601880690032 0x6e4414816315c5 0x2cd402982e30dfa 0x2a436881f1108e)) (q (w 0x8d4055823b02ba 0xcf45898bd706ae 0x10418483350676 0x186c2fb845d0062) (w 0x21bc34c861d092e 0x5640ab81c303f2 0x173439f8835026a 0x10608a814b0032)))) (q (q (q (w 0x13e23182db0b71 0x11e441481b70155 0x8ec36881ed009e 0x78c12287a506ae) (w 0x215441a83490052 0xccc004404f8612 0x167c2cd40a98672 0xc8438d842d12da)) (q (w 0x159402780a90157 0x1174034830917ae 0x13e42a883501de 0x215422e80ab00d1) (w 0x2ae48788288153 0x167c2dc80b788f2 0x22b441440c190aa 0x12d456f847308f2))) (q (q (w 0x3042cd842d096e 0x215407780690152 0x2de05b88548153 0x1c6c05b8ae30155) (w 0x215402780a9062a 0x642e6873f0082 0x21f42fb86890d32 0x4d40fc861b10de)) (q (w 0x5640ab81c30296 0x45200cc1150062 0x30ec00c804186b2 0x13453140198052) (w 0x13a45a8404f98b6 0x2a60348abd05ce 0x14c24881271051 0x11c437885b101ba))))) (q (q (q (q (w 0x5941d8847308aa 0x55c0ae81c31256 0x10cc2cd84e902b2 0x4540348abd05ce) (w 0x6439e80a90da2 0x12442d783788157 0x21bc34c8ae31052 0x5940fc847308aa)) (q (w 0x55c055873f0386 0x10409a81590296 0x10cc2cd8c3b022a 0x1a401480190e7a) (w 0x1b2c41440ab90ae 0x122c2448855042e 0x11640ea8473091a 0xc42f784bd098a))) (q (q (w 0x23bc2748c3b0156 0x167c55e82e7071e 0x6439e84330b36 0x14a018c0690052) (w 0x12443788831024e 0x21f4391894310c6 0x11c430d80dd01fa 0x5941d881f908e6)) (q (w 0x4d40ac81570386 0x173405480410da2 0x166c173859f0062 0x1cf42748433157a) (w 0x30ec08a80690032 0x3dc0ca40198052 0x644ca8bba8053 0x17543e74019822a)))) (q (q (q (w 0x193c4fc40319066 0x2ae23c86ca8153 0xa9a00dc47f0035 0xe740c240b782b2) (w 0x3ae13d87f88183 0x4160aa81a710d5 0x2b24057813b0601 0x4ce015832b0b66)) (q (w 0x1e2c27180490bcd 0xc1c06e81350606 0xcac0d881850306 0x6e437f807d0056) (w 0xaa0abc1a70ebe 0x2f9c53c415d94ca 0x4ac00b852b0266 0x7f4271825d0bce))) (q (q (w 0xcac1838203040e 0x4540ae81b90056 0x2ed44768132802f 0x170c3cf845501ae) (w 0xcac183820303fa 0x2b640ab40d78056 0x18ec44085fb0d6e 0x14f400b81eb04c6)) (q (w 0x80c3688ad501ae 0xac1958115060e 0x5e0ae81a70372 0x5a06bca3d0055) (w 0xda00bc0d704f6 0xde08a802b014a 0xb9c4034017802e 0x77c0fd81cb0efe)))))) (q (q (q (q (q (w 0x29600b802b0656 0xcac0528ab113a1 0x1b4408488310056 0x2ac459e40a5802e) (w 0x20c401580a50257 0x29600b86d10212 0x424418812b0055 0xd72095c0170da2)) (q (w 0x9ec06b4157802e 0x37408087571242 0x81c3bf81570606 0x424052812b03d6) (w 0x5c015832b0da2 0xe5c11785c2814b 0xcac0ad806305d2 0x29400b802516a2))) (q (q (w 0x18e015813f167a 0x16cc5648aef1479 0x2d44031809f0656 0xac0528017004a) (w 0x40614a8b1880c7 0xc14063806300dd 0xac1958b3d027e 0x27c5a3813280c7)) (q (w 0x18c0fb802b0656 0x29400b802516a2 0x945a8406380d2 0x9601b80170256) (w 0x3742f380490605 0xc0f5832b1242 0x9ec00b82030da2 0xdc01280d700c2)))) (q (q (q (w 0xe08a80630056 0x18c030800500b9 0xc3ab4049822a 0x80c36881090092) (w 0xe00b8037004a 0x1fc3b281a30e09 0xd45b940178112 0x5f42b581490102)) (q (w 0xac195830301ce 0xc15482af0266 0xaa41578370804b 0xc015832b0b66) (w 0xc1518024806b 0xd40438bc88007 0xe0158a3d0006 0x2d6a012c5a90639))) (q (q (w 0xb3c2ce402b91aa 0x3404b4035886e 0xc4c42d4037800e 0x2b6a024c7bd0fd6) (w 0x2c8a02ec40115d2 0x36a030c29d0bca 0xe5437a40638382 0x20614f82c080df)) (q (w 0x25e3dc80ef0eb5 0x196c34c828d06e9 0x29614f825e813f 0x25a06bc53d0a3d) (w 0x25e23184610752 0x1a206dc27f1619 0xd2c03440e7858e 0x4ae15e80188213))))) (q (q (q (q (w 0x1b42099c47f0845 0x1eac57586ed0686 0xc1a2413f80f2 0x1a416380188293) (w 0x1f4090861c82af 0xe82090c395081e 0x1e2c034415b8786 0x5f627481fe82bb)) (q (w 0x227a0cac32912d5 0x1a40ab813b1646 0x247c05182770032 0x13ac5ec89aa8277) (w 0x4a44e441a38286 0x19942ec83728253 0x3e412c41b18d46 0x72e17281448383))) (q (q (w 0x122c1d1802508d5 0xaf453a402589d2 0x26344b341cd862a 0x25ac01941df89f6) (w 0x1192019c4e302f2 0x14720bcc3a908f2 0x130c25e83d9098a 0x1a6431e84ba83c7)) (q (w 0x60c2a3886f07b2 0x2a7a0f1c1e3026a 0x11fc0d741f38ada 0x2e42a48174835f) (w 0x5d60d581d88173 0x2020fbc0030ad1 0x6f65db81bd0586 0x2d243b8802f0f89)))) (q (q (q (w 0x1a43cc856f0406 0x2ea43e2402f8006 0xc3cc806904d2 0x1a40fb8037005e) (w 0xbe00187990406 0xaec1138a390f89 0x9dc48b825100d2 0x1e642b78203005e)) (q (w 0xb0c00c40378006 0xdc14f81f78fca 0xbc13b891704a2 0x1e64034856f0406) (w 0xa740fb402f8006 0x1a40018799052e 0xb3400c4037805e 0xdc5a481250ee2))) (q (q (w 0x80c2b78069005e 0x49a017c0030f32 0x13c0c0403788f6 0x7de1e8896a809f) (w 0x23720fccabd00d1 0x98a0fdc3a9081e 0x17dc0f68bd70432 0x7b630e84970c36)) (q (w 0x15920fec0e10315 0x167403441ff8612 0x8262168501040f 0x84627284910289) (w 0x1a210ac15311cd 0x1c00c8219913e 0x2c1c2024007801a 0x144c2a8854f0222)))))))) (q (q (q (q (q (q (w 0x62a10dc5e5028e 0x1a344c0834b0002 0x277418489f90c9a 0x10c410d8be50b8a) (w 0x17942cb842d096e 0x2eec27186c5057a 0x30ec274873d09d6 0x6408a82cb02ae)) (q (w 0x401b818a8437 0x2eec07786c50da2 0x14ec531421f9876 0xf60778079007a) (w 0x2c1c10281590385 0x81611d85e504f2 0x2e4029821f007a 0xaf42f289dd0222))) (q (q (w 0x138c274873d059e 0x55c61d84eb1776 0x145c00c81150596 0x16f40a3403d8436) (w 0x13a42f2821b007a 0x2eec3148204807b 0xd4c0c540b989d6 0x2e4405c86d10002)) (q (w 0x11941d285390446 0x27e432685fb0d1a 0x17945dd8c3b01de 0x1cf400c82bd02ae) (w 0x170c18484e309d6 0x45416582cf09d2 0x11cc00c803d0b26 0x187413d8a7c828f)))) (q (q (q (w 0x179411d80b904e6 0x2e602984e30d8a 0x3bc05c81270da1 0x2eec3628c3b00a6) (w 0x149c2a885491722 0x55c23981470a7a 0x454165873d059e 0x13ac00c803d09d2)) (q (w 0x584309414789c6 0x13cc026844902c3 0x29d408d818115be 0x17ec34688b308f6) (w 0x4326818b0c16 0x30ec07780b913f2 0x149c5c88bbb0d8a 0x17044c383090a7a))) (q (q (w 0x138c0a385c513c6 0xaf40ab858d09d6 0xb2c39e8349059e 0xf42c984e9022a) (w 0x18a413b403d8032 0x170c1ea822b080a 0xbcc17b830903d6 0x25c34786210c9e)) (q (w 0x261c216843108e6 0x13ac15e85e50b2e 0xb2c39e80ef09c6 0x188431440b989d2) (w 0x2c3436886a304ee 0x51e07785e5024e 0x18c1ec816f0981 0x2cac060812f0262))))) (q (q (q (q (w 0x70c03c8091173a 0x9cc5a4827706aa 0x51c23d818b0002 0x15542de822500a6) (w 0x642f282310456 0x138c362811502ae 0x18e2758bbb01de 0x2d94097c5cd108d)) (q (w 0x29436841318752 0x101c206805316b6 0x1194347862111ba 0xcfc03185c8814b) (w 0x294239847b0316 0x1b1416780b90b2a 0x2eec61d80ef09c6 0xf4173813109d6))) (q (q (w 0x6408a82cb0e7a 0xdb404f406389d2 0x1bdc37787050616 0x314c36f886f0dc6) (w 0x52c2b289d50cf6 0xa641a58053026a 0x8ec13a8295052e 0x2f940c581110002)) (q (w 0xaf42f2847308f6 0x1b1414980630262 0x1cf461d80ef09c6 0x55c5dd84e90596) (w 0xf42758019022a 0x1b445838110813f 0x18840298b5b0572 0x1a3c203840d026a)))) (q (q (q (w 0x27c23288dd1376 0x3bc27186c50bca 0x4c42758bbb1876 0xb2c39e803d02ae) (w 0x18c2748019022a 0xdf408083fa807b 0xa8452140638bca 0xa7414b8186813f)) (q (w 0x23436840a58bca 0x7240e2803a8173 0xed44b6403b838e 0xf8c34786cf07ae) (w 0x2142080c0690596 0x22fc1ca414796ee 0x10cc034416f881e 0x7261618068830f))) (q (q (w 0x1a2102c59700d1 0x10c4034421b8b36 0x88e21c8068843f 0x1a2112c59500d1) (w 0xb3c03442278b52 0x8be45580688457 0x1a2119c98b00d1 0x1e3c034423d93d6)) (q (w 0x92e3728068848b 0x1a2126c86500d1 0x2afc03442519582 0x976555806884ab) (w 0x1a212fcaa900d1 0x11440344263954e 0x5960b2806884d3 0x1a2139cae700d1)))))) (q (q (q (q (q (w 0x2f1403442759576 0x5ae0b5806884ef 0x1a213cc3cd00d1 0x57c034427f929e) (w 0x29e053806882bf 0x1a2146c2ab00d1 0x29bc03441d583aa 0xa4e4bc80688523)) (q (w 0x1a214cc41f00d1 0x31403441038206 0x48e0918068818b 0x1a2100c20100d1) (w 0xd4034429f94d2 0x1b60368068806b 0x1a2150caa300d1 0x7a40344025804a))) (q (q (w 0xa9e4bf806883d3 0x1a2094c12900d1 0x6f4034417d82fa 0x7de0fb8068837b) (w 0x1bb201ec03d00d1 0x6540da40698cba 0x98c1af835a832b 0x98e0c38aa0836b)) (q (w 0x62200ac015000d 0x4b42bc41898366 0x6840d4412d8af6 0x11ec4d042a9834e) (w 0x50c5ab42ab817e 0x10fc4e942b58336 0x86343840d0042 0x7e414680c704f1)))) (q (q (q (w 0x9dc1ad40c784a2 0xbe011802e84a3 0x544568819f11cd 0x173441a42b791fe) (w 0xaee08386d08573 0x1e5a11cc2490471 0x13ac47b42b98572 0x79c0f082b8857f)) (q (w 0x82c43141e183ca 0x79e19c88b883cb 0xe8a105c1570229 0x7844b342b983c2) (w 0x3e0f0800e8583 0x122a004c1e10011 0x78408842c383c2 0xb1e0f08af08223))) (q (q (w 0x106a165c1e115dd 0x7841c542cd83c2 0xb560f08b92859f 0xeaa13cc1e104f1) (w 0x78408442d783c2 0x7560f081d48213 0xcda16dc1e112d5 0x7840df42e383c2)) (q (w 0x5060f08140837f 0x4120d6c1e10359 0x784040410583c2 0x960f080248103) (w 0x77a019c1e10065 0x78409d41df83c2 0x6560f081948277 0x1482052c1e10149))))) (q (q (q (w 0x7840fb42e583c2 0x6f60f081bc83ef 0x31a15ac1e10569 0x7844b040c783c2) (w 0x46c0ad811c83c3 0x1734406415b87ca 0x21c00c42e98ffe 0xddc075818485d7)) (q (w 0x27ba075c6650c42 0x103429f80db0b1e 0xbbe14b8b2481b7 0x452038c0710fad) (w 0x4ac17942fd800e 0x56408a42ff8bee 0x32c1d881d10603 0x640c3827908e2))) (q (q (w 0x27a182c4e91202 0x13a447c409f8366 0x81a07ac0f50932 0x138c0ca42238446) (w 0x32e0658018832b 0x13ea131c4e904c5 0xb34215430783ee 0x13fc1fa8bb3044e)) (q (w 0x6dc252833d183a 0xc7617485f0861f 0x199a190c2e90be5 0xba41c9432585d2) (w 0xca61748672864f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,1581239),(3,13020651667),(4,98967590600839),(7,98967590600843),(9,1292601819042349085),(10,1532051),(11,869283247090425871),(12,178),(13,460550267830307604527801688089),(16,68623768606604394096035633998932230178),(17,8265145753304180457519),(18,75264155635162102235726018),(19,8782530966338704686193726175043598),(20,8191142586083341181063),(21,2029367053930492846102),(23,8523404690978776735808),(24,1523813),(25,1085491218274844825),(26,124259243876499),(27,34155733464302582023528470),(29,247723820377620494),(30,2040031),(31,62870636635062723996123271),(32,1458330),(34,7158165463545855164550),(36,9150666030035837517881),(37,16107651184),(39,389297484450790414671770269821276755476486),(41,1966192),(44,810742502202146832),(46,12323433926726932578318),(48,1004398935513636999),(49,67404735729000126487044256),(52,9150449851753615007760),(53,113643491624268673533354039),(54,12550840474),(55,10552546495649674420246),(56,1080964527627829306),(57,15436562534),(58,3210026235790281293849),(61,1771099123350428106769),(64,1085466478256726191),(67,12550856883),(69,87971601719435),(75,103371643899066700337438802),(76,648596970684858415),(77,95668115996815),(78,963870386419859607),(79,1121502421832638609),(81,8781492448434943303822),(82,8228058602125911007374),(83,9187555036027126481075),(84,15975272211790069907487),(85,4464634536726975143992),(86,8523400165938068603033),(87,6789212565475876470904),(88,62871263855890825760325768),(89,115),(90,86448526675474818955157523),(91,102816284008587),(92,79724190720046),(93,963853891463290969),(94,282270278373146871828672757766),(95,1288077325338140697),(96,4169401050506224386062),(97,869293696008708268),(98,1121528813870391469),(99,124259243868342),(100,120959836577951),(101,1269907),(103,16644522104),(106,12483739702),(107,1612416770911297606),(108,8892199939421424664592),(109,36574249303442874983710807),(111,4169401058205087760431),(115,12550840499),(117,1072128011564514447572909416470),(120,6899802946929194852494),(122,136903627317395),(127,4169401058206564270102),(128,56524034120298279039393817),(129,132507191697589),(130,8302025731752901173407),(131,118210050777247),(132,102816082624666),(133,1013428676904345745),(135,66498373347121390960132230),(136,98968060395688),(138,186),(139,4169428084752198066198),(144,3800466176178858934289),(145,6899906536317224304774),(146,1040428282691068039),(147,4169401058203879596054),(148,9150602996135944142983),(149,51),(150,61146921975065661993044060364001869858),(151,15436062822),(152,15435751495),(153,1020135438933372122259186524185),(155,106665178562719),(156,131957436235823),(157,71938244446040934287810702),(159,589317493374893613895318110223),(160,106115422740637),(162,8486502191785355919560),(163,1117024664419123305),(164,1116998822540869784),(166,819734300642762767),(167,10738720915),(171,1532085),(173,25577393817150391245302906748612830453105021763590),(174,12550856858),(175,123709488177312),(176,282278439581799577845237981194),(177,1008923974476578905),(178,14497276039),(180,1080969473349263407),(181,15638126746),(182,122601989398551),(183,436899743470370833),(184,963870386419859479),(185,1085494517279613073),(186,869290946692620441),(188,12618117938603604238358),(189,96722588838731328396992572),(190,14429577351),(195,1761491),(196,869295894897565841),(197,1245208),(198,297137347494716231541116469282),(202,123708078497937),(209,87971601817735),(212,1116998272919207993),(214,8892344075502973329561),(215,12618117929805699014681),(216,1589839395790790712),(218,873801143792386182),(222,1085494516138827951),(223,8302025741648572702865),(224,8191322748760469225625),(225,9799024774),(228,12282405043),(229,8486502191785355919569),(230,6604479344181581651982),(231,20106885910746344471050343242298236950),(232,873796743799586950),(233,124804368777350),(234,1040450275608527052),(235,968361891486441614),(236,869290946692645017),(237,873797843311214726),(238,12618009843414642122777),(239,616562149832817967101484728465),(240,1013431426757615810),(241,8191300177980471631886),(242,1117015867252506713),(243,1085473624411078809),(244,123709487784071),(246,86743637538542289527496718),(247,12322888965331752198158),(249,1085463728604979342),(250,113643491678320666228826199),(251,1013431426623348930),(252,15168364722),(253,3800466176732372844561),(254,83566574952471),(255,6825687150680040792090),(256,136903627317383),(258,16376414418),(259,15168323762),(260,11946188883),(261,181),(262,71939572589095693147291782),(263,86871083286543),(264,9187514500331140169928),(266,999895335282401419),(267,1116998270905163831),(268,873801144060690566),(269,16376283314),(270,98967590600810),(271,1745107),(272,1179664),(273,15168061587),(274,16443400371),(275,16712114389),(276,106114617442449),(277,12550824083),(279,14430060698),(281,124258908332215),(283,12550856851),(284,10994750418568285085706),(286,136354610184402),(288,95669055742090),(289,1071958978312134825),(290,136904298913997),(293,15168413909),(294,14497276102),(295,824254950418882710),(296,118210050605195),(298,15168364725),(299,508960090112966670),(300,8191223650876633850006),(302,136904365793461),(303,8338770594511855861814),(305,14429667466),(307,2398324455051618361358),(308,136354609922226),(313,16376414423),(314,1017928976990388370),(315,14429806731),(316,14429667478),(318,67102836166825372690341910),(319,122060556165267),(323,960738189015586725194300145681),(324,123616834470152191827386402),(325,15237447501882203758617),(326,15167873171),(327,1441218405574451217),(328,873801142382968966),(329,102816619511962),(332,124259780747445),(335,136904366006482),(336,12550840490),(339,122060287959190),(340,9150598470542459920441),(341,3579060207450853728281),(342,1121502421430042769),(344,122060556353675),(346,123708078547101),(347,549710062095343710365566623883),(348,116561924391106),(349,118210050646062),(351,102815008735374),(352,1121520016837673154),(353,1121515618656944322),(354,9664700432),(355,58640023505268317957251218),(356,157241839968278),(357,869293696008708231),(358,1013426478418247825),(359,121510599155912),(360,999920077314154635),(361,968389930576674995),(362,842273747646120104),(363,98967590625448),(365,123709890822338),(369,1121498023584948377),(370,75263934305757315601023136),(371,1884387),(372,67),(373,1532087),(375,6457139642003507781767),(376,55012581810496695578968118),(380,999917878961627271),(381,3210102802481504575502),(382,1589395),(383,231450956193814),(384,1269899),(386,15503909014),(387,68010268680587349157494944),(391,75264487721598021679980697),(395,8265141256302898675866),(396,8302034751047320739985),(398,1823976541990764550),(400,1841990940500246534),(401,842258352268427370),(402,37480390175749196260900892),(403,1805998431794724936),(404,1837523629186318408),(422,549710667370013839715072196760),(425,1288059733152096281),(431,7158178969948368552070),(435,569498361717041313238466822200),(448,1292580927314640918),(451,122607224742041),(458,157232243326993),(463,1771099123350428106766),(467,111225787599529898595065903),(470,100957333674372041076719688),(471,8781492448434943303819),(473,126458200129735),(475,8818512056613516525702),(483,1000285777286429105597358293021),(487,1085474175374975149),(495,13691871370),(516,86744597003439445391958033),(526,14966702233),(528,123314123386405015691821122),(531,15054083459546891345990),(532,1585320400987488281),(541,120960373448863),(546,11806997176648268120112),(551,131956428898385),(587,3481903),(597,1117015867454570648),(598,819754099772031030),(644,16040878255),(675,360328654200455182),(684,1080992019110232232),(689,13577366650333239574576),(690,3209985700644520189978),(728,136355885252788),(739,1121530463204868153),(756,14351864145614343323654),(757,4464580488031405129753),(759,122059885224090),(763,3449143),(764,4169432579004432842800),(765,3514655),(766,3547439),(772,3449113),(773,3514649),(776,13208332681419566800943),(778,3416349),(784,3547423),(787,14499591248083033849922),(788,1288108114348269599),(789,1004405532986228875),(794,828762948495417479),(796,2398346971951317434382),(803,2892087),(807,3547447),(811,3350841),(814,9150404794861318774800),(818,3547457),(827,3383631),(829,508945242880426001),(830,31133049948863736691679246),(835,3383639),(836,3449175),(838,3514711),(841,1949911),(848,1585333595798208599),(850,13577312604388260847663),(851,3449191),(852,3481959),(858,80273610948714),(860,1116999922856960055),(865,3579060207452397232153),(866,1835104),(872,1425454),(876,1950089428668399638),(877,436897547735875598),(888,16175128798),(901,684627416971264024),(905,123709823795354),(912,1117015867252736089),(915,1121515067961442473),(922,1012721393541574235948121825294),(926,1753174),(971,98967590600828),(994,12886425664),(1014,4169401060404111015983),(1021,1540347081171591238),(1046,1015867),(1056,59),(1065,15033909344),(1076,1504313883556061254),(1079,3383583),(1080,2398346971950243561486),(1084,2398328957551734079502),(1086,3449209),(1090,4464634536726706651192),(1100,1441214007528063023),(1108,1288059732078305294),(1113,3514721),(1115,3481935),(1118,255041945181136770822800809998),(1120,86322065752122),(1121,80273610948732),(1123,3383607),(1124,2398328961401300058134),(1125,1544765462205054998),(1126,2810143),(1127,3247018808625449877526),(1128,3088727),(1129,2547999),(1132,1040432131183337622),(1133,9150593984536427307062),(1134,3579064714900986707990),(1136,9150593972441799458873),(1137,869293696008290350),(1139,8191142586633432547467),(1140,87971601784979),(1141,8191196629828960985235),(1150,8191142586083341156491),(1151,8191196638075298168971),(1158,136902151151776),(1161,3247018808625449869326),(1162,1044962119425318983),(1165,85769021038653),(1167,8781492448984833335435),(1174,3481969),(1180,7121280982050149761170),(1182,1116998267818156087),(1183,1121528813870317752),(1185,13872496542762075086873),(1189,34154552728568326877552662),(1196,1013416029702013078),(1199,12953452601),(1201,999917328870465671),(1202,4612231005115496538168),(1213,1121520017039089872),(1216,12618009843415447429145),(1218,1585320401323089945),(1219,136905573990569),(1224,2066283061724846407694),(1226,12550815903),(1232,157786428866640),(1234,436897544447148049),(1235,3579060201952221806617),(1237,87971601817742),(1239,1950157048700657686),(1241,2066283061724846440470),(1242,3247018815222519611406),(1243,3579064711049407315990),(1245,3247018808627060531226),(1247,71938244446040934288015515),(1255,999886538719502471),(1257,1540287703315832914),(1258,1288077325875011610),(1270,710650429112027053534472577049),(1271,4464634540575601393744),(1274,999914579554689163),(1275,75263934179643328942039193),(1276,11437373169657520209951),(1282,123709823844512),(1288,79173159493713),(1291,972895731106177177),(1293,132504104468625),(1296,183624683593798),(1298,4464548965583463874585),(1300,999901932352168086),(1302,26296534923594534450774047),(1303,111612980838539),(1305,12550815901),(1306,3579082725447916797974),(1313,1121502421899804825),(1315,1121523865061171353),(1323,12550750367),(1324,87971601793166),(1326,1121530462131069129),(1329,1288077325875011598),(1331,136902150955161),(1333,1585333595798167632),(1334,1121523315305160857),(1338,2066283061724846432270),(1339,1121523315305357481),(1354,106115020095641),(1358,87421443268750),(1360,122059884806282),(1362,106114483224721),(1370,4827785482278861670450123736801302),(1372,873796744135131270),(1377,1040432681274695830),(1381,11031603344631304355874),(1382,132504104665261),(1384,963870386017198219),(1386,86871082655759),(1387,1504258906229702670),(1393,1585335794821431325),(1394,3209985700644520189966),(1402,8191142586633432539271),(1406,824256600088977543),(1409,1035945574924869696),(1414,193521630584920),(1424,549710667370013839713662861458),(1435,12483543070),(1444,1071953480082833547),(1445,9187478466036227449016),(1448,15503966383),(1449,122059884806237),(1450,136902150979737),(1453,157233317142550),(1455,1008925627905581208),(1456,106114214731921),(1457,14362820694),(1458,126452159406151),(1462,1117019159747502185),(1463,8781564506578871468171),(1471,6715326496793754263686),(1472,123709823729818),(1484,14027415690),(1486,136902151102633),(1488,999920077112828061),(1501,1294366),(1504,1013416030842986649),(1505,122608969900166),(1509,16175194158),(1512,9150620988537844391975),(1513,4169401060402902851606),(1520,2398328957001978265617),(1527,1013416029702013070),(1529,8191228169869826711709),(1535,1121530462734844057),(1539,16175055023),(1547,14757953769650516557876),(1558,1360122824748253201),(1561,2031736),(1563,136345952133207),(1565,1490998),(1576,1585346241993908312),(1577,1572928),(1581,163425615864559321056148537350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17a2195c2e90c4d 0xba462d432d85d2 0x2f617480bc865f 0x9a198c2e90e69) (w 0xba40e7402785d2 0xcce1748420839f 0x82027c2e9009d 0xba40ad402185d2)) (q (w 0x124c18384fe82b7 0x1a8c4d7821a85d3 0x9dc52b421b8b3e 0x6d60da86d0860f) (w 0xa9a011c0030045 0xc01742a789d2 0xcd60018938805f 0x275215bc003056d))) (q (q (w 0x119219bc0ef0702 0x4cc0c2868707fa 0x101c071886313da 0xaac093885d0267) (w 0x1b44000872301c6 0x20c40f288210bca 0xcee10180ea8673 0x1b0c2148b650d46)) (q (w 0xcfe07180030fe2 0xcfc206813300e1 0x179439188410636 0xc3f888631042) (w 0x2db448a842680e3 0x16ec17082890a7a 0x210c442837306ee 0xc3f888630f2a)))) (q (q (q (w 0x18ac1a787dc8267 0x2b406e8ab9136e 0x203c101817b1586 0x21f409983090c6a) (w 0x199434c86870d36 0x20842068b0d0d46 0xc3f8833900e2 0x138c418803d03ca)) (q (w 0x2b627484eb0eca 0x213c0fa80db0041 0x1a6434d887d015a 0x218c4108795161a) (w 0x20c4274803d03ca 0xb9c102402189c6 0xb52056c42d0b3e 0x20b418187dd079e))) (q (q (w 0x8442e880f0612 0x20c40f28071049e 0xf400187f10672 0x13a427184eb0eca) (w 0xcc4041832081b7 0x10f42058329064a 0x36c05588851442 0x37407680e9015a)) (q (w 0x19dc343817913a6 0x218c3ca884310de 0x138c418803d03ca 0x2d9442784eb0eca) (w 0x112041c4e91042 0x18d43ee80f3123e 0x16ec184882d01b6 0x284415285890a7a))))) (q (q (q (q (w 0x1a6436484f7080e 0x1c443185e5101e 0x79400187f10672 0x1d942718831007a) (w 0x13a4010885d09d6 0xa945a440458106 0x3ec1ca88c30e0a 0x452041c0dd01e6)) (q (w 0x36e46c80ad810e 0x2d2434c82a518a1 0x3ec04188c310de 0x11410180db01e6) (w 0xce4038802110ba 0x1d942f280030fe2 0xf40f2883109d6 0x1b3a010c4e309d2))) (q (q (w 0x2ad4035852701d6 0x4942c48bc30a7a 0x101c50882a502e6 0x208407781e50bca) (w 0x20c4275876509d2 0x843e1831309c6 0x1a6a022c03d10c6 0x114035c4f705fe)) (q (w 0x79443188310626 0x1f0c07784e3007a 0x208427587650042 0x3bc035404589d2) (w 0x286a035c8210f86 0x1aa038ca110366 0xa8c418807112be 0x188431481f280e3)))) (q (q (q (w 0x16ec2f586cf03d6 0x101c50885890a7a 0x1c4391831500d6 0x179402287f10546) (w 0x20c427587651042 0x13a401e81e510c6 0x11601087c309c6 0x22a418a82ff0c35)) (q (w 0x1b4400080890e46 0x624107407181de 0x18843f8872314c6 0x1a8c1848313062a) (w 0x21742068b0d00d6 0x1d944108071008a 0xf40f288631062 0x138c01087c309d2))) (q (q (w 0x35c2c4404589d6 0x1b4403c82a503e6 0x1aa442e8b5b14c6 0x1c14203840d0c42) (w 0x48446e868f0d16 0x1144278b6502f2 0x79401087c301de 0x1d94418803d10c6)) (q (w 0x13a427584e31042 0x61c25e40218bca 0x1ae01a80c6808b 0x1f72038c5bd0409) (w 0x1e5a041c34905d6 0x2a541c381d900c6 0x7ea06bc19f0326 0x1c8c07288210176)))))) (q (q (q (q (q (w 0x19f447140db9042 0x794521890d04f6 0x2b5c33b869909ee 0xc3e184ef1042) (w 0xadc2f2820c81e7 0x1b4407b88c306be 0x1e403f80f101ae 0xc3e180db01e6)) (q (w 0x230a06bc84f101e 0x1b440c88af502a2 0x3c603c807f01e2 0x2bd4461815111cd) (w 0x22f436840f391d6 0x1fc401080f101e6 0x213c06d882101ae 0x3c603f88bc81af))) (q (q (w 0x146420780d70229 0x230c1af806681af 0x324014831707f2 0x45454e880f02aa) (w 0x8427783ff07b2 0x3c436881970752 0x36c06b819f0fe2 0x10ea033c821081e)) (q (w 0x13d426282bf0ff6 0x19dc08a86890d32 0xea420780670cf2 0xbf446140679042) (w 0x1b440338093012a 0x35c0cf87f101e2 0x36c410840f101e 0x1d94077812080cf)))) (q (q (q (w 0x1f0a033c82100ce 0x19e08a80670106 0x13a041c1a10065 0x47405a8465003e) (w 0x193430585fb0d1a 0x78a00fc0e113f2 0x24e044804f881a 0x268206bc8d10b71)) (q (w 0x3844d940db88f2 0x101c4f640f1862a 0x3ee27482e881e7 0x4960e981d104d1) (w 0x1b42099c2e70479 0x76c092417384e2 0x64474833482f7 0x33435a4189833e))) (q (q (w 0x67c5aa405b80b6 0x70417c805a819b 0x206427481d7142e 0x67c066885508f2) (w 0xd240c4405b88e6 0x33451487d4819b 0xdf207bc19f01ee 0x3dc1c38a950596)) (q (w 0xa6c10e40f7833e 0xe1c54a806306fa 0x9f440c4063833e 0x6440e080dd00be) (w 0x23ac35a815104b2 0x1f5402d80f700c6 0x78a02dc19f019a 0x6cc0c386fd00fa))))) (q (q (q (q (w 0x24fc428840d06f6 0xcf4274805b0eba 0x1ac19140638932 0xb9c100816b018e) (w 0x1264523800300c6 0x2a940f3821c80c7 0x78c20786fd0366 0x61c12a86d10112)) (q (w 0x13a402d875d180e 0x61c04940cd85ce 0x16c3ae809389d2 0x2c207bc0cd10a2) (w 0x5140e586fd0086 0x78c239807900fa 0x9cc2cf840d13de 0x640ab82c7030e))) (q (q (w 0x200401a80f70da2 0x2154274805b0eba 0x3340a3885105ce 0xc17380c700c6) (w 0x15bc1638b6e8087 0x2ae4368835f13ea 0x55c049800701fa 0x1d744008019060a)) (q (w 0x454378885100b6 0x10e0c3804309d2 0xc7c16f82dd02cd 0x3bc2b282f70426) (w 0x186c2fb86190c2a 0x364428406393aa 0x902049c413082a 0x94c02b821d02ea)))) (q (q (q (w 0x52c073835b02ee 0x1cfc08a81ab1466 0x15e42b84c5099e 0x18c04986570665) (w 0x89425e8135146a 0x299c39f8019057a 0xdbc27788330002 0xc3dd80ef0232)) (q (w 0x171402b805b0eba 0x206423c8855067a 0x1bf2049c4730086 0x24c04fc09f02de) (w 0x2064077847910aa 0x1d7400187bb0086 0x8a2049c05700b6 0x2c60b786fd0366))) (q (q (w 0x4d421684bd083a 0x188434389d508c6 0x24c27986a30d32 0x1eec021881901de) (w 0x15c02d875d0006 0x206407780b08127 0x1d7400187bb0086 0x1884164805700b6)) (q (w 0x206407784f30d46 0x1d7400187bb0086 0x18a058c05700b6 0x89432b85ef026a) (w 0xf8400c8333057a 0x4533873f09c2 0x1eec1b784ef1066 0x16c3ae81190006))))))) (q (q (q (q (q (q (w 0xcf42e2845900ae 0x10c40c847910aa 0x27c04980b108e6 0x15c058847910aa) (w 0x1d74021881901de 0x10e00187bb00b6 0x31c03581070219 0x179c28482a702ca)) (q (w 0x13bc0b184730006 0x41c08a40578086 0xc0a988fd15a2 0x434153405b8086) (w 0x34001800500b6 0x1034361400d8086 0x301c5a888510262 0x18e40c80430e36))) (q (q (w 0x3602d875d001a 0x214417986471619 0xc5400c8c07057a 0x1eec021871b10aa) (w 0x374182405b8006 0x10341b3805b0127 0x12ac18a8c0710a2 0xc3dd84ef10aa)) (q (w 0x3402b80430e36 0xedc0a98b7e80b7 0x140c38693045e 0xc40082c307ba) (w 0x3602d800d0086 0x45415b80631775 0x45c428400d801a 0x15c5a88c07108e)))) (q (q (q (w 0x10c38d881901ca 0x9c202bc0030f76 0x5f44b182cb06aa 0x864073818704c6) (w 0x200402b8019022a 0x86c055400d801a 0x175c4a1405789e6 0x231c45986c90d42)) (q (w 0x39442b82f30c9a 0x10c38d83151032 0x6415e80030f76 0x13a402184ef02c6) (w 0xf442a405b801a 0x1ad2006c00d00b6 0xb4c0b28b21060e 0x64001847302c6))) (q (q (w 0x20040038157007a 0x5641284007822a 0x4c42b405b822a 0x52c3ae873f06a6) (w 0x1eec02d826302aa 0x34368871b0006 0x13bc0218007022a 0x1cfc00980be80b7)) (q (w 0x1c6c0aa814b0eba 0x4e00686d10086 0x171434783090db1 0x10b41128b5f1302) (w 0xaf42778aa107be 0x4c13e8a2f01ca 0x16c40c80e510ae 0x6401e8115000e))))) (q (q (q (q (w 0x1c6c00187bb09de 0xe6c0ea40078086 0x26ca009c2c3004a 0x16e07083150256) (w 0x13dc279801d02b5 0x17dc34c811d05ea 0xc5430d886f0c12 0x16c09e8353090a)) (q (w 0x3436888330f0e 0x1d74070800710aa 0x10c38d80030f76 0x17ec05a832e803b) (w 0x193402680850c16 0xaf407882f314ea 0x38400e87d51466 0x3436887870eba))) (q (q (w 0x121400187bb062a 0x10c38d800710aa 0x6640a4400d8e7e 0x1cfc0218007001a) (w 0x55413a400d8416 0x9e40c382e7051a 0x38440c875d060a 0xc3dd80dd01ca)) (q (w 0x305a00ec0430e36 0x3441e483e5064e 0x2b8c4a185bb01a6 0x46c08e84f709e6) (w 0x231c30588b30d92 0x2cc15e82f30c9a 0x16e24283150032 0x1c42a800d003a)))) (q (q (q (w 0xc3dd80430e36 0xf439040079066 0x8ec368400d89d2 0xbdc15e8208803b) (w 0x32031c1f10c22 0xc6c080400d89c6 0x2c617580ce813f 0x2d627482eb16c5)) (q (w 0x259451285d90155 0x90c1a340c78636 0x72400185e5037a 0x3cc15540cd810e) (w 0x179406686d1017e 0xcec36840bf801a 0x12c58681cf0d46 0xc6c00685e5017e))) (q (q (w 0x38c00c80870062 0x5e42cf80d68097 0x12c1738073040a 0x2cdc071801b085a) (w 0x3418d8019010e 0x4243e2401b89d6 0x269c090813f026a 0x1f9c36880e31226)) (q (w 0x8c01787511606 0x179405880b50036 0xbb4059800d09d2 0x214a00dc4eb0006) (w 0x20442758757013e 0x6c3f1882f09d2 0x10b4145401b8006 0x8e27980570d32)))))) (q (q (q (q (q (w 0xbe15e88cb03b9 0x82025c01b01a9 0x13a439e80cf018e 0x1db400f4057801a) (w 0x16c00382bd0baa 0x1f1459b80190062 0x12c0678057062a 0x13ac0b8873d001a)) (q (w 0x4ea00fc01b09d2 0x6c61d4031814a 0x250c22581608097 0x1a34364811b1302) (w 0x13432688c70c16 0xaf4078899105e6 0x30cc18a80230032 0x5c439e80b3001a))) (q (q (w 0xd2400d84e909d6 0x13ac5dd804b003e 0x7e18a82fe801b 0x1b4442981570061) (w 0x1bc5318b5b00f2 0x1fdc2f2801f0c36 0x1ecc41784eb0eae 0x1cf42758171001a)) (q (w 0x62c27184e90036 0x87c14f400d807a 0x3ac0f582f48037 0x1ba40a681ee803f) (w 0x71c0e282648047 0x1794327801e8097 0x21340908702803f 0x7c347817880af)))) (q (q (q (w 0x8cc25b8292803f 0x2bf411b81d30246 0x340008087016e 0xc62f2803080e7) (w 0x21e2748c370e79 0x27e20780db0729 0x27c37e85cd0041 0x296274873d1866)) (q (w 0x1ebc018809105e1 0x24404682188163 0x1ae455a40318062 0x30cc018838f0712) (w 0x179404380a50162 0x55c039800d0002 0x21e08a80190456 0xa3c1438365078d))) (q (q (w 0x1994196832f063a 0x29ac36d86a307b6 0x1ba40a6840f134a 0x236c3e087bb0162) (w 0x3b43d587b50ed2 0x8ac04380e901de 0x3400081570032 0x13a4039873d0692)) (q (w 0x21e2758bbb022a 0x6430d803100dd 0x23840b682ff02ae 0x1be3fb87570f66) (w 0x13ac0068001010e 0xa42043c11500e6 0x28c14b8091137e 0x42f2823b075e))))) (q (q (q (q (w 0xf4043408d801a 0x103c34c8a6a810f 0x8e01186e90cee 0xa74030891f04bd) (w 0x2341738299095a 0x1f043dc87af0046 0x1cf400680010bca 0x21c274811500e6)) (q (w 0x1bb432e801e8047 0x3bc02b809f0df6 0x7a02bc4e90e7a 0xc43ef87fd0d72) (w 0xa6400c80571866 0x401180ef05ce 0x13a4043873d001a 0x13ac5dd811500e6))) (q (q (w 0x13ac006800100de 0x601e811500e6 0x3436285cd0085 0x627180010042) (w 0x42f3400d8de2 0x860008b50803f 0x134c26a81e103a9 0xc603387048047)) (q (w 0x237201ec001180d 0x11e4206825702fe 0x81c15881d08087 0x402740578002) (w 0x18604886d0809f 0x9e2fe804b004d 0xe641cd849503a9 0x11cc0b280568097)))) (q (q (q (w 0x61c51a89b7098a 0x1be2a782b880cf 0x6e427d831905b5 0x91400940738002) (w 0x6dc0194013830e 0x77c25082da8067 0x20a2039c00100e6 0xb6405e4007800e)) (q (w 0x7c404282f705ea 0x193c0c08185009a 0x410a404d8c42 0x21e296824c810b) (w 0x11c202dc0e500b5 0x427f408d8002 0x28e00084f88123 0x63a052c0010975))) (q (q (w 0x44b140b18002 0x2f600085ee816b 0x2c8205fc00113e9 0x44e740c78002) (w 0x33e0008aa0819b 0x2d4a068c0011695 0x413f40d38002 0x35e000827c81ab)) (q (w 0xb4206cc0010561 0x447f40db8002 0x3a6000834c81c7 0x2e82075c00117e5) (w 0x40d640ed8002 0xa6000802881e7 0x4a207bc0010395 0x417241018002)))))))) (q (q (q (q (q (q (q (w 0x436000830e820f 0x1b42000c0010089 0x96c1204045812a 0x45e11f86d0812b) (w 0x1b4208dc26f0da1 0x9ac368411d84da 0x48e14a86d08243 0x1b42094c5090da1)) (q (w 0x2e74368413b858e 0x26e12d809a827b 0x1b42010c0210da1 0x38c368413f937e) (w 0xf601e86d081c7 0x1b42084c1090da1 0x96c08740b7816e 0xa601486d0821f))) (q (q (w 0x1b42061c0c30da1 0xd7c36840818102 0x51e17786d0828b 0x15e2042c0850da1) (w 0x61c02741498506 0x54e09c801e82a3 0x12440c380f712f5 0x43c02f809881ef)) (q (w 0x50c4d581a30162 0x281202fc19b09ae 0x2660d2810b05b6 0x126c25082db037d) (w 0xc442740998132 0x39e07381148063 0x452085c2190229 0x55408a410f8296)))) (q (q (q (w 0x52e1aa81148287 0x4520aac3570229 0x7408a415786b6 0x45e08b8114803b) (w 0x4520acc8411181 0x97408a40bf817e 0x58652b811482b7 0x45209fc13f0229)) (q (w 0x36c08a40d581aa 0x38e071811481b7 0x452084c1090229 0x50408a40eb81d6) (w 0x58e14881148283 0x452076c0ed0229 0x4dc08a40c98192 0x5600a8114826f))) (q (q (w 0x452081c1030229 0x57408a40b7816e 0x59e4ca811482bb 0x452082c1050229) (w 0x1b408a4035806a 0x5b6150811480db 0x8e20a2c1450229 0x6d408a416f9082)) (q (w 0x5de15d811482eb 0x13208ac2bf0229 0x1314076404d9082 0x42c11140ed87b2) (w 0xc4c3f84145828a 0x52c131417f8b9a 0x10c4dd418183f2 0x2eec619813108f2))))) (q (q (q (q (w 0x1cf461d80530d8a 0x10e17381170302 0x33c2398225130d 0x1034077814b11ba) (w 0x1b145dd80190262 0x56c16b8c3b00a6 0x45c0c0873d0086 0x492021c2e7003a)) (q (w 0x61c03582550202 0x5f405a81728203 0x55c09d83010216 0x92c06c40b5830e) (w 0x9cc0c381010b62 0x103403340d984aa 0x62c3628bbb01c2 0x4d4180810b0402))) (q (q (w 0x1ac0fc80d902ae 0x10c17380531876 0x22dc43480a480cf 0x28d430e842d098a) (w 0x55c09a89d5066e 0x2eec098840d01de 0x1cf461d80530d8a 0x62021c04300ce)) (q (w 0x10e0218067815a 0x188461d8a631775 0xf4021406b8d1e 0x2b601888308087) (w 0x406021814302e9 0x62c029847b01fd 0x45401e80dd0262 0x1cf408080450052)))) (q (q (q (w 0x1b14021814302ee 0x134c10f87128053 0x10c0c381328087 0x45c0a240438052) (w 0x2e045cc80a281ff 0x30ec054868e8203 0xe41d284671776 0x2740b88309045a)) (q (w 0x2a639e8bc106f2 0x85c034c19500d1 0x1f4347864f13f2 0x30ec07782fb08ce) (w 0xaf40548bbb0262 0x48408e81090082 0x1cf4014801f0236 0x14067842d0086))) (q (q (w 0x532021c15702ea 0x6203ec18313aa 0x7e2054c0430296 0x30ea05ac16d016a) (w 0xaf41bc8bbb03fe 0x1cf40b6813504d2 0x10c06580a9016a 0x48c06140b585ce)) (q (w 0x2d6054816d016a 0x159433d80690315 0x14c61d813101e2 0x24f2034c73d1866) (w 0xaf403440c382fe 0x2a405a813502aa 0xa402182e701b2 0x39c04040699776)))))) (q (q (q (q (q (w 0x2f2c0548019027e 0xb5a021c04300d2 0x1a6036801d027a 0x2060c380d10421) (w 0x1a6021806902ad 0x3740b88491054d 0x2d624881648153 0xaf409d895f1365)) (q (w 0x4d45dd80191876 0x7c094828d02b6 0xf408680a900d2 0x1562034c0290086) (w 0x25c39e40cb8462 0x3a204bc4730922 0x2040fb8107023e 0x9140c3827903f2))) (q (q (w 0x2972040c0f70922 0xfbc05b842b044a 0xf43898b810202 0x33c0028174816f) (w 0x1041e985c1044a 0x6c16680b705b6 0xfa002c01f0252 0x3fc09082d700ee)) (q (w 0x55c094801d022e 0x2e4030810a807f 0xb5a01fc041007e 0x55c00e82e30e4e) (w 0x135416d803f0376 0x14051809109ae 0x7c094815b00d2 0xe2002c0290086)))) (q (q (q (w 0xc240f585c30196 0xaf411289f905ee 0x2eec00c8c3b0386 0x1a3c035864f00f2) (w 0x36c06a842d012e 0xecc054809d017a 0x128425282c105b6 0xf4040873d000a)) (q (w 0xa4021801f0252 0x83c33d82c4800b 0x14c09888b70806 0xb345dd807d0c3a) (w 0x3dc051873d080e 0x4440a38220803b 0x172417b855703d6 0x19ec30d83090bee))) (q (q (w 0x4c407789d51366 0xb6c0ad80531876 0x2d439e814b057a 0x7425a82070216) (w 0x4a401e801b026a 0x10c0028301003e 0x233a00ecbbb0052 0x2a45dd873d0262)) (q (w 0x742398491094a 0x10c0148005026a 0x53c02281c2800b 0x760a1808514b2) (w 0x62c0d780e51195 0xaf46198c3b0262 0x740d082a90032 0x140bb873d0052))))) (q (q (q (q (w 0x38c022870a807b 0xfe06e80e5022a 0x1401481a10039 0x11cc4c381088087) (w 0x11408a80dd08c6 0x33c085842d044a 0x38a022c1770e7a 0x314a030c17715a2)) (q (w 0xfc32782f30622 0x11461d818b0d1e 0x69c17e8019057a 0x1cf40218061003a) (w 0xa401e800502ee 0x8403380050286 0x196c2be8444800b 0x7630e886f125a))) (q (q (w 0x8602a80510a8d 0xa61248acb02dd 0xdfc15982af00b1 0x18c233403d959a) (w 0x2d6c4668178807f 0x14340a488368087 0x65438240458a16 0x8d40b040518e46)) (q (w 0xfa02ac5fd04c2 0x23c52c403f8752 0xbfc3de4059834a 0x2d6c43c861b0506) (w 0x252a030c0050112 0xaf413340638256 0x22461d80190316 0x62a034cc53000a)))) (q (q (q (w 0x1a45dd406b8622 0x50c0ae406980ce 0x21626280c880ef 0xb3c11385c70fd9) (w 0x5ac05e82b9098a 0x61c117804b0002 0x1b1402980050286 0x582047c06918a6)) (q (w 0x50c117826300ca 0x14047815280cb 0x1ecc0728062811f 0x158c3e140918e2e) (w 0x1a74188892d0f76 0xa0c23d842901be 0x14c362818b081a 0x23c39e800518a6))) (q (q (w 0xeb41ec80c8811f 0x11041e2832b0cea 0x2c342fc84c507d6 0x117420687ed0d4a) (w 0x22cc32d86770506 0x198449680450cc6 0x24c03140459132 0x11400287170f66)) (q (w 0x1462980690a32 0x54c029808f0352 0x37c0484045800a 0x11439e872100a6) (w 0x314c002808f0352 0x64098802e808b 0x30ec0c5831101ca 0x3462980650e7a))))))) (q (q (q (q (q (q (w 0xbe3628069008a 0x69402c81130161 0x1c1424b8c2c808b 0x5842e6864b046a) (w 0x1d4072891b05e6 0x1cf403580598316 0x314c02082bd00ca 0xad404c8143000a)) (q (w 0x1f0a020c02f00d2 0x15420886bf074e 0x1fc14087bb0f7a 0x1ae00280990dd2) (w 0x2020c0411875 0x4ac02c40018046 0x1cf402081a918a6 0x540a1804500be))) (q (q (w 0x30ec017800500d2 0x9e406e80628047 0x8c0c58c3b00a6 0x1a40a1800518a6) (w 0x30ec15e80588047 0x36439e80450032 0x8c00682b505ce 0x50c00a80410352)) (q (w 0x140178c5300d2 0x89c037402380ce 0x13a017c5c50b92 0xfc00240418112) (w 0x14c0a886c4807f 0x14044801f0ad6 0x14c01b86c4808b 0x15ac00280450e7a)))) (q (q (q (w 0x1ca01bc0e1003e 0xe402b40458372 0xe6426a8529008e 0x171401785c9044a) (w 0x11400f80a714ee 0x1c429b40398046 0x244c4da83a5085a 0x11404d803908e6)) (q (w 0xbdc18481eb014e 0x6417e82bd14ea 0xdc009873d013a 0x2245ad861b0bee) (w 0x8c00f8003000a 0x2eec61d818b01c2 0x44201bc0230006 0x16fc5668379055e))) (q (q (w 0x61c0fc8273018e 0xd400f81030006 0x14011801f0272 0x4bc427403585ce) (w 0xd439e803f0073 0x186c2fb86890d4e 0xdc00281fd16b6 0x2eec01180031876)) (q (w 0x640e6818a806b 0x30ec00280891866 0x2eec0118003006a 0x260b68008806b) (w 0x12c0c380bd0049 0x1e400b8a58804b 0x35c20683d90db6 0x20c405d805301ca))))) (q (q (q (q (w 0x1734012873d0316 0x1400680070286 0x34a00bc023006a 0x22cc2318985085a) (w 0x7c417b864d0d1a 0x20c405d803901ca 0x1734032873d0316 0x640038143057a)) (q (w 0x8c01a8005002e 0x210c02d8746802f 0x1cf40c588311866 0x5c03280070b9a) (w 0x5e01180350282 0x9601181a7026d 0xb6c016815f0225 0x50c082895917de))) (q (q (w 0xc00b81a705fa 0x1a00bc023006a 0x5c00187c30b9a 0x9401a40178046) (w 0x6c40554017802e 0x632011c96509e6 0x11e40114025848e 0x3bc23c81268047)) (q (w 0x234c01f402d8e7a 0x134355868f16b6 0xd6059800501de 0xc4c5e840378e7a) (w 0x3bc13c873c807f 0x104002404581ba 0x11e0c380530083 0xe7c00e830b0049)))) (q (q (q (w 0x2d6c01d8ae510e2 0x49c23b8089081a 0xa0c00c82bd01de 0x1afc096401d80a6) (w 0x9c18582470aba 0x3bc5728871073e 0x16cc00e40258506 0x11c39e80050a32)) (q (w 0x30200ec00d0d8a 0x14c0448bd301da 0x43c02286c5000a 0x1200ec00d003a) (w 0xfc4270402782a6 0x7e40858057017e 0x5c100818701ea 0x9dc0ab401b8036))) (q (q (w 0x7e400d81590216 0x12e17380170402 0x12c39e80350071 0x2eec61d8c53003a) (w 0xb40c38040803b 0x1f8c3f587ef000a 0x1e440448024805b 0x232449e8313107e)) (q (w 0x3bc00c82bd0506 0x940248060804b 0x1cf407780050a32 0xc1439e4025808e) (w 0xa0c46480dd01de 0xaf4012882b11c2 0x7401680050032 0xa0c46440259876)))))) (q (q (q (q (q (w 0x640298313057a 0x34012402d9866 0xd60618c32804b 0x224015803f1321) (w 0x1b1402180388057 0x30ec00280ef1866 0x9417380d90e7a 0x760338bbb003a)) (q (w 0x28a012c0ef0055 0x89426a80a507de 0x23241848bff005e 0x44407780c502d2) (w 0x4c53681950e7a 0xaf400b8005094a 0x7a418081c28027 0x617e80170002))) (q (q (w 0x3cc02885cd1235 0x3bc516802d17c2 0x4c01a80010e7a 0x7400b8119000a) (w 0x30ec00c82bd0416 0xc04040400198a6 0xbf400b82010386 0xe400e803705ce)) (q (w 0x1cf2009cc3b0002 0xb9c00980d9004a 0x1461d8c530002 0x19c5dd8019057a) (w 0x13d41ec80848003 0x15433f86a300ba 0x88420b807f0506 0x22c0e140138d8a)))) (q (q (q (w 0x14c009819d019a 0x400b800518a6 0x2322009c00d05fa 0x22c0b1401d81ba) (w 0x5c066819d0286 0xa9a015c001004b 0x400b80f90932 0x246c1408638805f)) (q (w 0x30ec11081f100fe 0x1462980390b9a 0xac009802f015a 0xbc0cb80ea805f) (w 0x1cf2017c001002e 0x30ec01a80310046 0x30cc3628c5300ca 0xac0098001005e))) (q (q (w 0x5a415e801c8027 0x940b3806b0162 0x68462980050286 0xc240098001002e) (w 0x4c0d089f7001a 0x30ea00ec0170002 0x50c05880dd005a 0x314c00e81a1000a)) (q (w 0x3400b80010026 0x40098083004e 0x60008077002e 0x4e07e83b10119) (w 0x7c24c80870035 0x76000801714ce 0xab455280af0031 0x6cc2d9833d121a))))) (q (q (q (q (w 0x3a00cc0170002 0x22007c30100da 0x2a94007817b012a 0x40d9800516c2) (w 0x5400c8009802e 0x884204807c801f 0xc0028bbb00a6 0x1cf422780070002)) (q (w 0x10245ad40198002 0x14c61d8221008a 0x400180051776 0x7400c81350047) (w 0x34007844f000e 0xc0401140198002 0x61c06c801303a6 0x540038003002e))) (q (q (w 0x4006800f089e 0x3bc04f400d8032 0x1b1461d8c330442 0x4001873d1776) (w 0x360078019001a 0x4e2007c0ef0085 0x7c19e890d007a 0x4e0008017000a)) (q (w 0x1b1461d800f1865 0xc0028bbb0072 0x3e06c873d0002 0x6cc00a80130011) (w 0x3400080170142 0x6c2e680ac8013 0xb9c004801714ce 0x3c0008007001a)))) (q (q (q (w 0x4001800d05ce 0x40cf8136800f 0x15ea003c007002e 0xc3441980210052) (w 0xec204807b125a 0x186c30e81ed05fe 0x298c0778411050a 0x30cc02982211776)) (q (w 0x1cf40028ad51876 0xc0db819501f6 0x1c00b8033021a 0x6dc09b40038002) (w 0x5c00380030002 0x2001c00b0003 0x540e140018022 0x10006))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h39 h55 h59 h61 h94 h95 h109 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4094 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,Z960,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3355⟩,⟨Z314,Z1190,Z2235,Z3697⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),Z2488,Z3915⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1659,Z2904,Z4003⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4123 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),Z2055,Z3467⟩,⟨Z353,Z1216,Z2266,Z3763⟩,⟨Z598,Z1421,(R (R Z2620 u55 55) u59 59),Z3938⟩,⟨Z810,(R u98 Z1740 98),Z2966,(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,(R Z1072 u117 117),(R u34 Z2128 34),Z3557⟩,⟨(R u1 Z426 1),Z1262,(R (R u109 Z2327 109) u125 125),Z3847⟩,⟨Z647,Z1441,Z2664,Z3957⟩,⟨Z827,(R u34 Z1811 34),(R (R Z3118 u123 123) u128 128),Z4048⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4166 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨Z518,(R u18 Z1306 18),(R Z2381 u126 126),Z3897⟩,⟨Z678,Z1503,Z2753,Z3978⟩,⟨(R u82 Z909 82),Z1905,Z3196,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u39 Z2013 39),Z3434⟩,⟨(R u39 Z320 39),Z1197,Z2250,Z3719⟩,⟨Z557,Z1394,(R u34 (R u18 Z2551 18) 34),Z3919⟩,⟨Z754,(R u98 (R u65 Z1689 65) 98),(R Z2910 u128 128),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4136 u117 117),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R Z2059 u103 103),Z3495⟩,⟨Z400,Z1223,Z2271,Z3789⟩,⟨Z606,Z1426,Z2626,Z3942⟩,⟨Z814,(R u39 Z1763 39),Z2994,Z4034⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,(R u18 Z1083 18),(R u34 Z2135 34),Z3575⟩,⟨(R u65 Z447 65),Z1273,Z2342,Z3858⟩,⟨(R u109 Z653 109),Z1447,Z2678,Z3962⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),(R (R Z3122 u123 123) u128 128),Z4052⟩⟩,⟨⟨Z275,Z1158,Z2205,Z3632⟩,⟨Z525,(R u82 Z1323 82),(R u127 (R u109 Z2420 109) 127),Z3901⟩,⟨(R Z695 u16 16),Z1514,(R (R Z2804 u117 117) u126 126),Z3983⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),Z3317,(R Z4074 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4115,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z971 18),(R u39 Z2021 39),Z3445⟩,⟨Z332,Z1202,Z2255,Z3726⟩,⟨Z561,Z1400,(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨(R Z774 u95 95),(R u34 Z1720 34),(R u61 Z2919 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4140 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u109 Z2096 109),Z3506⟩,⟨Z404,Z1227,(R u109 Z2303 109),Z3800⟩,⟨Z616,Z1430,Z2639,Z3946⟩,⟨Z819,Z1792,(R Z3017 u126 126),Z4039⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4158 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u98 Z2151 98),Z3581⟩,⟨Z471,Z1282,(R Z2354 u45 45),Z3866⟩,⟨Z658,(R u61 Z1466 61),Z2682,Z3966⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u63 (R u61 Z3135 61) 63),Z4058⟩⟩,⟨⟨Z288,(R Z1176 u95 95),(R Z2222 u123 123),Z3639⟩,⟨Z539,(R (R Z1363 u31 31) u59 59),Z2446,Z3905⟩,⟨(R Z718 u94 94),Z1617,(R (R Z2855 u103 103) u117 117),Z3988⟩,⟨Z935,(R u98 Z1936 98),Z3325,(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4119 u117 117),Z88,Z88⟩,(R u18 Z981 18),Z2051,Z3462⟩,⟨(R Z349 u103 103),Z1212,Z2259,Z3758⟩,⟨Z565,Z1412,Z2594,Z3933⟩,⟨Z806,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,Z1048,(R u109 Z2109 109),Z3540⟩,⟨(R u1 Z417 1),Z1231,(R u109 Z2317 109),Z3829⟩,⟨Z620,Z1437,(R Z2645 u123 123),Z3952⟩,⟨Z823,(R u34 Z1800 34),(R (R Z3094 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),(R u98 Z2160 98),Z3613⟩,⟨Z498,(R u18 Z1290 18),(R u109 Z2362 109),Z3875⟩,⟨(R u109 Z664 109),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2696,Z3974⟩,⟨(R u82 Z902 82),Z1852,(R u61 Z3184 61),Z4062⟩⟩,⟨⟨Z300,(R Z1181 u95 95),Z2229,Z3683⟩,⟨Z545,Z1369,(R Z2482 u128 128),Z3911⟩,⟨(R Z722 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z3995⟩,⟨Z949,(R u98 Z1949 98),Z3335,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4096,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3359⟩,⟨(R u39 Z315 39),Z1191,Z2240,Z3703⟩,⟨Z554,(R (R Z1390 u95 95) u123 123),Z2513,Z3916⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2906 u128 128),Z4004⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4133,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),Z2056,Z3488⟩,⟨Z363,Z1217,Z2267,Z3764⟩,⟨Z603,Z1423,Z2621,(R Z3939 u126 126)⟩,⟨Z811,(R u98 (R Z1745 u66 66) 98),Z2978,Z4030⟩⟩,⟨⟨⟨Z185,(R Z4151 u126 126),Z185,Z185⟩,(R Z1074 u117 117),(R u34 Z2131 34),Z3559⟩,⟨(R u65 Z440 65),Z1265,(R (R u109 Z2328 109) u125 125),Z3848⟩,⟨(R u109 Z648 109),Z1442,Z2670,Z3958⟩,⟨Z830,(R u34 Z1812 34),(R (R Z3119 u123 123) u128 128),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4167 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨Z519,(R u18 Z1308 18),(R u127 (R u109 Z2411 109) 127),Z3898⟩,⟨Z681,Z1504,Z2755,Z3979⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R Z3203 u64 64),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z966,(R u39 Z2016 39),Z3437⟩,⟨Z328,Z1199,Z2252,Z3721⟩,⟨Z558,Z1395,(R u34 (R u18 Z2557 18) 34),Z3921⟩,⟨Z757,(R u98 (R u65 Z1692 65) 98),(R Z2911 u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R Z2060 u103 103),Z3496⟩,⟨Z401,Z1224,Z2272,Z3792⟩,⟨Z612,Z1427,Z2627,Z3943⟩,⟨Z815,(R u39 Z1764 39),Z2995,Z4035⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),(R u34 Z2137 34),Z3577⟩,⟨(R u65 Z449 65),Z1274,Z2343,Z3860⟩,⟨(R u109 Z654 109),(R u61 Z1454 61),Z2679,Z3963⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R u63 (R u61 Z3125 61) 63),Z4054⟩⟩,⟨⟨Z281,Z1159,(R Z2217 u123 123),Z3633⟩,⟨Z529,(R u82 Z1329 82),(R u127 (R u109 Z2424 109) 127),Z3902⟩,⟨Z701,Z1515,(R u127 Z2837 127),Z3984⟩,⟨Z917,(R u34 Z1922 34),Z3318,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),Z2025,Z3449⟩,⟨Z340,Z1205,Z2256,Z3745⟩,⟨Z562,Z1401,(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨(R Z775 u95 95),(R u34 (R Z1729 u2 2) 34),Z2947,Z4014⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4143 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u109 Z2102 109),Z3517⟩,⟨Z405,Z1228,(R u109 Z2306 109),Z3816⟩,⟨Z617,Z1432,(R Z2641 u123 123),Z3947⟩,⟨Z820,(R Z1793 u103 103),Z3071,Z4041⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4159 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3582⟩,⟨Z472,Z1285,(R u109 Z2356 109),Z3868⟩,⟨(R u109 Z659 109),(R u61 Z1467 61),Z2690,Z3968⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R u63 (R u61 Z3137 61) 63),Z4059⟩⟩,⟨⟨Z293,(R Z1177 u95 95),Z2223,Z3641⟩,⟨Z541,(R (R Z1364 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3907⟩,⟨Z719,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2875,Z3990⟩,⟨Z940,(R u98 Z1938 98),Z3327,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),Z2052,Z3463⟩,⟨(R Z350 u103 103),Z1213,Z2261,Z3760⟩,⟨(R Z588 u16 16),Z1413,Z2604,(R Z3935 u117 117)⟩,⟨Z807,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4147,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1051,Z2114,Z3542⟩,⟨(R u1 Z421 1),Z1234,(R (R u109 Z2323 109) u125 125),Z3830⟩,⟨Z621,Z1438,(R Z2646 u123 123),Z3953⟩,⟨Z824,(R u34 Z1801 34),(R (R Z3096 u59 59) u64 64),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u98 Z2163 98),Z3614⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),(R u109 Z2364 109),Z3881⟩,⟨Z665,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2697,Z3975⟩,⟨(R u82 Z903 82),(R u39 Z1868 39),(R u61 Z3185 61),Z4063⟩⟩,⟨⟨Z308,Z1182,Z2230,Z3684⟩,⟨Z546,Z1370,(R Z2484 u128 128),Z3912⟩,⟨(R Z723 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z3996⟩,⟨Z951,Z1955,Z3337,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3395⟩,⟨Z317,Z1192,Z2242,Z3706⟩,⟨Z555,(R (R Z1392 u95 95) u123 123),(R Z2537 u117 117),(R Z3917 u126 126)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R Z2907 u128 128),Z4006⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z2057,Z3489⟩,⟨(R Z377 u16 16),Z1218,Z2268,Z3765⟩,⟨Z604,Z1424,Z2623,Z3940⟩,⟨Z812,Z1746,Z2989,Z4032⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4152 u126 126),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,(R u34 Z2132 34),Z3560⟩,⟨(R u65 Z443 65),Z1267,Z2329,Z3849⟩,⟨(R u109 Z651 109),Z1444,Z2671,Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),Z4050⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z522,(R u82 Z1316 82),(R u127 Z2414 127),Z3899⟩,⟨Z691,Z1512,Z2776,(R Z3980 u126 126)⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R u127 Z3260 127),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4101 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z967,(R u39 Z2019 39),Z3439⟩,⟨Z329,Z1200,Z2253,Z3722⟩,⟨Z559,Z1398,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨(R Z771 u95 95),(R u98 (R u65 Z1694 65) 98),Z2912,Z4011⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),Z2064,Z3498⟩,⟨Z402,Z1225,Z2274,Z3794⟩,⟨Z614,Z1428,Z2632,Z3944⟩,⟨Z816,Z1770,Z3007,Z4036⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u98 Z2145 98),Z3578⟩,⟨(R u65 Z450 65),Z1277,Z2344,Z3861⟩,⟨Z656,(R u61 Z1456 61),Z2680,Z3964⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u63 (R u61 Z3126 61) 63),Z4056⟩⟩,⟨⟨Z282,Z1168,(R Z2219 u123 123),Z3635⟩,⟨Z530,Z1341,(R u127 Z2427 127),Z3903⟩,⟨Z702,Z1516,(R u127 Z2841 127),Z3985⟩,⟨Z922,(R u34 Z1923 34),Z3321,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z973 18),Z2026,Z3452⟩,⟨Z343,Z1210,Z2257,Z3747⟩,⟨Z563,Z1404,(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨(R Z776 u95 95),(R u98 Z1730 98),Z2948,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4144 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u109 Z2103 109),Z3536⟩,⟨(R u1 Z411 1),Z1229,(R u109 Z2309 109),Z3823⟩,⟨Z618,Z1433,(R Z2642 u123 123),Z3948⟩,⟨Z821,(R Z1794 u103 103),(R (R Z3092 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4160 u117 117),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3585⟩,⟨Z486,Z1286,(R u109 Z2357 109),Z3873⟩,⟨(R u109 Z660 109),Z1490,Z2691,Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R u63 (R u61 Z3139 61) 63),(R Z4060 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1179 u95 95),Z2224,Z3644⟩,⟨Z542,(R (R Z1366 u31 31) u59 59),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3909⟩,⟨(R Z720 u94 94),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2878,Z3991⟩,⟨Z941,(R u98 Z1942 98),Z3328,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z984 18),Z2053,Z3464⟩,⟨(R Z351 u103 103),Z1214,Z2262,Z3761⟩,⟨(R Z590 u16 16),Z1418,(R (R Z2615 u55 55) u59 59),Z3936⟩,⟨Z808,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,Z1057,(R u34 Z2122 34),Z3543⟩,⟨(R u1 Z423 1),Z1235,(R (R u109 Z2325 109) u125 125),Z3831⟩,⟨Z632,Z1439,Z2647,Z3954⟩,⟨Z825,(R u34 Z1802 34),Z3111,Z4046⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4164 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,Z2170,Z3615⟩,⟨Z512,(R u18 Z1299 18),Z2368,Z3895⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R u61 Z2709 61),(R Z3976 u117 117)⟩,⟨(R u82 Z906 82),(R u109 Z1887 109),(R u61 Z3186 61),(R Z4064 u126 126)⟩⟩,⟨⟨(R u39 Z309 39),Z1184,Z2231,Z3686⟩,⟨Z547,Z1375,(R Z2485 u128 128),(R Z3913 u117 117)⟩,⟨Z724,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z3999⟩,⟨Z952,(R u39 Z1965 39),Z3339,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,Z2011,Z3397⟩,⟨(R u39 Z318 39),Z1196,Z2247,Z3716⟩,⟨Z556,(R (R Z1393 u95 95) u123 123),(R Z2539 u117 117),Z3918⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R Z2909 u128 128),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),(R Z2058 u103 103),Z3493⟩,⟨(R Z378 u16 16),Z1222,Z2269,Z3787⟩,⟨Z605,Z1425,Z2624,Z3941⟩,⟨Z813,(R u39 Z1751 39),Z2990,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4153 u117 117),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1081 18),(R u34 Z2134 34),Z3572⟩,⟨(R u65 Z446 65),Z1268,Z2341,Z3854⟩,⟨Z652,Z1446,Z2673,(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),(R Z3121 u123 123),Z4051⟩⟩,⟨⟨Z244,Z1156,(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨Z524,(R u82 Z1322 82),(R u127 Z2418 127),Z3900⟩,⟨(R Z694 u16 16),Z1513,Z2795,Z3982⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4102 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,(R u39 Z2020 39),Z3441⟩,⟨Z331,Z1201,Z2254,Z3724⟩,⟨Z560,Z1399,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨(R Z773 u95 95),(R u98 (R u65 Z1695 65) 98),(R u61 Z2918 61),Z4012⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R Z2089 u45 45),Z3500⟩,⟨Z403,Z1226,Z2275,Z3799⟩,⟨Z615,Z1429,Z2633,Z3945⟩,⟨Z817,Z1780,(R Z3016 u126 126),Z4037⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4157 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1093 18),(R u98 Z2148 98),Z3579⟩,⟨(R u65 Z452 65),Z1280,Z2345,Z3864⟩,⟨(R u109 Z657 109),(R u61 Z1457 61),Z2681,Z3965⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R u63 (R u61 Z3128 61) 63),Z4057⟩⟩,⟨⟨Z287,Z1171,(R Z2221 u123 123),Z3637⟩,⟨Z531,Z1349,Z2435,Z3904⟩,⟨Z710,Z1606,(R u127 Z2850 127),Z3986⟩,⟨Z934,(R u98 Z1932 98),Z3324,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4118,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z974 18),Z2031,Z3460⟩,⟨(R Z348 u103 103),Z1211,Z2258,Z3756⟩,⟨Z564,Z1407,(R u98 (R u82 Z2587 82) 98),Z3931⟩,⟨Z804,(R u98 Z1732 98),(R (R Z2959 u123 123) u125 125),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z2106,Z3539⟩,⟨(R u1 Z414 1),Z1230,(R u109 Z2315 109),Z3826⟩,⟨Z619,Z1436,(R Z2644 u123 123),Z3950⟩,⟨Z822,(R Z1795 u103 103),(R (R Z3093 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4161 u117 117) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),(R u98 Z2158 98),Z3587⟩,⟨Z497,Z1288,(R u109 Z2359 109),Z3874⟩,⟨(R u109 Z663 109),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2693,Z3972⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R u61 Z3183 61),Z4061⟩⟩,⟨⟨(R Z298 u66 66),(R Z1180 u95 95),Z2228,Z3680⟩,⟨Z543,(R (R Z1367 u31 31) u59 59),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3910⟩,⟨(R Z721 u94 94),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3992⟩,⟨Z948,(R u98 Z1943 98),Z3333,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4122,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z985 18),Z2054,Z3465⟩,⟨(R Z352 u103 103),Z1215,Z2265,Z3762⟩,⟨Z597,Z1420,(R (R Z2619 u55 55) u59 59),Z3937⟩,⟨Z809,(R u98 Z1739 98),Z2965,Z4025⟩⟩,⟨⟨⟨Z173,Z4149,Z173,Z173⟩,Z1063,(R u34 Z2125 34),Z3546⟩,⟨(R u1 Z424 1),Z1260,(R (R u109 Z2326 109) u125 125),Z3832⟩,⟨(R Z643 u45 45),Z1440,Z2652,(R Z3956 u117 117)⟩,⟨Z826,(R u34 Z1803 34),Z3113,Z4047⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1150 u31 31),Z2179,Z3616⟩,⟨Z513,(R u18 Z1302 18),Z2370,Z3896⟩,⟨Z677,Z1501,(R u61 Z2720 61),Z3977⟩,⟨(R u82 Z907 82),(R (R Z1901 u103 103) u117 117),(R u61 Z3187 61),Z4066⟩⟩,⟨⟨(R u39 Z310 39),Z1187,Z2233,Z3688⟩,⟨Z548,Z1381,(R Z2486 u128 128),Z3914⟩,⟨Z735,(R (R Z1657 u95 95) u128 128),Z2891,Z4000⟩,⟨Z953,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3341,(R Z4093 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
