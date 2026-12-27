import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 56630151028807) (lf 13724904574675183108148)) (node (node (lf 1140973575) (lf 548922) (lf 1140973575) (lf 1140973575)) (lf 792729753094504590) (lf 13893189774) (lf 3391763)) (node (node (lf 5838921751) (lf 933978) (lf 5838921751) (lf 5838921751)) (lf 16443154611) (lf 16711885015) (lf 3260741)) (node (lf 6375563279) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3539321))) (node (node (node (lf 1543626759) (lf 13825064995) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 127007486173319) (lf 13872496542763149099064)) (node (node (lf 783705509597364358) (lf 12885729344) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446953) (lf 50033618214931) (lf 3522847)) (node (node (lf 84628054252200188107210772) (lf 16107044970) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107859607) (lf 12765570287405265141786) (lf 3408215)) (node (lf 35736342732817) (lf 106115557073053) (lf 136904835915945) (lf 10939924496))) (node (node (node (lf 22541666230281) (lf 16643981347) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664843) (lf 15638012041) (lf 1941693)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 14832836821) (lf 3457327)) (node (lf 3959660571) (lf 66524816023605) (lf 778327) (lf 3342691)) (node (lf 1400995) (lf 11806492703664302850080) (lf 62129722712109) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 136351119769646) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 6241755211) (lf 3227907)) (node (node (lf 10182981059645553156114) (lf 131955220676686) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3440955)) (node (lf 85837127663781805736280076) (lf 136902151184565) (lf 860261) (lf 3342701)) (node (lf 56628540153895) (lf 1663171) (lf 13577380161132188991536) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 47834057990151) (lf 16443416757)) (node (node (lf 3154239499) (lf 737338) (lf 3154239499) (lf 3154239499)) (lf 96218677297294) (lf 7583948873) (lf 3277077)) (node (node (lf 100615582834823) (lf 868453) (lf 100615582834823) (lf 100615582834823)) (lf 12685058197) (lf 16711885013) (lf 3211591)) (node (lf 1288081172622163982) (lf 35738222026805) (lf 66528037642343) (lf 3359103))) (node (node (node (lf 4764917767) (lf 737315) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 1646665) (lf 136905641107641)) (node (node (lf 97316511015053) (lf 131954281152576) (lf 97316511015053) (lf 97316511015053)) (lf 97318524526737) (lf 963886882651390098) (lf 3260709)) (node (node (lf 101715094462601) (lf 136355548954736) (lf 101715094462601) (lf 101715094462601)) (lf 101167352135830) (lf 1567303803253391388) (lf 3539287)) (node (lf 106113677893777) (lf 12684992669) (lf 8855486620552901755048) (lf 105562780467216))) (node (node (node (lf 756688309946753158) (lf 105564793733166) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417261) (lf 58829979623499) (lf 16443482301)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 8855234388183685070992) (lf 1761367) (lf 3162419)) (node (lf 6107127827) (lf 66524279021593) (lf 14765719712) (lf 3457383)) (node (lf 1417379) (lf 106115288670369) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 14832738507) (lf 3350935)) (node (node (lf 1677910035) (lf 14362124374) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 118761685827734) (lf 3244349)) (node (lf 121508719730829) (lf 136902151184537) (lf 1908965) (lf 3482023)) (node (lf 56628540137479) (lf 1646787) (lf 16175169712) (lf 10940022812)))) (node (node (node (node (lf 1597579) (lf 12215148598) (lf 1597579) (lf 1597579)) (lf 3288670217) (lf 98531217785703672605851654) (lf 70926621122617)) (node (node (lf 5301985295) (lf 868410) (lf 5301985295) (lf 5301985295)) (lf 35737416622121) (lf 7583899665) (lf 3522841)) (node (node (lf 819738705199775878) (lf 933989) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772796967) (lf 14564270233) (lf 3440975)) (node (lf 2214830105) (lf 33539064438813) (lf 66528037642313) (lf 3473791))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 729161) (lf 136905573990584)) (node (node (lf 720655664502898824) (lf 13826023502) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783057) (lf 5704933397) (lf 3211559)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 14832738461) (lf 3490139)) (node (lf 12953329817) (lf 70922862567481) (lf 59930564976683) (lf 9664413712))) (node (node (node (lf 1006739467) (lf 117659421818926) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 99740291179273090748661770) (lf 25636634718)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 47834326425623) (lf 3408183)) (node (lf 50031738707987) (lf 101717107974297) (lf 14765719712) (lf 3228009)) (node (lf 1876137) (lf 106115489988768) (lf 70926084186217) (lf 13087473688))) (node (node (node (lf 7453250302387237781643) (lf 12214640694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 25841409253391) (lf 1062970472097464460) (lf 3514795)) (node (node (lf 5838675991) (lf 131955757547606) (lf 5838675991) (lf 5838675991)) (lf 7852171315) (lf 48934106603545) (lf 3375425)) (node (lf 8117414157133615939724) (lf 9150418326558640242840) (lf 57731273252903) (lf 3178869)) (node (lf 100617059377319) (lf 1745097) (lf 63228563054643) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 113812943986823) (lf 66527500640313)) (node (node (lf 113809185431687) (lf 13087801408) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 63227757764691) (lf 3408159)) (node (node (lf 963870385950048390) (lf 15435907174) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396146674501828646) (lf 50033349713947) (lf 3293521)) (node (lf 4362346521) (lf 11658617006051033448476) (lf 136905372803303) (lf 3309953))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 15638012103) (lf 2007277)) (node (node (lf 792721505079361672) (lf 1597530) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607917) (lf 14564368595) (lf 3309867)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 6376087639) (lf 3318163)) (node (lf 352291) (lf 11806208974138999439392) (lf 1630362445917274154) (lf 9664544784))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 112163810721930) (lf 1729453183464243264)) (node (node (lf 7748434236364146507923) (lf 13825253454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 12617996332616565440534) (lf 3522871)) (node (lf 1286173) (lf 136902151184567) (lf 1035953273856082082) (lf 3391851)) (node (lf 1026919682631073954) (lf 614467) (lf 7584194609) (lf 10201374744))) (node (node (node (lf 774704907479523466) (lf 131953610063926) (lf 774704907479523466) (lf 774704907479523466)) (lf 1360112928808026126) (lf 12322848423038629232654) (lf 3391755)) (node (node (lf 5838659603) (lf 1876058) (lf 5838659603) (lf 5838659603)) (lf 7852236853) (lf 66526426767385) (lf 3547567)) (node (lf 2214813711) (lf 33539064422427) (lf 1612345298024710182) (lf 3252619)) (node (lf 100617059360903) (lf 1876181) (lf 1666395090623021106) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469851164) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 56630687899719) (lf 13724918087123332661300)) (node (node (lf 3154255887) (lf 1597498) (lf 3154255887) (lf 3154255887)) (lf 96768768688294) (lf 13893157006) (lf 3424531)) (node (node (lf 47832446984199) (lf 16643981402) (lf 47832446984199) (lf 47832446984199)) (lf 12685090997) (lf 14564384921) (lf 3293509)) (node (lf 1288047087359016974) (lf 1414163272302936090) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 2617368583) (lf 13825761358) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 7896134315035445444742) (lf 13872528070709319761976)) (node (node (lf 927820697673220230) (lf 15369502784) (lf 927820697673220230) (lf 927820697673220230)) (lf 62126769446929) (lf 63228026183699) (lf 3178789)) (node (node (lf 84628054252200188107210760) (lf 933994) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 100617327796375) (lf 1810525) (lf 3424599)) (node (lf 88521223381137) (lf 12953559213) (lf 136905372803273) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 16644333688) (lf 40133852274697) (lf 40133852274697)) (lf 95669055742114) (lf 1044953874296258696) (lf 1810621)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 16443449557) (lf 3506479)) (node (lf 6107144219) (lf 35737953443865) (lf 778319) (lf 3359079)) (node (lf 1466531) (lf 106115557171377) (lf 13429734148748914294828) (lf 10200834072))) (node (node (node (lf 11476770955) (lf 12214288438) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 7315497035) (lf 3260675)) (node (node (lf 99516339658901) (lf 13825359950) (lf 99516339658901) (lf 99516339658901)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3473723)) (node (lf 121506572230797) (lf 136901614280857) (lf 893029) (lf 3285391)) (node (lf 30239724199943) (lf 1728707) (lf 132507057856689) (lf 10201481240)))) (node (node (node (node (lf 1597575) (lf 11677319203) (lf 1597575) (lf 1597575)) (lf 3825541159) (lf 56630151012359) (lf 1117027413064843444)) (node (node (lf 5301723147) (lf 827450) (lf 5301723147) (lf 5301723147)) (lf 1450033) (lf 5302198289) (lf 3293461)) (node (node (lf 118209782161559) (lf 1876074) (lf 118209782161559) (lf 118209782161559)) (lf 16443220149) (lf 14564368537) (lf 3342663)) (node (lf 1288081172622131214) (lf 35738222026797) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 4765048839) (lf 1335386) (lf 4765048839) (lf 4765048839)) (lf 32438747504683) (lf 598087) (lf 136904835801273)) (node (node (lf 88520417992841) (lf 12885835840) (lf 88520417992841) (lf 88520417992841)) (lf 132503030849709) (lf 116562394103954) (lf 3309861)) (node (node (lf 101715631349897) (lf 16643981426) (lf 101715631349897) (lf 101715631349897)) (lf 101167352037526) (lf 1810645) (lf 3391835)) (node (lf 10805813393) (lf 1581121) (lf 9150634525732254580904) (lf 13087408144))) (node (node (node (lf 900812294115631238) (lf 11677491246) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 58829979639883) (lf 15906611389)) (node (node (lf 82814444134824463330082835) (lf 16107724912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827363070096) (lf 48934106587207) (lf 3277107)) (node (lf 3959644171) (lf 94300641436780481776877608) (lf 14765719712) (lf 3506535)) (node (lf 1482915) (lf 869298094524989600) (lf 15906480301) (lf 10201022488))) (node (node (node (lf 11476885643) (lf 113261912113206) (lf 11476885643) (lf 11476885643)) (lf 26941189349415) (lf 15906480331) (lf 3416479)) (node (node (lf 47830433718291) (lf 15369683030) (lf 47830433718291) (lf 47830433718291)) (lf 3825639475) (lf 118211594469526) (lf 3277117)) (node (lf 6936696433977169445004) (lf 136901614182553) (lf 1941733) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 16175136944) (lf 95667980976156)))) (node (node (node (node (lf 1335443) (lf 475171) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 98531217821732469624815622) (lf 66528306077753)) (node (node (lf 81605370723237347941498886) (lf 16107044922) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688745) (lf 1513271052682756168) (lf 3391773)) (node (node (lf 963853893275631750) (lf 1876082) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772796951) (lf 16711884953) (lf 3457359)) (node (lf 2214830097) (lf 35738221977629) (lf 66528037642281) (lf 3506559))) (node (node (node (lf 10134610055) (lf 15436374118) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 860233) (lf 1121530463204868280)) (node (node (lf 792713258540826760) (lf 14362001475) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607919) (lf 5973385237) (lf 3309863)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 1810589) (lf 3539291)) (node (lf 12953329809) (lf 70922862567473) (lf 58830516477995) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 11677679662) (lf 1812062219) (lf 1812062219)) (lf 3288702989) (lf 99740291233316286277107722) (lf 8658034801)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 12617996333166656897094) (lf 3424567)) (node (lf 50031738707979) (lf 136901614297269) (lf 1859683) (lf 3309929)) (node (lf 1482925) (lf 106115221553312) (lf 7584194665) (lf 113259898847256))) (node (node (node (lf 15944059559947) (lf 15369420854) (lf 15944059559947) (lf 15944059559947)) (lf 1360113478899417126) (lf 1695823) (lf 3547567)) (node (node (lf 47830433718279) (lf 14362230870) (lf 47830433718279) (lf 47830433718279)) (lf 4094107701) (lf 66526426882121) (lf 3440961)) (node (lf 8117414155484147122316) (lf 9150449853405299277976) (lf 1612345848116297798) (lf 3277173)) (node (lf 127005338443943) (lf 1876169) (lf 1666395641519816786) (lf 10469531676)))) (node (node (node (node (lf 1006706695) (lf 1597475) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 127008023060679) (lf 13872528070710125199448)) (node (node (lf 113811198713999) (lf 113262583201856) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605713) (lf 63228026200147) (lf 3440927)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3162451)) (node (lf 4362346513) (lf 11658630518499183001628) (lf 132506789404873) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 13490512009) (lf 2007261)) (node (node (lf 1204243) (lf 1876035) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 14832804051) (lf 3359023)) (node (lf 1269787) (lf 31339772715033) (lf 6376087631) (lf 3514795)) (node (lf 417827) (lf 11806492703664571351088) (lf 1630361895557480490) (lf 131951059927056))) (node (node (node (lf 5033385995) (lf 11677810734) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 113263322349706) (lf 3162371)) (node (node (lf 15944596496403) (lf 15369617486) (lf 15944596496403) (lf 15944596496403)) (lf 63225610002451) (lf 119311441748167) (lf 3211577)) (node (lf 51131384569869) (lf 136901614297257) (lf 125359560868002) (lf 3457387)) (node (lf 1368103) (lf 680003) (lf 8657969257) (lf 15369175064))) (node (node (node (lf 918828891648401546) (lf 12214747190) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 113813078204559) (lf 3457291)) (node (node (lf 47832446984211) (lf 15435874394) (lf 47832446984211) (lf 47832446984211)) (lf 12416622771) (lf 14564384981) (lf 3178821)) (node (lf 2214780943) (lf 32439015923739) (lf 128108608413863) (lf 3375481)) (node (lf 127005875364007) (lf 1026937276964864194) (lf 2007157) (lf 10469720092))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 47833655336967) (lf 16712114389)) (node (node (lf 5301739535) (lf 13825065018) (lf 5301739535) (lf 5301739535)) (lf 96768768688270) (lf 113813011087502) (lf 3490067)) (node (node (lf 100615582834835) (lf 15435874405) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 136903762043081) (lf 3342661)) (node (lf 10551960966120767406094) (lf 1414162721943142426) (lf 127008761233574) (lf 3219847))) (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 8486430125394151096454) (lf 136905641238745)) (node (node (lf 1140957193) (lf 126456722931776) (lf 1140957193) (lf 1140957193)) (lf 91882494582086001678942224) (lf 102157552558725185994768402) (lf 3195173)) (node (node (lf 101715094462613) (lf 16643981418) (lf 101715094462613) (lf 101715094462613)) (lf 828762948696850582) (lf 51133398294557) (lf 3473751)) (node (lf 106113677893785) (lf 12953559197) (lf 136905372803241) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 94569476931722) (lf 1663051) (lf 16443613405)) (node (node (lf 3422773267) (lf 868419) (lf 3422773267) (lf 3422773267)) (lf 7084346957107568115856) (lf 14564368533) (lf 3522863)) (node (lf 50031738724379) (lf 66524816023593) (lf 14832836769) (lf 3408231)) (node (lf 1859747) (lf 106115557171361) (lf 16175177933) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 105565330604086) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 893005) (lf 3293443)) (node (node (lf 954862087519248530) (lf 136353267253326) (lf 954862087519248530) (lf 954862087519248530)) (lf 100617462112403) (lf 972895731106496662) (lf 3506491)) (node (lf 121506572181645) (lf 106115288604825) (lf 958565) (lf 3375473)) (node (lf 56628540203047) (lf 1859779) (lf 16175169768) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 56630687883271) (lf 2039929)) (node (node (lf 3154239495) (lf 1876026) (lf 3154239495) (lf 3154239495)) (lf 35737416622125) (lf 7583948817) (lf 3375385)) (node (node (lf 118209782145171) (lf 16107044965) (lf 118209782145171) (lf 118209782145171)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3293515)) (node (lf 1288081172219478030) (lf 35738222026781) (lf 62129454243881) (lf 3408255))) (node (node (node (lf 79187223900077411688054791) (lf 1335397) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 25841543503883) (lf 5973286983) (lf 136905574121688)) (node (node (lf 97317584773263) (lf 136352327729216) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783081) (lf 6241820755) (lf 3326245)) (node (lf 119309428007049) (lf 100617260679318) (lf 14832803997) (lf 3440987)) (node (lf 12953329821) (lf 35738222010417) (lf 9150666052578913616040) (lf 113259361976336))) (node (node (node (lf 900812294652502150) (lf 13087653934) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 50033081278475) (lf 134156258083004)) (node (node (lf 10134659219) (lf 933955) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 48934106587159) (lf 3309875)) (node (lf 6107127819) (lf 94300641436780481642561560) (lf 1802400) (lf 3539303)) (node (lf 1417385) (lf 106115490054320) (lf 1080994217999302828) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 26941189349391) (lf 15906611405) (lf 3449251)) (node (node (lf 1677910023) (lf 126458199326806) (lf 1677910023) (lf 1677910023)) (lf 4094074931) (lf 1777753) (lf 3309885)) (node (lf 8117288054694580748428) (lf 7084382990303170461848) (lf 2007269) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 1745091) (lf 132506990739632) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 1335354) (lf 1597587) (lf 1597587)) (lf 7046897705) (lf 118211393167559) (lf 66528305946681)) (node (node (lf 96216999387275) (lf 933946) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 1728595) (lf 3490077)) (node (node (lf 963870386017198226) (lf 16643981413) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339772698647) (lf 136903761928345) (lf 3490127)) (node (lf 4362346525) (lf 35738221912093) (lf 108807751456828358694338600) (lf 3539327))) (node (node (node (lf 11208351879) (lf 868387) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 598025) (lf 136904768684216)) (node (node (lf 792721505079378060) (lf 14362894422) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030849681) (lf 7852499029) (lf 3162411)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 14832803997) (lf 3178845)) (node (lf 864779649611399312) (lf 70922862534705) (lf 1630362445917470794) (lf 15369109520))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 113813212455051) (lf 8658034753)) (node (node (lf 14161207443) (lf 117661569302606) (lf 14161207443) (lf 14161207443)) (lf 63225475784723) (lf 12617996333166656897046) (lf 3473719)) (node (lf 10470252690) (lf 106115288719529) (lf 63229100089443) (lf 3342697)) (node (lf 1876141) (lf 1597507) (lf 62129722695729) (lf 117657945423896))) (node (node (node (lf 24740957921293) (lf 126456051843126) (lf 24740957921293) (lf 24740957921293)) (lf 1360113478899417102) (lf 5302214727) (lf 3383707)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 66526426882073) (lf 3506497)) (node (lf 8117414157133615890572) (lf 33539064487979) (lf 1612345848116297766) (lf 3309941)) (node (lf 100616656707719) (lf 1745101) (lf 1666395641519816754) (lf 13087506460)))) (node (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 127008023109831) (lf 13872528070710125199416)) (node (node (lf 113811198697611) (lf 117660629778496) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446957) (lf 63227623530515) (lf 3473695)) (node (node (lf 84626873552489231146975240) (lf 15435972710) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3277139)) (node (lf 18143888220177) (lf 106115557138589) (lf 132506789404841) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 933923) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 15638143177) (lf 2007229)) (node (node (lf 1812111379) (lf 1597541) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 16443416787) (lf 3408175)) (node (lf 1946378259) (lf 66524279136281) (lf 778331) (lf 3162467)) (node (lf 811043) (lf 11806492703664571351072) (lf 1941613) (lf 9664610320))) (node (node (node (lf 5033517067) (lf 131953073193006) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 1679437) (lf 3187075)) (node (node (lf 29139004497941) (lf 126457662455886) (lf 29139004497941) (lf 29139004497941)) (lf 63225878437907) (lf 119311441748119) (lf 3359035)) (node (lf 85837127537679366701088780) (lf 136901614297241) (lf 1876069) (lf 3178861)) (node (lf 30239724216359) (lf 811075) (lf 70926084153393) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 13893189830) (lf 3244303)) (node (node (lf 3691175943) (lf 868442) (lf 3691175943) (lf 3691175943)) (lf 12685058227) (lf 136903762043093) (lf 3195205)) (node (lf 1812127759) (lf 11584825526706189451290) (lf 127558852821190) (lf 3424633)) (node (lf 127005338427527) (lf 1630279) (lf 66528306159701) (lf 10469810204))))) (node (node (node (node (node (lf 1204359) (lf 10469916700) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 56630687948871) (lf 16712114357)) (node (node (lf 43433863553039) (lf 14362001466) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 7583948877) (lf 3178773)) (node (node (lf 118207768879251) (lf 15436914790) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 136903762043033) (lf 3162439)) (node (lf 1288081172622163990) (lf 1548349) (lf 1908841) (lf 3416479))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 8486466154191170060422) (lf 136905641238713)) (node (node (lf 82208726765350394861289480) (lf 12885770304) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751783085) (lf 117661972979906) (lf 3227941)) (node (node (lf 119307817394327) (lf 16107061360) (lf 119307817394327) (lf 119307817394327)) (lf 101167352135846) (lf 51133398229021) (lf 3490135)) (node (lf 10805813401) (lf 12685058205) (lf 136904835670185) (lf 9664151568))) (node (node (node (lf 110512261243017) (lf 11677417518) (lf 110512261243017) (lf 110512261243017)) (lf 95668988559498) (lf 50033081294923) (lf 16443613373)) (node (node (lf 5570256915) (lf 1597546) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497320616) (lf 14832803989) (lf 3211569)) (node (lf 3959644179) (lf 66524816023577) (lf 1802456) (lf 3424615)) (node (lf 10773348927599370633250) (lf 106115557105825) (lf 16175177901) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 15906349229) (lf 7315628109) (lf 3326211)) (node (node (lf 1237015) (lf 14362034262) (lf 1237015) (lf 1237015)) (lf 98968060313746) (lf 118761685926038) (lf 3522875)) (node (lf 121508719730837) (lf 136902151184553) (lf 1876195) (lf 3457393)) (node (lf 56628003266567) (lf 11953940565911115726914) (lf 132506990739632) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 98530627489893313900199942) (lf 70926621122665)) (node (node (lf 5301723143) (lf 15435874362) (lf 5301723143) (lf 5301723143)) (lf 26941189365777) (lf 7583932433) (lf 3424537)) (node (node (lf 118209782145159) (lf 16108003440) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 16711885001) (lf 3342667)) (node (lf 1318945) (lf 33539064504349) (lf 66527500754985) (lf 3441023))) (node (node (node (lf 9597689991) (lf 1876131) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 7047028807) (lf 136905574121656)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 7852433491) (lf 3162407)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1810637) (lf 3473755)) (node (lf 10805780625) (lf 35738222010401) (lf 59930565173291) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 58829979607051) (lf 1056863)) (node (node (lf 12013707411) (lf 1597554) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 48934106488855) (lf 3359031)) (node (lf 6107389979) (lf 106115288719541) (lf 1769632) (lf 3211625)) (node (lf 1482921) (lf 106115490054304) (lf 1974385) (lf 10201096216))) (node (node (node (lf 13624500363) (lf 12214550582) (lf 13624500363) (lf 13624500363)) (lf 26941189316623) (lf 15906480269) (lf 3482023)) (node (node (lf 3691192343) (lf 14362165334) (lf 3691192343) (lf 3691192343)) (lf 3557187605) (lf 66526426882133) (lf 3350935)) (node (lf 8117414157133615939732) (lf 9150449853405433594024) (lf 1892455) (lf 3506547)) (node (lf 88859811120682653817520134) (lf 1679561) (lf 64329148424243) (lf 10469457948)))) (node (node (node (node (lf 873787397950750854) (lf 12885426211) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653543) (lf 127007486189767) (lf 70926621024313)) (node (node (lf 113809185431691) (lf 16643981370) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 50033618231379) (lf 3359007)) (node (node (lf 963870386017198214) (lf 16644874360) (lf 963870386017198214) (lf 963870386017198214)) (lf 30239992635415) (lf 9150562459341049888920) (lf 3211601)) (node (lf 2214797329) (lf 11658630518499585720364) (lf 108807751488355205353373736) (lf 3277185))) (node (node (node (lf 13355835527) (lf 1335402) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 14564270279) (lf 1121530463204868280)) (node (node (lf 792721505079378056) (lf 737347) (lf 792721505079378056) (lf 792721505079378056)) (lf 106114751766673) (lf 7852433429) (lf 3244331)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 14832738461) (lf 3244381)) (node (lf 319523) (lf 70922862534689) (lf 1630362445917470762) (lf 126453501706256))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 927853687049044106) (lf 8657969217)) (node (node (lf 14161436819) (lf 13825163342) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 12617996333166656798742) (lf 3506487)) (node (lf 10470252682) (lf 106115288719513) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 1876149) (lf 581699) (lf 8657969261) (lf 10201284632))) (node (node (node (lf 86321394720907) (lf 12214681654) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 43435743043599) (lf 3424519)) (node (node (lf 3691175955) (lf 827482) (lf 3691175955) (lf 3691175955)) (lf 4094074901) (lf 66526426865689) (lf 3522881)) (node (lf 2214813719) (lf 33539064487963) (lf 1612345848116068390) (lf 3342709)) (node (lf 127005875314855) (lf 1876173) (lf 1666395641519685682) (lf 113260167282716)))) (node (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 118211393151111) (lf 13872528070710125068344)) (node (node (lf 113811198697607) (lf 12885639232) (lf 113811198697607) (lf 113811198697607)) (lf 35737416572945) (lf 63228026216531) (lf 3490079)) (node (node (lf 84628054144109948558278664) (lf 136354877866086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3359063)) (node (lf 35736342732825) (lf 12953559221) (lf 136904835915977) (lf 9663963152))) (node (node (node (lf 13745036271623) (lf 1335410) (lf 13745036271623) (lf 13745036271623)) (lf 90068884532266470469812234) (lf 14564270217) (lf 1941725)) (node (node (lf 1812127763) (lf 1876163) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 14295916693) (lf 3440943)) (node (lf 1946378251) (lf 35737953542169) (lf 6376054863) (lf 3309923)) (node (lf 1368227) (lf 11806492703664571285536) (lf 62129722712141) (lf 136349106503696))) (node (node (node (lf 80396297311661228071944203) (lf 11677876270) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12685025453) (lf 630859) (lf 3195139)) (node (node (lf 46731190542357) (lf 13825294414) (lf 46731190542357) (lf 46731190542357)) (lf 92484965266054652776169490) (lf 119311441649815) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 106115288703129) (lf 827491) (lf 3244397)) (node (lf 56628003282983) (lf 1630403) (lf 8657969201) (lf 10201415704))) (node (node (node (lf 1140973579) (lf 12885426234) (lf 1140973579) (lf 1140973579)) (lf 97318524477583) (lf 113813011087502) (lf 3457297)) (node (node (lf 5838659591) (lf 16107044954) (lf 5838659591) (lf 5838659591)) (lf 12148170901) (lf 14564384969) (lf 3227973)) (node (lf 6375563287) (lf 1414163272303001642) (lf 127558852821158) (lf 3449251)) (node (lf 127005875298439) (lf 47834058006599) (lf 66528306159669) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24b614c82a31091 0x24b43d182970f51 0xf5c1ee8572925b 0x6dc0de8574925f) (w 0x24ce04182749263 0x1a5a3a1c78b0e85 0x24d637886978f16 0x1d1c49bc77f0d7d)) (q (w 0x24ee3c586f09273 0x61a49ec935077d 0x26c240493f829e 0x1bde33986f69283) (w 0x1a7c1e086710de9 0x1df63bf877c8deb 0x1bce1e0861d0de6 0x1aea4a1c0330905))) (q (q (w 0x162430d46bb8f16 0x23ec0a7888e928b 0x19d43c48650928f 0x25263c5877a8ceb) (w 0x1dea4a5c78b0f11 0x25142b9894d8e86 0x1e2c36e494f8b12 0x1c0c39c86aa8dbb)) (q (w 0x1d224a8c3e7038e 0x25562bc89538cde 0x1dea4abc0830f6d 0x2566328894b9296) (w 0x2524367495b928a 0x2576270847c9293 0x11f24afc3fd08f9 0x86c2d64961883a)))) (q (q (q (w 0x2596034848292c7 0x120a350c6730d41 0x79413940998132 0x25a601a848292cf) (w 0x19424b5c2970781 0x1a7c338896d8f26 0x1b043b4869c92df 0x25ce1c6880492e3)) (q (w 0x1fea4bac3fd0905 0xca24bbc3bd071a 0x76c196497981ce 0x25f60a7818892f7) (w 0x1eda4bfc23504e9 0x1b224c0c7af083a 0x71c17086a30f06 0x1b2619c831885c3))) (q (q (w 0x260e21c857b0b55 0x6224c2c45508f9 0x1b74378498792e2 0x262e0d8854c9313) (w 0x16644c6c1fb0afd 0x22a44248865114a 0x24d40c5498f915a 0x14442a74991877e)) (q (w 0x2656289854e9327 0x18da389c7690e25 0x15b448b83690a26 0xafc1e949978ad2) (w 0x1c5639d87149333 0x1b92336c66d0da5 0x1e1c36f499b8ce2 0x1cc24cfc699133b))))) (q (q (q (q (w 0x20ac00b499b9336 0x206400b482b9172 0x205400b48199132 0x1e3c32848159106) (w 0xfec297854c8f1f 0x26862a785110a16 0x14bc4d1c52b07f5 0x22e447c89a0934b)) (q (w 0x26a633786c0934f 0x5560ab800d02a9 0x55e1fd882f002d 0x1bc4367c78b0d9d) (w 0x26ae33886d6905f 0x1c8a4d6c69f063a 0x26be34d87238efe 0x1e2c38f49b189ae))) (q (q (w 0x19b434d49b38ef6 0x21a44088016936b 0x26de3b487909023 0x9dc4dcc6510d82) (w 0x1b1633986c49377 0xf42388c7230e21 0x26fe1d189bd854e 0x2274436833911e9)) (q (w 0x270e0fd832c9383 0x18ba4e2c6710d3d 0x24ec38f49c78442 0x1b6c3c286a48e3f) (w 0x21cc4d049c9838e 0xa9c0ec49cb90d2 0x9dc33886c2939b 0x209c0ec46718d3e)))) (q (q (q (w 0x1bec1f3482791d6 0x71c33486ac939f 0x1ab615689cc8cd3 0x27360df81c30659) (w 0x27461ef83e309d5 0x1b424e9c2b30799 0x1e1c39549d5933a 0x151a4ecc72113af)) (q (w 0x18d42d189db934a 0x277e20e848293bb 0x22b24f0c65511e9 0x1a724f1c6530cae) (w 0x166447649e58e26 0x17142f449e791e2 0x7cc2ce858293d3 0x27b64a9872493d7))) (q (q (w 0x27424149ef8aee 0x1b4e49b86d293e3 0x18d4185822103b1 0x269249bc25f0c62) (w 0xae41e849f38b36 0x70c19349f58746 0x144c4cb8937037e 0x6c41e783d30c1a)) (q (w 0x59c072493786ae 0x2142184c309098e 0x1a405044c78a82 0x109a4fbc48308fa) (w 0x1a740c549f987be 0x62a360c6c10cde 0x33418449fb9362 0x150429e88e68613)))))) (q (q (q (q (q (w 0x27fe0fd828893fb 0x120c240842700de 0x127c47d4a01813a 0x24ec3c44a03923a) (w 0x20023c4c651077e 0x225249dc88f071a 0x1612502c807071a 0xa0a503c3df07ca)) (q (w 0x282615585e904ba 0x15da505c53d1205 0x1bd40c54a0d8b12 0x203442680168deb) (w 0x27444e68016901b 0x22c44118016939b 0xbfe17f80e49047 0x80a360c6c104ed))) (q (q (w 0xc041734203837e 0x7c41568286941f 0x284e0a088009423 0x1cec3c94a15911e) (w 0x62a34fc69f0f27 0x15b43174a1792de 0x10f42f54a198ad2 0x19be33787669437)) (q (w 0x17aa3abc78b0ead 0x74c1b847678b0e 0xa541e0478b839a 0x1db63bf876c943b) (w 0xdba50fc41f0905 0x13921b7c1cd03a6 0x11f2272c3df07c6 0x23ea510c3df07c2)))) (q (q (q (w 0x1b42511c86f03ca 0x1dec3114a258f0e 0x28a601d8482944f 0xe02515c6f10779) (w 0x28be1de8a2d9312 0x196a369c6d304f1 0xc3518a318f06 0x8bc11b8a33838e)) (q (w 0x28d62fe861e846f 0x17a251bc7870ed5 0x8d413c4a398516 0x249419c88a69477) (w 0x197432d8002947b 0x19764ce87448cb7 0x1af251fc2590489 0x290e36f8a418f0e))) (q (q (w 0x291619b83390fc9 0x2182523c9890705 0xe12524c897046a 0x79413c4a4b85b2) (w 0x19ce33986e6949b 0x1562373c1e50af1 0xf022acc1c50ace 0x16245134a4f8672)) (q (w 0x29462c48622944f 0xa22529c5fb0be9 0xc6252ac1db0452 0x120446a4a5793aa) (w 0x226419c88d294b3 0x2976261860a94b7 0x1d6a3b5ca410ed5 0x97c142475b8ed2))))) (q (q (q (q (w 0x85c142425b84b6 0x298616c838094bf 0x1d62531c2350b71 0x299e3688a658f0e) (w 0xe0a534c3550799 0x19ae33583870dbe 0x179236fc67306fd 0x29043ac4a6b8b36)) (q (w 0x1c6e3c1871a8eb3 0x1eea520c5870ae5 0x9a414b885d052a 0x29463278a5094db) (w 0xfea537c33d1159 0x13ac273841509f6 0x29ce29e889e94e3 0x29d627f841509d1))) (q (q (w 0x29de25c84bb0a8d 0xfea3a3c77f0e8d 0x12343d44a798982 0xb2a53ec8a914f7) (w 0x8842d542cb83a6 0xfea53fc5e50bd2 0x13aa540c4fb09fe 0x143c1fd4a83883e)) (q (w 0x2896512872a950b 0xcb251cc5bd1471 0x7341b94a87859a 0x2a2e54085469513) (w 0x15d2546c23510fd 0xfea4a6ca51129a 0x15544534a8f8976 0x275418d4a91914a)))) (q (q (q (w 0x18c411285a893ab 0x1d6c2dc4a938c5a 0x2a5e019847e952b 0xcb419482190405) (w 0x1f443e280169533 0x292c16c89d48f8b 0xf4c18183d093ab 0xc51886fa9537)) (q (w 0x10c01f86fb87ce 0x48409180df01b6 0xb5c5194a31833a 0x145c2a74a9d859e) (w 0x2a861f783f5153f 0x292a551c5870c5d 0x97c1e74a439486 0xa2c2f64a4b87a6))) (q (q (w 0x2a9e2c68574954b 0x1fe2554c43d0a9d 0x108a555c8e7028a 0x8943184aad886e) (w 0x20bc1e04aaf8c5a 0x20c3d2482f8636 0x26bc26a4845908a 0x2ace15882849563)) (q (w 0x2ad62a080f1030d 0xca255bc34f0d59 0x1ab63568ab705ca 0x153255bc7870d31) (w 0x252c30f4ab98366 0x275c3c6461f8ca2 0x2aee328851b1297 0x2af602083490245))))))) (q (q (q (q (q (q (w 0xb6428e8a250635 0x113437d4a25893e 0x267c1c14447888e 0x2b060a08ab5157f) (w 0x62a561c50109cd 0x132562c31b136a 0x17aa018c0310876 0x2adc3954ac78b32)) (q (w 0x53c28f893f156f 0x128424b86fa9593 0x144428583fa9597 0x188c1458766959b) (w 0x2a123b3c3470782 0x50c28f4a858a12 0x61a568c44b159f 0x64c3e04ad38282))) (q (q (w 0xbc0264ad58f36 0xa22026c0b9016a 0xd44fb4a5f94be 0x1a7c0c44ad78906) (w 0x1bbc387469f8ca2 0x114600184510cce 0x1c3e3e383470c45 0xc6c4d5c9ab0e4d)) (q (w 0x2b6e4b7818695b3 0x61c56ec9b50635 0x2b860428a1695bf 0x2b8e26a89af0315) (w 0x4044d8c9b1030d 0x7dc2ce857e95cb 0x2ba610b820295cf 0x1c9a575c3a5079d)))) (q (q (q (w 0x135c3c9c6510f26 0x2bbe4b7893e95db 0xf9a578c78d0ca1 0x40457647058e0a) (w 0x19444db874895db 0x1d2642e85890ae6 0x1c9a4dbc1b11341 0x6bc2a74af38e76)) (q (w 0x2bde339879495eb 0x1b6257cc651070a 0xc6c3ca86d98df2 0x50c3f54afb8ca2) (w 0x138c01d84e695fb 0x120401b847c95ff 0x2a0c20f8a969603 0x2c0e0d883ce952f))) (q (q (w 0x151a582c18f0a99 0xafc1e64b0789da 0x2c2e36c831e9613 0x2bfe57f842509c5) (w 0x109e23e8b01084d 0x151a586c5011525 0xe41014b0f8a02 0x61a588c3270652)) (q (w 0x11b42a34b138202 0x2c5e24687a2962b 0x24b41a381af0f8d 0x1d943bd85e10c46) (w 0x16242b94b199092 0x2c7639184d49637 0x18d258fc0d50651 0x2c862d0857f0432))))) (q (q (q (q (w 0x1684591c1f70afd 0x1bfe37f83e6964b 0x15f42bf803d0845 0x10862108584964f) (w 0x258e2be89630b09 0xe12594c5990c59 0x86c2d44b2b829e 0x2cbe0848328965b)) (q (w 0x147a598c1ab0f45 0x2cc42a84b33829e 0x1c0c1f34b31891a 0x1e463c886508e07) (w 0x15cc2bc820d0b2d 0x1cc639d8730966b 0x290257bcaf70ca1 0x1c9c39d85e50e96))) (q (q (w 0x2906080831a8e4f 0x2bfa3a4c74910b1 0x2bdc1c04b3789f6 0x2cee1c383cc9673) (w 0x147259ec4ed0a9d 0x153a4a5c6511296 0x138a59fc54d0982 0x16642f24b41883a)) (q (w 0x1cac0a1851c9687 0x1cae328878d0f0e 0x134a3c6c1db0ae9 0x2140c449b39366) (w 0xf025a3c143168b 0xd643184b49866e 0x15661f285589697 0xb9a067c0cf05fd)))) (q (q (q (w 0x6fc10042e78386 0xbfe1f184a88403 0x156a254c56d0c15 0xf7c211455b838a) (w 0x12ae1f184aa8847 0x912121c1c10485 0xf8c25342458382 0x8160df8204894f)) (q (w 0x1092305c5691305 0x704123442587be 0x11661f08458848f 0x115a2e6c56b0b99) (w 0xf8422d445787c2 0x16a62b485a888b7 0x16aa2d6c5690b59 0x70c50745ab8ad2))) (q (q (w 0x283e2b68a5c9307 0x2ab251fc1c1147d 0x6e411e4a5d87be 0x25163298944847b) (w 0x104a300c5650c01 0xf64229441387ae 0x8fe0dc823e88a7 0x165a2cac5610b29)) (q (w 0x159430145978ac2 0xb8e0dd82e28c07 0x7aa16fc1bb05bd 0x158c2e141eb836e) (w 0x12961ed84a48b87 0x7ba11dc1b90475 0x6dc0f641ef836e 0x10461eb841083db)))))) (q (q (q (q (q (w 0x155a207c3d7081d 0x14f449f4557837a 0x253e329894e927f 0x1ab2170c1bb05c1) (w 0xf6422846ad8026 0x28060088a0088a3 0x8da538c9d114e1 0xf6422342378372)) (q (w 0x2ab61ed8aca888f 0x24fa4eeca1913b9 0x19940014acb832e 0x199e33380028ccb) (w 0xa32fc65f0005 0x198c00146618cc2 0xb633b802c8007 0x17a331c67b00bd))) (q (q (w 0x1a14065405f8cf2 0x19e634080ca8cef 0x71a065c6830195 0x1a940e3467b8d46) (w 0x1a0e35381c68d03 0x71a342c6a9038d 0x1bf41f341c78d56 0xf9e38083e68d47)) (q (w 0x1962328c7950ca1 0x1e6432c46a58f2e 0x1a4e3c386928cb3 0x19e202fc78700bd) (w 0x1dfc34746798f0e 0xb63bf802c8d1f 0x19fa065c77f0195 0x1da4331467f8ed2)))) (q (q (q (w 0x1a5639d86948cc7 0x1a4233bc73b0ced 0x1e0c39e46918df2 0x1aa63c187068d4f) (w 0x1ad2355c7830d5d 0x1e1432f46af8f06 0x1a063c286808cbf 0x1d42351c7850d45)) (q (w 0x1de433046b58ef2 0x1a0e3bc86828cc3 0xa37cc7790dfd 0x1d8c34240038ec6) (w 0xf9e3b183e68d0b 0x1c32345c7390d15 0x1ce438c46fd8e72 0x199639c86648dff))) (q (q (w 0x199a380c7390e05 0x6fc00b46678dde 0x72e0e58016837f 0x5a0e2c1c5002d) (w 0x70c00b41c18382 0x7260e480168387 0x5a377c81d002d 0x20cc00b4703905a)) (q (w 0x1c3641f80168e0f 0x5a38cc83b002d 0x210c00b47398fd2 0x1cf641b80168e77) (w 0x76200bc7a1002d 0x3c0ec40098012 0x4e00981d8801f 0x155a0ecc81f03b1))))) (q (q (q (q (w 0x156a2abc55f07ba 0x86c305455b8ace 0x7161f281c48c17 0x1c0a1eac3d50ddd) (w 0x22fc0ec46ef917a 0x1c0e461870683b3 0x1c62383c8cf0e19 0x1fd439c470d9196)) (q (w 0x1ce6469873a8e33 0x5a39dc8c70e79 0x150458940178f56 0x1d4629e8ac88e7b) (w 0x2b023b1c0051401 0x150457647698322 0x1dfe29c8a248ef3 0x1c023c1c9ed0ae5))) (q (q (w 0x4a3c2c4f309de 0x11a42a34787861a 0x13b4281870e8f2b 0x13640be84788e1f) (w 0x275c39187130a42 0x1e5e578878f0f22 0xe023ccc9b31289 0x16ac2f547a1933a)) (q (w 0x3c00481c28fd3 0x1f1c0a78ab4903b 0x153240fc18f034e 0x148c2a6482d8a62) (w 0x20de29e88529067 0x2aea41dc38d0779 0x14bc2a3483f8896 0x22fe1a383c09087)))) (q (q (q (w 0x26ce00380d51531 0x1b32500c6750de1 0x3c426a46cd8cca 0x1a6255dc793144b) (w 0x1c4423c47a18f42 0x2b060a1873c8e23 0x622564c5c514fd 0x50c4f2c47913ca)) (q (w 0x6b43d187eb010a 0x1162576c18f0366 0x120c23e8b1380d2 0x2d3e2228480969b) (w 0xffe20483ff0df5 0xbfa58bc1b3162d 0x6ac2a64b5181aa 0xf025aac53116a7))) (q (q (w 0x8c41704b579402 0x4c004880c96b3 0x50c55a480d801e 0x6b43e387eb16b7) (w 0x2c725aec18f0362 0x2cea58ec69b09ea 0x85c1934b3b865e 0x2d8637b83bc96bf)) (q (w 0x1d2a5b1c32f079d 0x101c2b9851b0e62 0xd9c4064b658896 0xef25b3c85706c2) (w 0x2adc28e4a019402 0x1f1c0a18ab516d3 0x21225b5c18f0362 0x215c4d14b17962e)))))))) (q (q (q (q (q (q (q (w 0x27e424149a3909a 0x11645b6c069000a 0x151a5b8c42716df 0x1c7c1e04b739346) (w 0x13d41a380f109aa 0x69c49688490f8e 0x1c7e0c781ab035a 0x11dc22384f309a5)) (q (w 0x2b6c0c480f901fe 0x14844b68af3138a 0x6125bacaf113ae 0xb6456f4185935e) (w 0x2d740788b1c95bf 0x2c760d887c7093e 0x1d4a5bbc9a30a99 0x65c57147538e02))) (q (q (w 0x2aea5bcc4f501e2 0x50c5ba4abb89da 0x202c42a81a70fd6 0x21434f4b75831e) (w 0x16d43ad872496f7 0x112c203855509a6 0xe345004b7d893e 0x2dfe0cb8ab49403)) (q (w 0x1a5c3be86f10ecd 0x13ec2634b818d36 0x3c45588ab4898f 0x1fac0a08b449563) (w 0x63c0d981ad0f46 0xf3c12f82c89707 0x50c5584b8587a6 0x217438f8ab18fd6)))) (q (q (q (w 0x1faa38fc49f031e 0x1c7c5c0881f1402 0x2c744248347108e 0x2ddc429871f831e) (w 0x13ec28588510f8e 0x215c1fd8b7309da 0x207e42f8861109a 0xfec40f84c70a8d)) (q (w 0x131e4d1884d10ae 0x285a40fc49f10a1 0x14245b949a381e2 0x213442b83fb098e) (w 0x26ce06b89b2898f 0x1f1a500cb470f45 0x69c424892d117e 0x22fe0d5818f035a))) (q (q (w 0x13aa421c843098d 0x215c4064b47806e 0x2dce0ed857e901b 0x1c2a5bbc5550b69) (w 0x14dc1fd470b8cce 0x19a43b045358a6a 0x138c06a84aa8a6f 0x166c2be4b8189d2)) (q (w 0x2e2616183d0970f 0x17925c5c41b0af9 0x8423c4b8d8872 0x115a5c7c40909ae) (w 0xff4274445788d6 0x119c23085b49723 0x1ad635a875e9727 0x4d25cac6690ea9))))) (q (q (q (q (w 0x10e42bf4135819e 0x1bc41e04b978b0a 0x2e6e0d6854c9733 0x134a5cec0ff088d) (w 0xa740e34b9f880e 0x4dc18481389743 0x140c2a44309879e 0x2e8e27f854e8a93)) (q (w 0x2e961f8841b1701 0x17da5d3c4ff0a8d 0x127c3954ba9892a 0x1cac5d188508e57) (w 0x269429987eb10a6 0x215c426854d0a46 0x17fc5d04ba390be 0x28d430f83c10e02))) (q (q (w 0x2c641a385930b22 0x202c42588551092 0x1e3c3be8675031e 0x2d122c9c6510dee) (w 0x14943d1814316d2 0x69c5ba81af0fd6 0x21844288517093e 0x28d626383f5031e)) (q (w 0x27143878b831091 0x211c3c7896d0efa 0x21842e285e50b0e 0x1c3c2ea83c0908f) (w 0x63c4248593068e 0x1df428187c709da 0x164e32886f70f1e 0x1fac2c981b31401)))) (q (q (q (w 0x19444e286f7117e 0x28d4423885d12da 0x131c22e88531086 0x2e8c0c7886110be) (w 0x144438f87c68b27 0x214c430854709da 0x164c5d1885f10a2 0x2b422c9c593174e)) (q (w 0x1fac291896d0e62 0x216c2c988530a66 0x4e406680e48b27 0x1adc11e40cd826e) (w 0xd641e640e58d06 0x15f401e82008e1f 0xbec173471f8afe 0x18c2421c32d0656))) (q (q (w 0xfea423c32f09da 0x13f41fd4a018b46 0x167c2be4a358a0a 0x2da62cf8b8a9633) (w 0x2dd62be8437164d 0x143628a850d07f5 0x145630383530c5d 0x2e0e33d86af0475)) (q (w 0x2e2e3c7876d0be5 0x18d25d0cb211019 0x148c2a34ba386b6 0xfc41fa84c6974f) (w 0x2eb62348b0e9757 0x20325d7c9a5161d 0x2e825d8c3a70752 0x2e044284ba18b8e)))))) (q (q (q (q (q (w 0x2bf25d9c3fd080e 0x127c2908afd9662 0x214c42d844b10be 0x2cc64268857134a) (w 0x1cc45988b0f10a1 0x215c4d2859312da 0x16642cf885d109a 0x2e842f24b318b26)) (q (w 0x2bf25d0c62d0c0e 0x127c41f85210a46 0x25b45d0885d0e62 0x214c2258b3110be) (w 0x164c426855b10b6 0x21445d28bae95fb 0x164c426885715fa 0x2cd435a85c295fb))) (q (q (w 0x10cc23285d3049e 0x29942b985b50b76 0x2ecc3c78af10e8e 0x2eac57e88590aaa) (w 0x183442a885b0896 0x174e42f88530b26 0x1f1a35ac49f173d 0x214424f85131576)) (q (w 0x174c2c98abb8a02 0x1ad22c9c85310be 0x3bc0c345d38f26 0x2bf6222895e8f27) (w 0x18ba598c1770a39 0x10742be4b9f8bf6 0x11f421b84269743 0xff42aa85729767)))) (q (q (q (w 0xa9434086c6976b 0x107c4a184e8854b 0x16942cc82028d8f 0x2ede0298a329287) (w 0xfc45dcc4151701 0x2ef635187089777 0x2efe1d1839f1019 0x2f0614e82a10cd1)) (q (w 0x2f0e2c781e10ae9 0x15ca5e2c1010315 0xd41004bc787fa 0x161c14585e09793) (w 0xf3a5e5c62f079a 0x1f42414bcd86b2 0x29e62348a78979f 0x139a5e8c43908f9))) (q (q (w 0x2c4c2414bd3821a 0x24fa589c41d12c2 0x10545a64bd58202 0x53c28e4bd787de) (w 0x2a3e2348a8e97b3 0xb7a4acc9590c45 0x10cc2b942df8d96 0x10860ff84208d97)) (q (w 0x2d025edc4b90955 0x2f7620e84e901aa 0x2f7e2be843d12c5 0x18d25f0caf30edd) (w 0x2c625f1c5a106d6 0x85c1004b19882e 0x2f9e24f84d497cb 0x111420e881f0a41))))) (q (q (q (q (w 0x134a40fc4810906 0x127c5714be9893e 0x19d45134ae381e2 0x146c4ec84d8944f) (w 0x105436389f697d7 0x16140568ad697db 0x266e4cd838297df 0xff442c85550e91)) (q (w 0x164c4278483103e 0x1fac0a1818900fa 0x26942a6818f117e 0x1bdc42e884d10ae) (w 0x25b439886510d42 0x2d323a4cabb10c2 0x22fe1f7881f886e 0x164c427885b0e92))) (q (q (w 0xc9a3a4c85f10a6 0x1e244244abb859a 0x18943268387177e 0x17940c7828b0442) (w 0x26942e2854d0bd2 0x213442b850f150a 0x10745f78482977f 0x12a43264bef8bd2)) (q (w 0x6bc16281d304be 0x2fbc4288517163a 0x17a42f28a7f0442 0x26942e2854d0ab6) (w 0x213442b8bab098e 0x2efc4308593109e 0x213c3a488bf10be 0x2142263c8530b26)))) (q (q (q (w 0x1cc4567472b8e56 0x105423e844512da 0x1fac4d2852310a6 0x215c26385470a66) (w 0x1cac2c9884f109a 0x1fac42f852310a6 0x131e26385470a66 0x2d9c31785e30799)) (q (w 0x164e31c85c70c82 0x18da395c6070c61 0x2d9c40687498c0e 0x17942f585c7057e) (w 0x2034303862e959f 0x2eae15c82bf16ce 0x1dfa5b5c49f16d5 0x2c5a3bfc0f5028a))) (q (q (w 0x269258bc4c70cae 0x2efe2a7854d0a1e 0x213c42b884d162e 0x2c5e263865310c2) (w 0x21725f7c0ef1589 0x15543c14b17962e 0x216442d84070d6a 0x217c2f285870b32)) (q (w 0x2a1428085c510a2 0x1e0e42b884d09da 0x168c2f286450c59 0x151c5f8c9a510b3) (w 0x215c426878317e7 0x29a3c1c84f10a6 0x19a42098075003e 0x1a8c38283490e12))))))) (q (q (q (q (q (q (w 0x17ec292848b0c42 0x2034326851f05d2 0x275c3be867f15da 0x88415c83c70ade) (w 0x1a6c34e844b0516 0x216c2f48a7f0d32 0x50c22e85c5168a 0x1fac3d18a81010a)) (q (w 0x6b40d988510f8e 0x15340c78b1d0362 0x161c21e89a510be 0x212c42a8857109a) (w 0x218432a88491016 0x217a209c4ed098e 0x1954424854d163a 0x2a04428863f098e))) (q (q (w 0x213420985e50b8a 0x216a209c86110ae 0x2d1434c89d715a2 0x148c3f587a30286) (w 0x151c0c781ad0366 0x195442484130a9e 0x213c429878310c2 0xe0a209cb17098e)) (q (w 0x11b42f247838ce6 0x1cac406480b87f6 0x16942f482b916ce 0x1faa2c9cacf0b26) (w 0x2892425c1ad16d6 0x213e5ae869b0e46 0x18943268bb11561 0x17142f485e50442)))) (q (q (q (w 0x213c424865710ba 0x217c2a6849f031e 0x144c4d288510f8e 0x21342878a850a02) (w 0x13b442984c710ae 0x107456b8584909f 0x17142ad8a7f10ab 0x217c58e88511502)) (q (w 0x6cc4298857109a 0x104c329885d0a9a 0x213c43086551092 0x213445f89a5098e) (w 0x2142427c41310ae 0x214c42f8bbb1096 0x148c209884f0a9e 0x151c4268857134a))) (q (q (w 0x216442e484b909e 0x269442588490cae 0x213c2a3884d10ae 0x2bf426b484b898e) (w 0x1a6c4eb87230a3e 0x13d45ae80f10d32 0x1f1c0a18bed10a2 0x195442481b10366)) (q (w 0x14cc3f5884b10c2 0x131c2a38523134a 0x215c427854f10a6 0x15f2209c413109a) (w 0xb7432d44c78b32 0x212e1b386348fd7 0x1792426c6650ee9 0xc2c317484f8c4a))))) (q (q (q (q (w 0x10f411085ac90a7 0x21660a2851c90af 0x216e01c80d5037d 0x8fa430c41f09d1) (w 0x1e92357c67b0d5e 0x2ac64358a25891a 0xa12567c34710f9 0x2742404ad78452)) (q (w 0x51c0a5866695db 0xa34148867a962f 0x2d7629a8546963b 0xef25b3c4650b85) (w 0x71a5b5c389067e 0x20425d8c28d0522 0x20464398013001e 0x2f9601a827f17c9))) (q (q (w 0x20425f6c2b30505 0x27424248118012 0x2fde25c82fe97eb 0x2fe652f82050511) (w 0xa225fdc0c905c1 0x27ea5fec287147e 0x7cc2bf49fb81e2 0x2d4625c8b5097ff)) (q (w 0x1c4620387110d69 0x300629089d909a5 0xf3a408c8731021 0x2b32601c39d06be) (w 0xe741e74c0596aa 0x89c220804c980f 0x86c102404d8172 0x30260f98282844f)))) (q (q (q (w 0x622512ca2510f1 0xa22605c1430a7a 0x1d1c2ba4c0d83b6 0x30461308078981f) (w 0x13a2319c5fb0c65 0x17a2609c4e310b6 0x291c1df4c158556 0x20be19b882e982f)) (q (w 0x70a5edcbdb09d1 0x10dc2124c1981a6 0x28ca60dc4eb09ce 0x193c4174c1d849a) (w 0x307e0fd832a905f 0x30860e081bf0511 0x120420e806f17f1 0x86c1004c238906))) (q (q (w 0x13a2612c57d0b0a 0x309e20f8a830972 0x9d252bca570701 0x1d642dc4a439486) (w 0x30a620e85848eb3 0xca2615c41d1849 0x80c0e7821905ce 0x77c5194c2d9086)) (q (w 0xa643d34c2f83ce 0x30ce16c85f69863 0x103a61aca19122d 0x17da5dec3d7177a) (w 0x1b141394c37946e 0x30ee16c83189873 0x159c2b48ba1120d 0x2d2614b8b48987b)))))) (q (q (q (q (q (w 0x28ca26dc4db0905 0x243a1eec3dd0abe 0x30fe2b4856b0bca 0x310621e843909d1) (w 0x1d12621c1e50aad 0xf141b64c4594ca 0x311e3188aaf0606 0x16125c8c4ed1721)) (q (w 0x2aea624c035006e 0x9cc1bf8abb83b6 0x15fa625c6c50ce6 0x20b45664c4d8b32) (w 0x1a8c38b8492989f 0x314620b89a48e2f 0x1162629c1db150d 0x10e44fc4c5588d2))) (q (q (w 0x316621b89f898af 0x1d603980751465 0x179262dc5550be9 0x12343d34c5d8b46) (w 0x20c3d64c5f910a 0x26e413c4c618122 0x31960488a1698c7 0x13524ddc1e51375)) (q (w 0x5043fb4c678202 0x2012635c88518d3 0x1942636c8930282 0x24444d46df8dbe) (w 0x8ec33286b898df 0x1ef415888aa98e3 0x3c004870698e7 0xa9c0044c759226)))) (q (q (q (w 0xa9c40e4c77855a 0x2440a4c79855a 0xa0a63dc88d001e 0x3c00481c1037e) (w 0x4c63d4c7d83b2 0x31f60098c7c98f7 0x206263fc4bb0955 0x123444d4c818026)) (q (w 0x3c6404c838f52 0x227a640c8a30012 0x2e5c2114c858896 0x2294203889c8847) (w 0x87410c8282990f 0x322e25d82fe9913 0x16aa60ac5c71829 0x12344424c8d9882))) (q (q (w 0x317e62f8892991f 0xcb2648ca810a9d 0xd9c0044c9383f2 0x18ac5d04c9586c2) (w 0x155443a4c9797ba 0x326e0ce87a49933 0x32763ce848d1009 0xa1a64fc36707a5)) (q (w 0x152a650cc4903fa 0xe41434ca38a26 0x10f45964ca58066 0x153a653c62f0c62) (w 0x19c1224ca9831e 0x7346448cab850e 0x1782644c21d0432 0x6cc2a74cad8b12))))) (q (q (q (q (w 0x32c62cc85e6995f 0x17ac322821d0c6d 0x147a659c5a50bca 0x1c2124cb58896) (w 0x16b265bc4ab1702 0x18ac1128cb9887a 0x32f611a85b69977 0x254265fc5a10afd)) (q (w 0x1c12020c0430082 0x153a660c6690922 0x11a45a64cc38362 0x1932662c42713f2) (w 0xc9a663c5350752 0x25543c84cc986b2 0x127c5f549558aaa 0x225c27a87ca9997))) (q (q (w 0x333e24f8858999b 0xf4a668c3590c69 0x33561568cd386aa 0x335e18080d705cd) (w 0xc9a66cc63b0a8d 0x335c1944cdb8602 0x335e1ac8b4b09ce 0x3376271843915fd)) (q (w 0x337e15383a30799 0xb9a670c0670505 0x338e195832701a6 0xfd429585cd0c99) (w 0x308e04e8c2299cb 0x153a670cce1050d 0x97c3264ce7959a 0x2f842fc4ce98bd2)))) (q (q (q (w 0xa1a5f0c49f17ce 0x1202675c2210436 0x33be1f78ced88b2 0x2c0a3c9c1910f25) (w 0x4c39d4cf186d2 0xd844858c95001e 0xae44084c9586ce 0x2444354cf3857e)) (q (w 0x33de240886a99eb 0x16ac21e84410271 0x11061f2855a8273 0x216a2adc4c913f9) (w 0x13745a8485b87c6 0x2cb62b48b2c96a3 0x29e2601c1a51805 0xf8c5474a7987c2))) (q (q (w 0x2cce29e8b32951f 0x319a40ec0131039 0x14e45f34c678a82 0x324e0878c9297cf) (w 0x2d12568c53b15a1 0x14f44be4b458a86 0x1ad629d86b492fb 0x2f125adc19116b5)) (q (w 0x6f41ee4bc58a82 0x174e29d85d287bb 0x31c2611c0051845 0x28646534c718372) (w 0x331e0ea8cc6994f 0x2e3a4adc65312b5 0x15045bc4b8f8a7e 0x300629c8c0096f3))))))))) (q (q (q (q (q (q (q (q (w 0x2b8a5f5c53917d5 0x6dc6174ae38a7a 0x27ee2a089fa985f 0x1e5a5b2c53f16c9) (w 0x19543b347978a86 0x45400381168ecf 0x45e0ec881c822b 0x2eea40ec53917d1)) (q (w 0x195c5a445058a0a 0x20fe29d883e9693 0x1c425d5c2b31755 0x14e466547118a7e) (w 0x2df629f8b7c97d3 0x24a665c38d0f11 0x31ea049c6610cfa 0xcc5a34661911a))) (q (q (w 0x2d1e0fc88428cfb 0x216263dc2b50bd5 0x15542ba4cf98a4a 0xf42bd822699f7) (w 0xd3c1cf83cc99fb 0x912680cc7d19ff 0x340e1418ce104ba 0x1c42682c34f0799)) (q (w 0x1c10147118896 0xbf4683cce305ce 0x15a42b585e69a13 0x109621284e89a17) (w 0xcaa686cd030bd1 0x7ec6534d0f8066 0x344e03784809a23 0x207268acd110655)))) (q (q (q (w 0x2e5c2d64d178e46 0x12343df4d198afe 0x347653c854c9a37 0x2a7e1f483ed153d) (w 0x165268fc6b103d5 0x85c6714595972a 0x348e60c83269a43 0x3c610c0131841)) (q (w 0xa9c15681d918ee 0x3c009873898ef 0x1612692c9170012 0x112c29044238846) (w 0x34a622585ba9a4f 0x139a695c5c70bd1 0xcc0514d2d897a 0x29a2697c28719c2))) (q (q (w 0x42c1944a69857e 0x34ce50d85469a63 0x2a022f9c49f0be5 0x86c6714d358a62) (w 0x34e601d81129a6f 0x34ee3de848d11c5 0x12443804d3d924e 0x3c00981c49a7f)) (q (w 0x34626a0c5670012 0x4c0df4d4383f6 0x351e0ec800f1a8b 0x151a6a4c6850dd5) (w 0xab41e64d4b950a 0x2f442d44d4d86ce 0x2ecc1ef847c97a3 0x353e2c4861c9767))))) (q (q (q (q (w 0xcaa6a8c2b50509 0x121c3824d538076 0x355627a8be6890f 0xa22687c0351a1d) (w 0x1a0468f4d5783f2 0x356e1108d189ab3 0xca25b2c49f16c9 0x7ec1934d5d821a)) (q (w 0x344e0338d129abf 0xc226b0c59d0bd5 0x6c41e9854b043e 0xd940d883d28613) (w 0x359616c831a9ac7 0x359e4b6871508f1 0x1f126b4c53d0fad 0x243ed800f0026))) (q (q (w 0x2439d4d6b8fb6 0x35b64858013001e 0x35be00980090381 0x4c00780091045) (w 0x794435482391b6 0x311465e4d7191ba 0x18ba622c1e50aea 0x15143184d738bc6)) (q (w 0xb941934d758c9a 0x35e60a087fa9aef 0x19c46bdc18912fa 0x2d962aa8b649afb) (w 0x25fa6bacd75079d 0x35d23acc2350eb2 0x33ca6b9c3cd1ae6 0x166438f4d75864e)))) (q (q (q (w 0x17d43b582729aff 0x1c0c2aa81e50ed7 0x35d418782d91afe 0x7640df8d410516) (w 0x205415c880d046a 0x3c0048c751ada 0x15b430381170026 0x2c244e98d730bf6)) (q (w 0x2e7a584c3cd0572 0x1db42ba85f50b0e 0x1b842aa81e512a6 0x35fc1bf87030dc6) (w 0xb641878269046a 0x2e7c5f6880c973f 0x70433083871ada 0x240df8d4118ea))) (q (q (w 0x183461a8013001e 0x2c241cf83a303b2 0x2e7c1938810973f 0x45c0098009037e) (w 0x7643068c35001e 0x2e7e584839f0746 0x2fb62b4856b0bc9 0x200a6b9c76d0d35)) (q (w 0xdfc1c082350282 0x191c2f64d75933a 0xafc58485a50c5e 0x1c444434647973e) (w 0x224444a888f1112 0x2c262aa88fa8e23 0x151a5cfc14f1af1 0x19826c0c62d0c8a)))))) (q (q (q (q (q (w 0x16f463e8593188a 0x178c2c383591022 0x166438185550c56 0x3c00980090e0e) (w 0xd842e38d6d0ad6 0xc622c9c64706ce 0x299e0f28cbd14ce 0xa0a622c44b0ea1)) (q (w 0x7040df880d1756 0x4c0ec800f0012 0xd9c1b0856b0b8e 0x299a5d5c5930c8e) (w 0x1984533c2d90aaa 0x2eac134871f0e06 0x246b687070b26 0x20446a0800f0026))) (q (q (w 0xcbc2b585bd0b8e 0x191c1b3835906c2 0x118c25787528b27 0x17d421782130b2e) (w 0x15d42bc85bb0bf2 0x155411a8a6704e6 0x1b543ad89531352 0xb6418c86d1146e)) (q (w 0x299e64a875383ca 0x1c0c5d5cc750cc2 0x18342e786ef07aa 0xd9c1ac8811065e) (w 0x31d21eac64706c2 0xcbc30685cf14ce 0xd841b383591022 0x22ec483888d0c8e)))) (q (q (q (w 0xd841ea80090aba 0x241a1eac64706ce 0x3c2ae88bb1756 0xcbc30685cf07aa) (w 0xd841b383591022 0x1d4c6b643d58c8e 0x22ec48386611226 0x173c1ea80130aba)) (q (w 0xd84408832f0c1a 0x35fc323835906ce 0xd9c6a0835904d2 0x31f21eac64706c2) (w 0x2034159855d9a16 0x191c1b3836107aa 0x191e04388e287ab 0x1bbe08080ef0fa9))) (q (q (w 0x22ee431823510ed 0x164c1ea82b90bd1 0x5bc030807a87ab 0xf242a6406182ea) (w 0xd4122828480f7 0x26d43c9416f800a 0x1fba0bac14f1876 0x3c444345938286)) (q (w 0x3c44364a678f96 0x17aa5d5c6ef0f92 0x19042f3407b80f6 0x360e4b8897c8bcf) (w 0x3c00b4d8584ea 0x4c00487029b0f 0x362e4838d89801e 0x1ec6c6c63f0bc9))))) (q (q (q (q (w 0x1ec2f383cc80f7 0x1e4430b85748bcf 0x363e35f89a90e8e 0x17926c8c8370825) (w 0x36561e78d938c82 0x17d461d86130ae9 0x1afc51b866d0e8e 0x15540f282730d7a)) (q (w 0x240c47d823505b2 0x23f4480888910de 0x365e1cf83ce8c27 0x8d43e586610362) (w 0x79419e8d8f04e6 0x1af44ce8b2a9b1f 0x225c52482d904e6 0x363e0f285551b1e))) (q (q (w 0xcf41e781b10fbd 0x36666b68925073e 0x6c41e7839f1b11 0x241c48f833d0fba) (w 0x31d60098c749b13 0x1f8c0d883cf073e 0x363c489892b067a 0x36126c4cd991b12)) (q (w 0xe7c1e7818f108a 0x218c43b8cf3046a 0x33ce15982c30516 0x1e743db81e502e9) (w 0x3614041879b0f7a 0x20c0f286c09b1f 0x1f2c3d3888f01de 0x366411a8d8e9b33)))) (q (q (q (w 0x36540c781b1035a 0xacc6c88d890586 0x179c14582bf0572 0x2b126c7c3d500f6) (w 0x6c43ef80ef0106 0xe7c16c83cf031e 0x35b449188910f72 0x14f46798d891b1e)) (q (w 0xf5438f8d910c26 0xafc145807b0882 0x179c15982b90586 0xb74251867899e7) (w 0x30bc33cc0db01d2 0x35f434c822b0466 0x14f40418c0b1b0a 0x6b43ef814f1006))) (q (q (w 0xe7c1e7818f0362 0x248c48c87b905d2 0x35f66b68909118a 0x12042de84450b71) (w 0x25fc03e8c610bca 0xe1437189a90eb6 0xa2c6be8235029e 0xacc6c882b90586)) (q (w 0x35f603d85e7057e 0x128c0f381df046d 0x26a42fc827704ea 0x302c34c869d146e) (w 0x1fbc2aa82e90106 0x22043d3888f0cc2 0x35f444888951116 0x34241e7818f035a))))))) (q (q (q (q (q (q (w 0xb0c1458b11059a 0xafc1598d910572 0x302a0f3c07b0bce 0x6b43f780830ce2) (w 0x19841cf83cf031e 0x360c13b46718f4e 0x248c40e88ee9a13 0x26743918385046a)) (q (w 0x1ee26bec6bd0d7e 0x9cc6c1c2350106 0x15ac4ed84ed1afa 0x31842f2841d082e) (w 0xff40c7814f1a12 0x76c338857d07be 0xacc6c884410afe 0xa2c15f82c30572))) (q (q (w 0x1ec6ca807b0bce 0x44c26287868ce3 0x151c21b84df0a2e 0x17942b5863f0c72) (w 0xca46c983cf0362 0x15f40ff8671059a 0x11041ea81e70afe 0x1ec2f382bf0572)) (q (w 0xe946bc838283cf 0xb3458844c5870e 0x50446b83851742 0x35ec3fd89fd0a86) (w 0x13141e7818f035a 0x1af4361899d138a 0x1ec411a808312fe 0x36440f388fd1112)))) (q (q (q (w 0xafc145807b0882 0x1ee2f382b30586 0x33ca0f3c0831b09 0x30e4328407b80f6) (w 0x31e06385f8898b 0x151a2f3c54313c9 0x24423c46718a66 0x40418e4787880e)) (q (w 0x9cc02a8c1c93cb 0x5043c94c3984ee 0x342614b83be99e7 0x35e619b81990779) (w 0x71a6bec2d7063d 0x36162b2820b05ea 0x1b02425c5a11095 0x63c1e74d898122))) (q (q (w 0x30ce24f8c329b1f 0x364e2b685690c59 0x24b6536892d1151 0x25fc43b81e51231) (w 0x19544944d9584ee 0x22d45664d9b8cae 0x140c47587f90a62 0x2c410f82c69b3b)) (q (w 0xce45ab40b5816a 0x367e15883d096af 0x36861b1836b1045 0x2a226d1c2b707a1) (w 0x266c28f4a8983a6 0x21b45d58ade9337 0x3696041818895bf 0x8d40f34da7829e))))) (q (q (q (q (w 0x26340fd8d5a9b53 0x9d401181ee9ab7 0x9c0f64dab84e6 0x15fc6758d189b5b) (w 0x19ec3558daa99d7 0x36be03e8b4e9b57 0x36c61ba85d50b6d 0x16da6d9c3870795)) (q (w 0x2741424db58eb6 0x36e662484229b6f 0x2b6a6ddc14b0cb5 0x144c3184dbd9756) (w 0x32fe0f98cbe9b7f 0x15323c1c7830ca1 0xaac4134dc1834e 0x5fc1c04dc3855e))) (q (q (w 0x30142a7417f9aca 0x6543d787f9180b 0x26526e2c18f0336 0xef43ea8dc7831e) (w 0x5dc1de4dc99af2 0x19d459c8afb0de2 0x1b3c36e817e9b97 0x23ac6e2417f85b2)) (q (w 0x37160cc87d5116a 0x239c4fe814f1671 0x373e0ed831e9b9b 0x209a6e8c48d0f5d) (w 0x1f456b4dd38742 0x37560c4838315af 0xf4c1d08365104d 0x375e0d28c0307a2)))) (q (q (q (w 0x30226ecc07d050d 0x3752655c1f31956 0x18257bc96f15ee 0x1866038aa1060a) (w 0xf4454d8c9f1ba5 0xa9c4134dd3835a 0x37566eb8c03055a 0x375e1c1899f0319)) (q (w 0x64c3ea8c030ff1 0xa9c3d78827032e 0x239a6edc2ad0562 0xd843184ddd829e) (w 0x37862cd85ea9bbf 0x209a6f1c0fd0cb5 0x2b426f2c3a70752 0xd41134de7956e))) (q (q (w 0x37062998dc0844f 0x23ac6f4c1a71341 0x12bc3014deb916a 0x37be355867a9bdb) (w 0x151a651c1a71945 0xef44e08df18a26 0x5041c086dd0de2 0xe3443688f305b2)) (q (w 0x6bc2a84df3913a 0x19546f888f49beb 0x22746f587f91be6 0x69c2a84deb910e) (w 0x37ce16c88f29be3 0x2ea26fbc86d110e 0x24fc4734ba98bf6 0x23cc6b286d7138a)))))) (q (q (q (q (q (w 0x37ac3ea8bab066e 0x1b5e44e886d110e 0x209a516c1411459 0xaac15785a30e92) (w 0x270447889a50a26 0xefc1dc8657065e 0x227445a88eb0516 0x3f4028865a8e93)) (q (w 0x504569818901ee 0x27140b082530cf6 0xcc41c086e50d2a 0x22cc1df83bd066a) (w 0x2274436882511d2 0x17aa028c1410a46 0x23c44d281618b46 0x14432a865711ea))) (q (q (w 0x14cc3fc8a2d0e92 0x27f444e88b511d6 0xe3429987f880a3 0x33ca028c89d00a2) (w 0x1fe41c681410f42 0x27f402887d50a66 0x21b44438df70dae 0x14644e8dc5113a)) (q (w 0x2982129c2d91671 0x298234ac8f31556 0x18236bc6f10dba 0x2b7a030cdd5035a) (w 0x1f523a4c8f31316 0xcbc19e83cf0362 0x5044fe87488f43 0x376c15880610ff2)))) (q (q (q (w 0xab4413839f0f42 0x18643688f5054e 0x36f43a4c35f1605 0x1844fe85331556) (w 0xacc47886531bb6 0xab4413839f11ea 0x1860288887054e 0x2b7a4c5cadf11e5)) (q (w 0xcf4516c8f313fa 0x358c0a087d50322 0xe8c1d288270ff2 0x1444368887073e) (w 0x353a6dec06111ea 0x1e844c54dd58ca6 0x6c40c7886d11ea 0xf440d687f90282))) (q (q (w 0x221c02880611b7a 0x126c67c406193fa 0xe4424886690e0a 0x1a644ce89d714c2) (w 0x1fe456f8cf30676 0x6b44fe814f0faa 0x63c2e6845d19e2 0x19341e788f311ce)) (q (w 0xba41cf860706c2 0xac415387af104e 0x209447488b3055a 0x1e861ea88f110da) (w 0xe1c4368695110d 0x27144fe8cf28d2b 0x1fe443686950dca 0x209c6b187d51ba6))))) (q (q (q (q (w 0x1843d0839f0746 0x28b234ac051110e 0xf34678818f065e 0x1fe40a0869507a2) (w 0x221c03087a11ba6 0xe8c413469580a2 0xd9c2d386368f43 0xe7c1d18649104e)) (q (w 0x23ac45a89a50a1e 0x33e63038dde945b 0x23ac45a89a50a1e 0x337c197898a9b7b) (w 0x1f540c88dbd104e 0x2aac5168d4d19e2 0x221c4fe85330ff2 0x14634a806100a2))) (q (q (w 0x15d42bc842f0b2d 0x286c23683fa80c3 0x1342f646958bd2 0x9e40be831e809b) (w 0x36f611a88ee9317 0x19ec6ddc1471b75 0x376e07b8de29ba7 0x8cc0f181dd1539)) (q (w 0x2a142a74ddf8456 0x1b7e11a86de9bc7 0x15346f1c5311bc5 0x17d46f685f89bd7) (w 0x1a9c3bb85571bdb 0x1e82353c67b0cd2 0x22433247a1873e 0x8ac1394df9811a)))) (q (q (q (w 0xa545a987ae9bf7 0xe140c08a4c9bfb 0x267432888ef046a 0x1b5436886d91352) (w 0x19540f28df30d92 0x17ac4f9854c8303 0xa2c14b818f11e2 0x1b7437883bb077a)) (q (w 0x37dc477823506fe 0x23b432a88b511d6 0x23d444e89c10302 0x221c436805110a2) (w 0x1bc458283c08303 0x69c5d546d58d9e 0x195436a831b0a9a 0x37f443688f50a66))) (q (q (w 0xe343fc85331bee 0x221c44e89c10302 0x1a520c0c05110a2 0x26dc5d546d58982) (w 0x294a4f9c31b1383 0x36f41c24a4d8aa6 0x1b444f94a53933a 0x22d44758ddd14a6)) (q (w 0x1f524f9c85110da 0x23ac47a833d136e 0x6046fb89f3116a 0x606028886d110e) (w 0x372c0bf86f11b91 0x14cc651417f85b2 0x2bec6fe882e93e7 0x27cc3ea8bab0332)))))))) (q (q (q (q (q (q (q (w 0x5fc1c687f90a66 0x1fe20bfc86d05b2 0x2ca2417c1411b82 0x23b44f3857f149a) (w 0x1b840ed81e50eda 0x144c4178a6114ae 0x15324f3c8f105b2 0x29360d589f38a66)) (q (w 0x20c0a087af0ff2 0x2eac0cc8ac515be 0x2b7e43682d90faa 0xe343fc85331be1) (w 0x195c56f851313ce 0x5fe436817f0c9e 0x1fe41c689fd1671 0x22d447589a1034e))) (q (q (w 0x21b447982d9113a 0x8ac0e349e7905e 0xc5407b82731bf2 0x26a44e281870312) (w 0xed453086e30dca 0x279c32783b70762 0xcc419b87d5105e 0x22cc479817f066a)) (q (w 0x21b4443882511d2 0x22740c0805110a2 0x2eac6de89d482ff 0xb646e6838719e2) (w 0x37321d8cddd10da 0x1a9a1dac86d05b2 0x8d4115831f03ca 0x1a6c5218a370cda)))) (q (q (q (w 0x65c14c81830d32 0x2efa0c1c2d90106 0x60c3d783b78366 0x33c43ea8bab0676) (w 0xec41da838705e6 0x22d441288eb11d2 0x21b41ea88f10c1a 0x212c3d041839bba)) (q (w 0x2eac476851319e2 0xb6452b8d6503ca 0x377453086e10cda 0x28b42a843b190da) (w 0xed628981b119e2 0x61c3fc818f15d5 0xed43ea8bab0f26 0x1b944e283b1065e))) (q (q (w 0x193c6ee886d14c2 0x294c36843b18306 0x26a44bf86a6876b 0x20c14c8391146e) (w 0x1ebc3fc86990d3a 0x63c0d981ad030e 0x7941e7882511d2 0xc7c19782f30676)) (q (w 0x1f545d583b51aca 0x193c1d8838719e2 0x23c43068ddd0306 0x60e43682d907aa) (w 0x23ca1d8c6290a95 0x221c0c0817f0306 0x9d2028c05110a2 0xd6c413417f92e2))))) (q (q (q (q (w 0x1724500418186a6 0xdfa0c1c5e90bd6 0x329460c43b5846a 0x7ec60f832719c2) (w 0x1b4604187ae8b93 0x16da370c5550bf1 0xa0a417c37516ce 0x1932425cce1048a)) (q (w 0x110468c486d870e 0x27560288c8903f6 0x181c2d4843d0c61 0x89459149e78a2a) (w 0x14de29b85c29403 0x1e22516caab110d 0x77c29b4a43852e 0x32f42dd827308c6))) (q (q (w 0x2bc43c88a651352 0xe2c1c488f30aaa 0x173c41288e90f12 0x170a529c887046a) (w 0x16ec33484630ec2 0x29941698a57997a 0x23cc2aa8af10dbe 0x8d42e7882511d2)) (q (w 0x294c1468291110e 0x171c6b0882694a7 0x14543c4828b1962 0x37b2555c0510b32) (w 0x29942dd4adf8eee 0x182575c55515e2 0xc9a591c6690eaa 0x153a60cc2fd0606)))) (q (q (q (w 0x6bc2a68b3f0d2a 0x328e048897c8d2b 0x1ebc6dec1ab1bd5 0x22d44758da71b93) (w 0x2bde1458af69b97 0xd1c3fc8de90fa9 0x22d447583c11996 0x112c52c4dcd8caa)) (q (w 0xa141148aeb088a 0x25f403e8dcd0516 0x1954476896d138a 0x23cc443889d11ea) (w 0x178c180864c94b3 0x17241938ce31ab6 0xefc1e08387065e 0x27526adc98d03f6))) (q (q (w 0xa2c2e48d030bd2 0x7ec5cb89a51ab6 0x19d43788a590882 0x14445a88eb11de) (w 0x227447a865511ce 0x296632a867493ab 0x37346adcdf91761 0x271416982dd12fa)) (q (w 0x23a4459896d15f2 0x53c11a8655104a 0x2964378888711e6 0x23d44ea885111de) (w 0x210a4eac8e7113a 0x1f40738bfd001a 0x1fe252cc97d127e 0x53c6e58383071a)))))) (q (q (q (q (q (w 0x209c2e385ec9b9b 0x15d42c385151b86 0x7ec0f888ed0aaa 0x23cc52c8ddd83b6) (w 0x221c3a1869700a2 0x37326f8c8e711de 0x214411a86dd0d2e 0x19d432b88f11be2)) (q (w 0x227444388e711de 0x2bdc1df46dd93aa 0xdd45754af7910e 0x1ddc2078ded0896) (w 0x10bc33d86690d52 0x15544aa85750b1a 0x7ec6ee88ed11e2 0x25f452c802103b6))) (q (q (w 0x2b6c3508a370e8e 0x23a43288af10f1e 0x23bc479860d104a 0xe24443814f00a2) (w 0x22740a78af70716 0x275436e86f1110e 0x3794326482591ce 0xad41578625036a)) (q (w 0x17142a685e90bca 0x23ac54285130a5e 0x370c6954a59916a 0x29644ee83530302) (w 0x1444ea88f1116a 0x209644e88250cae 0x23c45298aab11d9 0x294e47783bf052e)))) (q (q (q (w 0xe343fc896f1b95 0x2144473889d14a6 0x1b743788887104a 0x161c5da46dd93aa) (w 0x179424188ed14a7 0x1f404888d51686 0x1b944a989c512fa 0x8d40a783830dc6)) (q (w 0x23bc443885111ce 0x23cc44e865711e2 0x2a140c089dc94b3 0x22d447585c50b8e) (w 0x227432b88f114b2 0x79c6e4418180a2 0x6041c683b30ff2 0x209442882350dba))) (q (q (w 0x221c45a88eb11ce 0x6064ea88ef113a 0x338a0f3c44b14c5 0x27f40c043b383e2) (w 0x1b766d785b88303 0xcaa412ca850a95 0x6bc2a6485181ce 0x22746e2818093ab)) (q (w 0x209c3d08da28303 0x1440c0834f06aa 0xf4c15e87a094b3 0x29660c08a59079e) (w 0x9e2171c6cd05c5 0x21e2366c18b12e2 0x104a4b8c8110b4a 0x1f40ed826f050e))))) (q (q (q (q (w 0x314171426f8516 0xa7c1e040c58376 0x40456e873c85c7 0xe666a4839894c7) (w 0x2642555c09d14bd 0xcc433d49918106 0x2bde0418a1695bb 0x18c24c8c2951321)) (q (w 0x8045034bb58c92 0x2b3c3e442018016 0x29bc3e64acf948a 0x13245d54a45948a) (w 0x3c4048818a94df 0x7640078d6e9a93 0x181c1b186309adf 0x114623084509b5f))) (q (q (w 0x10426e1c2170e3d 0x244c63a4dc58e12 0x1efc19c87a498eb 0x115e03784569b93) (w 0x179a6e5c1bf064d 0x196c3ae4dcd8896 0x37966f38c0a9bbb 0x379e6328c6b15b5)) (q (w 0x338a34fc1410d3d 0xcbc1954df183ee 0x37ce13b83c103b6 0x21ba6fbc5990c69) (w 0x302a6fec8e70202 0xf7c2be4dff938a 0x4c6c34e0187ca 0x18143184d878012)))) (q (q (q (w 0x381614a8da89c07 0x24926e5c1c31b95 0xf7c6124a499492 0x381e1f28c258016) (w 0x179a704c38d0f39 0x2d5a705c3d707b2 0xc7a706c655052e 0x195c52146d38da6)) (q (w 0x383e20385789487 0x384600880150e05 0x2392709c0550cc9 0x1c6270ac86b0672) (w 0x385e00780090026 0x3c00480130e19 0xb6424f85f89c33 0x20a445b89509c37))) (q (q (w 0x23244a84e1d91ee 0x34aa4a8c839121a 0x54c3324e1f84be 0x38862e28b4282a7) (w 0xd320a8c15102a5 0x8d459541539392 0x127c5988be6869b 0x53422785209393)) (q (w 0x96612c8d6e9657 0x2462598c1e519f5 0x30ea711c8df0d6a 0xf544924e2583b6) (w 0x369c3dc4e279242 0x353c44b4e299122 0x34926a7c88f1126 0x237a715c3a3073e))))))) (q (q (q (q (q (q (w 0x2482716c88512fe 0x34c2717c893046a 0xb2209ac10b026a 0x2212718c1cf03a6) (w 0x30c44494e338122 0x238414c87ac9863 0x38de0a08b449c6b 0xa643d381410f39)) (q (w 0x38a447e4e3998da 0x38ee22786629c53 0x20aa71ec2b90799 0x38fe009800f0012) (w 0x34aa70cc90f1c31 0x53c44b4e418572 0x23e471f4e439206 0x39161a9872a9c7f))) (q (q (w 0x2ad26c3c7b51b0d 0x1e6a723c7d318d6 0x624724cab50106 0x36966d287ae9c97) (w 0x2662726c0911815 0x3064671499986aa 0x62455b8cb49c9f 0x394e61a81169ca3)) (q (w 0x38fa0d4c1a91495 0x24fa1cec3a1073a 0x31aa72acbe7135e 0x395e0c581870122) (w 0x2c4c4b0846b0bd1 0x25e04b84829cb3 0x1ec272dc26913ed 0x53c13a88ff0532)))) (q (q (q (w 0x1b14339838502fa 0x53c3d34e5d846a 0x62c0c380830f62 0x2f7c5d289629cbf) (w 0x39862b7841d187a 0x15f26f8c1cf1be1 0xd546f84e638ad2 0x399e20e84e89ccb)) (q (w 0x351271ec3a31c79 0x351600781d90012 0x235a734c5e300f5 0x61c0488e33029e) (w 0x85c1e64e6b8316 0x12a2736c3271622 0x1932696ca0f1a5a 0x137c52e4e6f8bf6))) (q (q (w 0x98c1644a5d8076 0x36965168da49ce3 0x1fbc739c1431111 0x1a6433583cc9ceb) (w 0xc2c387466b8516 0x12fc0674e779c62 0x42c69884e70266 0x4ce01e8202819f)) (q (w 0x2c42698cd2107a5 0x16945884d079a0e 0x2b4c49f87fa9cf3 0x7dc110857e9cf7) (w 0x261e4c382749cfb 0x1ef270bc7ff1c2d 0x9a449646478c8e 0x36160db8d84925b))))) (q (q (q (q (w 0x2caa537c30f14dd 0x14fc3c34b2b8a7a 0x36262a18d888f0f 0x25aa184c3650611) (w 0x194c656496b8cae 0x16562b08594995b 0x30125c1c1b91705 0x6ec6ef4c058346)) (q (w 0x14fe29f8d489bbf 0x26422a0c54115c9 0x158c29b49918336 0x2a760dd8a9c8a6f) (w 0x31920c1c1d50305 0x14ec6b34ae58a86 0x2dee2a18b7a98cb 0x32d24e4c5391391))) (q (q (w 0x14f46d3453b8a76 0x14e629c8be0996b 0x1b525abc65516ad 0x207445946d59a16) (w 0x2f6a1ebc3d7119a 0x23fa01bc67d006e 0x9746b7467d995a 0xe7c7188d049167)) (q (w 0x2f8615e8cd297b7 0x34da669c34f1b2d 0x1ec64681cf06aa 0x1f0404189a2991b) (w 0x2bdc3d349a38f3a 0x268c0a08a6715ef 0x25b44e28da51c96 0x63c0d681b30362)))) (q (q (q (w 0x34160788ad29347 0x8d471782990f71 0x153c59f85169a93 0x359e6668886967f) (w 0x365e3d881970fad 0x302a6d2c1970f39 0x201c0418da78326 0x32d2725c7bd1202)) (q (w 0x1ebc44388e7032e 0x148c55c4cb58faa 0x3a060c888049cff 0x3692741c19115a5) (w 0x23f256acad50322 0x2cf4388897f1c46 0x35ea388cc611c5a 0x34c26d2c96d138a))) (q (q (w 0x2162698c9a319a6 0x35b2711c49f1066 0x38fc0a28783046a 0xe9469886611c2e) (w 0x334c1e783870746 0x14cc70b4d319346 0x25b43988e230a9a 0x209c711c6611c7e)) (q (w 0x15f44474e8598ea 0x20742c3858907fa 0x224c66688890c46 0x153a666c887112e) (w 0x2a7c743c9a5103e 0x1e3c3918aa10e22 0x271465a87911352 0x231c743471192da)))))) (q (q (q (q (q (w 0x131413b823518c2 0x33343888d1903b6 0x19d43bd84411542 0x1e444d4878f0e46) (w 0x153474281d5056e 0xf4419783570516 0x268c6698d3106aa 0x3a1c323897e8e23)) (q (w 0x1c4446788951246 0x75415b87911352 0xa2c2a68aa11d0a 0x34c41aa835707a2) (w 0x1bea323c9a319a6 0x1e0c293805d0372 0x216429080eb01e6 0x127c6aa814507ae))) (q (q (w 0x275c3c7872309ea 0x16442fe8e3f15e2 0x13d44ac861f0ac2 0x38646b586611c2e) (w 0xe9471587a118ea 0xd5c32383870746 0x334c698832f06aa 0x388c63a40eb9346)) (q (w 0x209c669899913ea 0x334c07589f51332 0x85c6a240eb9346 0x2f341e983a319c6) (w 0x334c07583591432 0x207c59f40eb9346 0x1f7a079caa10a9e 0x317a2c8c8ef09ea)))) (q (q (q (w 0x50c0c24647856e 0xb7e00182de830b 0x2c6a388c1411569 0x1f8c5698555099e) (w 0x201240fc4f50f82 0x17224d1c7e11a0a 0x157254fc1fb140e 0x266420982b31536)) (q (w 0x1f7468288009543 0x224a476c8ed111e 0x20224d1c8f11346 0x23d43f288971a0a) (w 0x26f61d089bc996b 0x3432666c21b1095 0x1e341934d3183f6 0x15d40158bbc8f1b))) (q (q (w 0x3a1624687b69c47 0x341a067c503019d 0x153a744cce3042e 0x1745c14e8b835a) (w 0x3a3e0d683d09d1b 0x34fa748c1ad1009 0x38c4744448f891e 0x31b45a287ba9a7f)) (q (w 0xeca718c18f0366 0x5045bd43b3839e 0x3a560a083809d27 0x3a5e3f18191100d) (w 0x33a74cc14f16f5 0xd3c60340cf86ae 0x1f44ef8c609d37 0x153416186d49d3b))))) (q (q (q (q (w 0x302a750c54f1d3f 0x22243f787a70106 0x1ac400081ee9d47 0x60dd868105c2) (w 0x42af85631979 0x9e412882ed0412 0x8d44bf834d0706 0x1a744ce8a651352)) (q (w 0xeca000c14f0d32 0x19f448141ef86aa 0x6cc69f467d91f6 0x17bc30e4d3f8792) (w 0x2e7c2c4834d0a3a 0x362c6928c751c7e 0x3a963308e191ada 0x441f080a10909))) (q (q (w 0x3a1c753c00b07be 0x35ec7514e878a5e 0xadc7438c6115aa 0x148c2998ea503aa) (w 0x1cc4339877d0a9a 0x25b4328878f138a 0x3a24197835706aa 0x34fe2098d3f19a6)) (q (w 0x158c2df84771779 0x13dc27c818901da 0x3a0c65e8b1b0b76 0x8d42aa8a270282) (w 0x34946b58c751c2e 0x198470c8d6d1b16 0x2bc4532896d138a 0x151a741c78f0e8e)))) (q (q (q (w 0x287c54c4e878a56 0x39746d282cd00fa 0x104c72f8ea301ce 0x38a44b689c50ca2) (w 0x3976209896d138a 0x39746308da51d45 0x25b44e281ad0366 0x39760c7841301d6)) (q (w 0x35ac70b81911d05 0xe8c197835706aa 0xf4466983d3074a 0x3ac2648d3f1cba) (w 0x64434f4d3f8826 0x35ac4118e170122 0x2c465af8b108d3f 0x2d7e1c3822906fd))) (q (q (w 0x1c9416689530f19 0x15544448d550a72 0x224c2c48891112a 0x271473d453994ce) (w 0x2714476853901e2 0x17f42e08cc08a73 0x14e447988ef0f5e 0x1624498892f0692)) (q (w 0xbd44e288ed1346 0x333c3eb434988ca 0x1f543e087cb0fc6 0x16f432685230692) (w 0x1cc414583c7195a 0x6b44d188ed0366 0x17ec0c781b1138a 0x19846828d6a8693)))))))))) (q (q (q (q (q (w 0x14e61cf87a11c2e 0x1df44a28349144d 0x32b42b1878f0e8e 0xecc29c83cd0516) (w 0x1e4433789a319be 0x63c0d881ad11da 0x2ef21a4c96d138a 0x123427b8b1b01da)) (q (w 0x1ebc3ea855515a6 0x10c440f88f30ff2 0x11941a48d670b22 0xf341458cad0ac6) (w 0x268c65a88ed0a72 0xecc0d681b10366 0x27140c78d3f19be 0x19bc3c7874712da))) (q (q (w 0x289c47643498f22 0x103a27bc9a3196a 0x3b4074807f0e16 0x35ec27c8b1b16f6) (w 0x1f542aa8a2d15a6 0x207c47987f90f5e 0x359c2c8892f1262 0x32d447684f70b12)) (q (w 0xd5c0d681b31346 0x27143a38349065e 0xd260c7896d0f1e 0xf4a0c2c1851aa9) (w 0x333c71f44f7855a 0xe942a68e170a46 0x25b41978731079e 0x209c3308c75144e)))) (q (q (q (w 0x2cf44df8cd319aa 0x335470c8d251b16 0x34fc1a48cd3137e 0x17e462985788693) (w 0x139c274849507fa 0x14e666f811689f3 0x323c2c8cbbb13b5 0x1932385c883111a)) (q (w 0x1e361d185cb8b96 0x372a3d0c661141e 0x43c08684df130a 0x1e3c0ed8c0e903f) (w 0x1234442881f0656 0x151454087a1069e 0x22443d385550e16 0x6cc44688951106))) (q (q (w 0x33ea3d0c58903de 0x338c6b68c7503b6 0x76c4288e7a903f 0x15145c04851941a) (w 0x16f4428864d07fa 0x33fc672828b195a 0x17ec66f881f073e 0x27143a3866f065e)) (q (w 0x1e3c3c88a2712b6 0x63c2c487a112da 0x276a3d0c1ef035a 0x214648389d114ea) (w 0x148424d8491139d 0x2a04240845d088a 0x1fc47d865b10a2 0x1cc44e8818900fa))))) (q (q (w 0x3a407688dd138a 0x2b6c5bd896d01ce 0x24743ee8a150f6e 0x20c44608905120e) (w 0x6c40d6818f0f42 0x124669f83490366 0x11542bc81db17f9 0x2a04241848107fa)) (q (w 0x62427c807d0f43 0x271451b874701ce 0x2bc43c78adb11ca 0x15540a08b7b12da) (w 0x249444b88090f7e 0x245c469891f1256 0x63c69f83490922 0x248c1b3035a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599327758),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(22,127242025229758921382625287),(24,109412682498185),(27,968356393055805575),(32,16617053857904990317674203731435069449),(38,72846488287705704233574540),(40,14362787926),(47,126033247002113479417102347),(48,891425031574052344718489354278),(58,16616688715103144019930474951534026758),(61,16175136961),(73,1582191371073917348503010435743750),(75,113812742217867),(76,113812742217863),(90,594269253716565678909459382412),(98,282270278373146871828672757766),(99,13651108582381641228307),(101,127242468005662085500534803),(102,534854176828936409132123234440),(103,7932969247039242338457),(114,2150183021712667094620374800023562),(117,7896075758889675243567),(121,1117010369224900760),(138,117659959230615),(139,1026919683100868776),(153,1035937327380496551),(154,534855084556336815274632355976),(156,614088687900872197106937569428),(168,122407096840672632358789126),(169,2434136759790973803798492227059736),(170,1278107),(171,64080595611984007657504902),(176,136905372541104),(183,792729753228730503),(186,2332709864652567114510944637788185),(191,1292559484488859662),(192,14362869846),(193,9187564032778806100141),(194,20106906146111506177694160173532364814),(212,869295894763380881),(223,873790146729820294),(224,873792345753075846),(225,873796743799586950),(226,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(229,873797843311214726),(236,107214464712872),(243,109411771653779054783848495),(245,10846928735012546469894),(246,10847144907794660253702),(247,106115154436265),(256,1040438728521531560),(257,1035923583082487942),(258,1035927981128999046),(275,1049465169229701263),(283,2170465435547780508135207559380998),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(289,11678351531),(290,11544125578),(291,11678343306),(297,38689869402176441069002778),(300,1026919682966642856),(301,103915594293390),(311,51680335159311),(338,2271877479334687806636249575604240),(357,8855301946026721869968),(367,1338782651207984607975840436797446),(368,282280554095039643588122443794),(369,96718788228417968478093329),(371,12081062034),(383,117661972979858),(388,118760209195161),(420,614090803521191644442253066334),(422,11585037213481465954351),(439,1116998273120780461),(460,247606446115881701997610811420),(462,869298643206905946),(472,1121531012155121824),(473,101167352111273),(474,11585037196439035723823),(475,1121521664561520785),(490,16712081601),(491,1540348726412509251),(494,29922832695026112912244742),(499,14794739153262386675778),(511,16617114724944771795730637837180223498),(519,12027664488512367419398),(520,12027736546106405347334),(521,11677712430),(528,1040455772629557383),(529,8523413693231168536710),(530,69521204589668203077222534),(531,8486466158039662133442),(544,227),(547,2028466290842674116885172300431366),(552,262471398731836522570574807046),(553,12175328519691929477130),(555,130305953980587),(556,13691871370),(557,13826089098),(579,123314603015258981706301506),(583,14942371661443848749073),(584,41210936217148023955224579414306832472),(594,12470404365078758055954),(595,14363033811),(596,136355885252788),(597,14228807826),(610,4722789847626051567654),(611,1121528813870399686),(621,977399330801049742),(626,118761685803158),(635,869295894897696928),(636,7505377983709173572520184189345890),(642,136903627759817),(646,9187505488733100589209),(650,136904768413877),(666,1026942224498704541),(667,33853944681719847509622818),(668,68915892990007614341767336),(669,12765628834750780792858),(671,10551929466763308433433),(672,3247018808627060539418),(676,120960708771993),(683,194620672491619),(684,1884387),(685,778327),(686,8892141388229699272872),(712,1026939476726374594),(713,85768014348315),(714,297137347494716228791800496162),(715,13282196226605859799080),(724,1080992019110232232),(725,1117020816129196200),(726,1117024664621220008),(737,1639371844329504812),(740,8523269561548874842287),(741,1098999269116313773),(742,131957301805228),(745,38689869442725882091987023),(755,2914918868503589240846),(761,13651113095330339184727),(768,1675403390463148084),(769,1675405039931916340),(773,136355079839911),(777,9150620988535831134255),(783,4722911482202540408888),(793,1121523865061097589),(803,8855365003018574864442),(808,28992077918),(812,1819525176011653184),(813,14351864145614343323654),(814,2941243),(815,14499438098204019736582),(816,98967590600762),(817,128451098641342737766514699),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,86747548829256865489960986),(822,3449143),(823,3481969),(824,1769629),(825,3547451),(826,27717009502),(827,129660319644891343849947155),(828,1032476752738894219592459296787),(829,14315123789751604543522),(830,111230326070596805665177648),(831,3481873),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(837,3318037),(839,3449113),(840,3547417),(841,3416349),(842,8892357570907484659857),(843,3383583),(847,34231272151092395182612739813880061999),(848,3547423),(849,14499591248083033849922),(850,1801510777502171200),(851,503637843795665278203456558679590902759458),(852,3187015),(853,3186983),(854,68915892985502365178314899),(855,2150183023526277184971203076702218),(858,103367400792108542938767439),(861,3383599),(864,28411527860064937077555214),(866,3547439),(867,118761685901447),(868,11437526296992653131814),(869,1612345298024734790),(870,28411490944058791521599502),(871,3383607),(872,963849490866233359),(873,16624574905800796888285198),(874,1085489020795371696),(875,11843327642267988451354),(876,3547447),(878,13356375013869389955087),(879,38689574254271261716135983),(880,13651108587333000773682),(883,13208332681418425950255),(887,117657945169943),(889,316949224343213728106459562016),(890,316941062212147251711582584846),(891,3547457),(892,14647165200672710262850),(893,2028448957264014187361744988487686),(894,3318091),(895,3318097),(896,14942313105852063088706),(897,1035908187906162790),(898,15052993570294320398402),(899,80273610948722),(901,972895724595789841),(902,1080944184179867760),(903,1121502422705299632),(904,10551929455767185498137),(905,3481935),(906,3514703),(907,33853612676369613555564610),(908,702641815480746012),(909,3187027),(911,8560329705972183711912),(913,3449175),(915,12655551931824233791558),(917,136903694680245),(920,3514715),(924,1116972981198831736),(925,80273610948714),(926,1288077325875019802),(929,3383655),(931,3449191),(932,106115490029721),(936,3394610777814538125334),(937,163354646046384696539016463816118745096239),(939,3383659),(940,32644945066125572801159182),(941,3481963),(945,7896138818633998917771),(947,931027632500050764523907579929),(948,3210003717241516040217),(949,287236849347309189185243791398),(950,3449203),(956,576509136654090295),(958,3449209),(959,2332704912893443004169322554957849),(961,4722789854223926640666),(962,122408203798455938494070850),(963,12322888959833657655343),(964,4722789856972772868128),(965,1116994424628682904),(966,1098999269116354733),(967,28186771550),(968,28455207006),(969,10551960978765352484889),(970,14497194187),(971,38688983926947801589170246),(972,2454458798286921186300601679102022),(976,59487577738095582343787192605460979810),(994,684627416971264024),(1012,9150670554527394300072),(1013,963152109616575732607795412998),(1029,72846340947973834312057026),(1030,810743601982406702),(1032,819754099772031030),(1034,80273610948666),(1036,864771402066083904),(1038,12618090910408166268998),(1039,886420685468353623249707139175),(1041,927840490828922958),(1042,9187505490382368030880),(1043,963869287847886934),(1045,80273610948698),(1046,13758627997),(1047,7383693398171521643463519716663340),(1049,1310813),(1051,11677720622),(1053,96718788228419618752167965),(1055,4722848418613416312911),(1057,100616455241874),(1058,819750799357165583),(1059,136905572950073),(1061,96768768704678),(1062,13761568335255637671942),(1063,1121531013564825817),(1064,8486475169637298520166),(1065,1121523863249158325),(1066,8523413693780991525008),(1067,1117024664621359281),(1068,104575551798932480008347677),(1069,116009685147786),(1072,972895730904776839),(1078,134156258082877),(1113,1067478468093370536),(1117,100059182391339),(1119,14564319433),(1174,1080969473349263407),(1176,196819561537571),(1177,1360113478899417105),(1178,2629919),(1179,136902151168153),(1180,2941231),(1181,1035913683047817277),(1182,10589007594799740878880),(1183,1288079525166710806),(1184,113813010899089),(1185,9187564044322335940742),(1186,13872496542763753201752),(1187,15435874331),(1188,3088695),(1189,4722789871818260496410),(1190,2454451367926602397904283508342822),(1191,36574286196931022469922886),(1192,594245071879327059109264850984),(1193,3481959),(1194,38689869460746878073749542),(1195,1035907085977903119),(1196,4722911475605470642232),(1197,4464634545523806421080),(1198,968389932254576791),(1199,13893189703),(1200,127008023109834),(1201,74962256293719262832951494),(1202,113813078196363),(1203,11142297321521979711530),(1204,113812742398087),(1205,11806425149669892284448),(1206,28723642462),(1207,19261292638),(1208,75264229273503114548084790),(1209,8855139778499468304443),(1210,13892698183),(1211,792328777972380189047449387040),(1212,101167352135703),(1213,100617260548135),(1214,1288079525166710798),(1215,11142315338119512449038),(1216,7637848342013284106256),(1217,16443138194),(1218,113813212414091),(1219,28411527860067136100843534),(1220,2629947),(1221,767614100285683728870908674075),(1222,1044962122311065775),(1223,559606930624056423382736355374),(1224,38689094508320955268513809),(1225,13490192537),(1226,16711418009),(1227,125907034644600),(1228,1085473625350676640),(1229,232760536037143348928926007322),(1230,3416379),(1231,2580767),(1232,125357345996953),(1234,125359158264002),(1235,10738671706),(1236,3481903),(1237,2810167),(1238,1292563883072208918),(1239,2810143),(1240,28413003779752411122581526),(1241,1035943925054292115),(1242,2547999),(1243,125357346267289),(1244,20335034462),(1245,38689426680315922522431502),(1246,869290946961080477),(1247,106114617548960),(1248,8412679174597394219031),(1249,1040432131183337622),(1250,3514655),(1251,1121530459983323305),(1252,856757874586225719177231654945),(1253,100066296799286),(1254,7932924192900087103622),(1255,14315123807345938333762),(1256,14430003350),(1257,1085473625686343855),(1258,14765203601),(1259,3416411),(1260,2842967),(1261,125358822719682),(1262,1121528812863504568),(1263,127008023109774),(1264,1117010363989803073),(1265,136352327802993),(1266,1396163716999208998),(1267,75264487744095128357609640),(1268,16174915760),(1269,1085494517078286505),(1270,2941271),(1271,1544791853705510950),(1272,113812742463627),(1273,1310877),(1274,132504104575136),(1275,932353986194964614),(1276,1035945575462789254),(1277,3247018808625516978190),(1278,1753183),(1279,1040432130981970062),(1280,1040455771153162409),(1281,126450683011155),(1282,85769557909565),(1283,15503745190),(1284,132502896615590),(1285,16643981407),(1286,13208413754460270542886),(1287,136355885293748),(1288,869295345141883022),(1289,1035913683047768091),(1290,126454307012635),(1291,576512431497592846),(1292,16711983288),(1293,132505715417264),(1294,96718788228417968880746513),(1295,118211392684167),(1296,1695939),(1297,1035927975893524519),(1298,1080963975791370294),(1299,38690090848697360352739384),(1300,113809588076679),(1301,15200693613227128848416),(1303,316932297315501120111107112986),(1304,3122240455364105195389349438561857214248787978),(1305,2028404384168011861222355525255174),(1306,9187505488733838868674),(1307,3416435),(1308,16174129201),(1309,11142315338119445266446),(1310,1116998267818156087),(1311,11879669898),(1312,1396163716999209010),(1313,4169387534761486311456),(1314,1116998270905163831),(1315,1445688469694529562),(1316,136351119769643),(1317,106115221528736),(1318,1286289),(1319,96718788480624496352821280),(1320,113643491664804369251631160),(1321,13208918204898341642343),(1322,96216797241383),(1323,4036587345214876296287292840751223722029154338),(1324,117658482778198),(1325,1116999922856960055),(1326,119310837670039),(1327,96218677321870),(1328,11585073225236054728730),(1329,3209985700644520198170),(1330,3416427),(1331,117657945194519),(1332,1085473625686335657),(1333,132506990731465),(1334,1080943079768596527),(1335,83568722632727),(1336,8412683686994054316182),(1337,12885680192),(1338,118211393167510),(1339,1745107),(1340,1026942225639629000),(1341,864770300876283968),(1342,1080969473349509184),(1343,9150670557827942875336),(1344,1026940026482163906),(1345,968389382498336903),(1346,1121521666105114818),(1347,100616455241779),(1348,1116998273120706712),(1349,1026941675749605570),(1350,864749956622573611),(1351,1026942225236975816),(1352,1035933475129811008),(1353,75264635363109006095352008),(1354,1914089222441615402),(1355,968389382498762887),(1356,8486326530506415587462),(1357,106115020226720),(1358,2028404386284037923462673126735878),(1359,1040432681274704047),(1360,72844901899247160209948718),(1361,136905573728361),(1362,132506990739505),(1363,13208377720165357658150),(1364,15638012064),(1365,932341341543014539),(1366,2028466291749516060052333485178886),(1367,136905573990569),(1368,927841588461051958),(1369,869290946759630990),(1370,1288077324331466777),(1371,2842911),(1372,14765531281),(1373,101167351095335),(1374,693282995252667918627511648273),(1375,1292566082363932698),(1376,10551947485560401297437),(1377,136903627784342),(1378,28411823044005510519111694),(1379,136905372786864),(1380,9150670554529273585864),(1381,10551947470165225160721),(1382,1026940025743884441),(1383,1116992773347090489),(1384,12765628834750780792861),(1385,10551960980964577091606),(1386,85772108693537),(1387,96768767647759),(1388,1544765462205054998),(1389,576512431497625622),(1390,960671696029278924051612762146),(1391,123324084731801904668377138),(1392,4722789864667475001361),(1393,34759975017706602023297038),(1394,576504186167099414),(1395,1085494518957400233),(1396,1035925232752582790),(1397,38689869460746878073782314),(1398,113813010899083),(1399,4722789871266356789270),(1400,27918336094),(1401,3514711),(1402,14496768145),(1403,43526052295979773899046934),(1404,4722789853673566847002),(1405,4722789852024635015190),(1406,13892149319),(1407,69521204589670402503540930),(1408,13893189767),(1409,106115490054297),(1410,1802273),(1411,1802329),(1412,1035891143395270746),(1413,1950088878576943126),(1414,75264635363109006095343816),(1415,16711909591),(1416,8486331036855090684078),(1417,127008023109836),(1418,15906570445),(1419,15089733922307694616582),(1420,1121523315976560841),(1421,13208413754460270772294),(1422,117269494144196338226946082),(1423,950360688727310483),(1424,1121523315976634537),(1425,487304290122605574901487157182466651111458),(1426,1121523315976364201),(1427,70126220951341723301773506),(1428,1121530463808970968),(1429,1558304301049856011),(1430,1080992019110232231),(1431,828762948696744071),(1432,108203104088588605979025455),(1433,1558296054712582203),(1434,7302553858654636807934968194465862),(1435,69521167687175055829696706),(1436,4722789854223926706202),(1437,106114683740217),(1438,1310809),(1439,1117010368755138712),(1440,1040450275608510671),(1441,136905372827879),(1442,1288072926284955665),(1443,824254949143756935),(1444,96718234826095207838384153),(1445,1121530462130938039),(1446,13893206214),(1447,13892698187),(1448,14564352151),(1449,14765236369),(1450,13758603409),(1451,4464535439940503601184),(1452,18943669405368483423012558906721632274),(1453,1288079527045734425),(1454,1026939475719635101),(1455,1414234198319259698),(1456,15975456864322930016288),(1457,106115489857593),(1458,284758551638698843234070356047),(1459,200118633340972),(1460,1121523315976626377),(1461,96718788228419618550841369),(1462,8486466158039729242251),(1463,8486466158039796375752),(1464,8486466158039796351170),(1465,127558852821031),(1466,70126220951343373106135234),(1467,13355960682703672369226),(1468,4464503924086947323918),(1469,576504185160417297),(1470,284758853980834210783664201807),(1471,1288077323928805393),(1472,118761685942470),(1473,247605539200129040543652315146),(1474,72542670448848202592682128),(1475,1085494518957547718),(1476,1085473625686147217),(1477,4722888963654916227154),(1478,132506990485703),(1479,103375480398456633684475911),(1480,118207567044679),(1481,1630361895557636173),(1482,13318999609771288756258),(1483,127008761258150),(1484,15200693613226860347424),(1485,14765531293),(1486,16617195862012337906097615701350211602),(1487,10469466139),(1488,1044962122311327951),(1489,1121523865061089449),(1490,127008090284233),(1491,1769565),(1492,1666466566462398514),(1493,117659959230487),(1494,136903627743435),(1495,1121521665970864322),(1496,122105197422654854925770786),(1497,1035947225669820618),(1498,1121517817747185848),(1499,16616688715104353167133541411229655046),(1500,972895731240788169),(1501,118761685901513),(1503,136904500068512),(1504,123616834470152191827386402),(1505,13208413748962376736809),(1506,1288077325875019790),(1507,1612398074985767010),(1508,819750800968704143),(1509,7464543302034975121872213387386988),(1510,1121502422705299616),(1511,13893156879),(1512,8855486620551492485288),(1513,972895731106373779),(1514,10551947485560669921312),(1515,14430101705),(1516,12765570287955625001019),(1517,8855306450726129352848),(1518,1040450275608486035),(1519,74962256293719262833090758),(1520,869295344739156113),(1521,1121523315305160857),(1522,100067437764751),(1523,12618090910408166268950),(1524,34760011924705551143452694),(1525,27808651550416138681237526),(1526,1974501),(1527,28411823044005510519136270),(1528,9187564041576711389378),(1529,1121528813668991170),(1530,932356186829086859),(1531,119311374639250),(1532,8486322025257252274310),(1533,282280555164959807612756787240),(1534,96218408665226),(1535,1044962122311000233),(1536,27506309415048039130251290),(1537,106115020071065),(1538,1026927378205712529),(1539,869295895300276381),(1540,1040428282691272873),(1541,1288079523354746894),(1542,96218677100583),(1544,797222905616375946),(1545,7969961822627082592394),(1546,16174669997),(1547,316932297315501115712523730970),(1548,103916131229862),(1549,8486470663288824971398),(1550,16616688737389691836617105506075492358),(1551,1040432681274695830),(1552,4624869764775942602002249773301894),(1553,968387731553378443),(1554,1040455771824242862),(1555,968391031765778567),(1556,1040455773166624934),(1557,69823804979453883109982342),(1558,8486326528305781686406),(1559,2089335797133173826439968242941962),(1560,1080943079298834479),(1561,111829918476942290041921591),(1562,15369437304),(1563,1878064824006098994),(1564,3367548648892260790728930442054176270729756678),(1565,11437499272096421175334),(1566,125908511481958),(1567,1876080),(1568,128107534688406),(1569,13060772240176380764199),(1570,32342160285471893740584982),(1571,75264635255000071962632344),(1572,127008760782983),(1573,1072111691360620170398830813226),(1574,1121528813870399654),(1575,8412692685394061533337),(1576,8523422704278781354178),(1578,14832722058),(1579,1049465171377447046),(1580,1035947225669755014),(1581,13651113095330943262770),(1582,136905372827849),(1583,131955220938810),(1584,113259361722383),(1585,4722789847075960176654),(1586,4722776353871411855374),(1587,1540279456911474743),(1588,927827290380263451),(1589,113260167282715),(1590,131951865233435),(1591,927847080649941007),(1592,163425616307353245215308726278),(1593,797233348962942992),(1594,98967590600818),(1595,8412584591307564245134),(1596,564559297937638673671957897362),(1597,132506721837201),(1598,8412526042313250930856),(1599,14832787602),(1600,864790096045736000),(1601,927847086019190848),(1602,864749957629435968),(1603,8486466149785069477952),(1604,12416573609),(1605,121510397894802),(1606,74962293182696661584371862),(1608,1026938926232256672),(1609,968374537145409671),(1610,1121502422503882858),(1611,75264155684704447117074579),(1612,8486321992267675230262),(1613,6715263390865646919705),(1614,1080949682140209180),(1615,1121502421899878560),(1616,1040455770549117063),(1617,10551947481162623344672),(1618,96768768532615),(1619,9187577558973266985127),(1620,1769505),(1621,1040428282691289257),(1622,13577348635934797389872),(1623,14497095825),(1624,1121528814205984944),(1625,1121528813199229097),(1627,69521204589671502350762184),(1628,1117024664621359272),(1629,131957033476281),(1630,13355929156955920621615),(1631,1121523315976298665),(1633,14497095833),(1634,69521389052605890301542534),(1635,9003074067446503940253),(1636,1121502422369714342),(1637,38689094508320405579890717),(1638,1049435481946030249),(1640,1121523865061171383),(1641,106115154485408),(1642,869295345141883040),(1643,9187451444437322227862),(1644,2007256),(1645,1103483076057931942),(1646,70428415467721786926940354),(1647,106115221545133),(1648,96768768655499),(1649,101167352152230),(1651,1026932878246936729),(1652,1099010816069042349),(1653,74962256293718159898493070),(1654,113813144846474),(1655,113812943519882),(1656,136902151209113),(1657,10551960980966120595481),(1658,927841582420713487),(1659,909827189817065526),(1660,136903694753973),(1661,13208386729564038815782),(1662,128106460790951),(1663,106115154485424),(1664,68915892985501815422681256),(1665,130303940485286),(1667,8486331036855224877224),(1668,96718788444595699669393440),(1669,16175112368),(1670,132502963740838),(1671,101167351849095),(1672,75264635363083714307678375),(1673,13892935819),(1674,75264635363083714307678358),(1675,15532676474054275424326),(1676,9150666051479267508390),(1677,1116971880479072335),(1678,1026940025676824736),(1679,14462490573459618586630),(1680,828762948831158441),(1681,58639691477378641496719494),(1682,1116991675178483832),(1683,104576031423285595711594522),(1684,13355924648408021327914),(1685,16174678189),(1686,1117027412192166038),(1687,7600851288121161212048),(1688,1085494516071661743),(1689,132505916743856),(1690,8412710712440646025373),(1691,1049439880529477801),(1692,963879731866034322),(1693,113259362271345),(1694,131955220938866),(1695,614090803521097063351916167262),(1696,124806650757288),(1697,74962256293718160435437736),(1698,1026919682631073959),(1699,8412526040113757872262),(1700,8855085706165807865899),(1701,1121521666306441410),(1702,1121502422705234089),(1703,931005871798895127404382470200),(1704,1085463728873414798),(1705,896317493198766215),(1706,103367622207080622914215958),(1707,824254950485901447),(1708,2028374673607142817089751238328326),(1709,2028404388097315963414624241598479),(1710,968375087236792467),(1711,1040432681274720431),(1712,132506654736553),(1713,106114684625049),(1714,11437499272096421175318),(1715,1117010365533331514),(1716,10201325592),(1717,810742502202212376),(1718,98967590600810),(1719,1026919682631098536),(1720,8486430115490425069607),(1721,3039519),(1722,15385287152004944511023),(1723,828762948898177171),(1724,11806492703664571342873),(1725,10552240223384739512334),(1726,11437247068317056942099),(1727,75264524642109965081100456),(1728,136905104359640),(1729,648550785088839695),(1730,1819518574713471015),(1731,810742502202146832),(1732,2914801762269296590870),(1733,1035926881885814886),(1734,16175136989),(1735,106115490054177),(1736,1425454),(1737,16711983320),(1738,91282385702865980080119822),(1739,83572548124705),(1740,4665330586136624708362962993537056),(1741,136355549028417),(1742,995414824928854044),(1743,869298093920878737),(1744,9187406391946964574286),(1745,869298093786661009),(1746,5755960663430689718286),(1747,1288079523153321998),(1748,32342123247851515010088977),(1749,411078048925814595148352666896638757109794),(1750,10847144907794660253719),(1751,136903694655641),(1752,7342512083313423121744144143638577),(1753,869295894964731965),(1754,1914089222441812010),(1755,932341891634380939),(1756,8523413693231168536719),(1757,14351864159359312551942),(1758,1121521664561225873),(1759,136905573728409),(1760,1286297),(1761,70126220951324129169359015),(1762,14462706763836066160646),(1763,16711360545),(1764,9150404794861318774800),(1765,7158165463545855164550),(1766,32342123337935601178722318),(1767,1396207697397170198),(1768,963849492678492239),(1769,2028404386283927211470834052063238),(1770,13872496542763753201720),(1771,28411970635968100255842318),(1772,96768768655375),(1773,14351864157160289263626),(1774,13466420430076284846086),(1775,247607957310063223079140941863),(1776,132506654941360),(1777,9187505490931452477597),(1778,32342160285471891928621070),(1779,62265435670816832381779990),(1780,125357345972377),(1781,1121521664561250461),(1782,112443752355270242096021554),(1783,10884029392041627942946),(1784,127005942538409),(1785,53175245572228331539964286925090848782),(1786,120960775823505),(1787,1121528813870317752),(1788,14942159963120948363279),(1789,11142099159290017587238),(1790,117659958722583),(1791,1932094270068727822),(1792,15571148995),(1793,136903694917816),(1794,32342123274879160088264721),(1795,127006680727726),(1796,5756032705081943482384),(1797,355821206349496334),(1798,36574175430877293685628960),(1799,13208332681419566997542),(1800,126456924520550),(1801,122406174399872410482499590),(1802,9150512902143969075257),(1803,810742502202245148),(1804,1080962878159519856),(1805,111829881506892948957519927),(1806,27203930336646697224339496),(1807,16174784685),(1808,136905372786893),(1809,487301631484064890391735115939970007236679),(1810,11437733490063571353655),(1811,106110926061674),(1812,10552186186788629766176),(1813,1116998823144915064),(1814,11142761204927982592014),(1815,131948911910955),(1816,86447051408884615814709327),(1817,113253590360079),(1818,8855364976073895190575),(1819,10551893426970166534161),(1820,8855139796090580492315),(1821,1052281375515744511888757719051),(1822,132504104665261),(1823,98967590600794),(1824,16174817453),(1825,16643981339),(1826,136903694672053),(1827,86445796863649464919375904),(1828,708147646965437005387540938767),(1829,1288115264999538735),(1830,10551947481161817915421),(1831,103916198355110),(1832,264947581558443103175523385358),(1833,6789212565475876470904),(1834,34759975017706603835293718),(1835,86445796863617576397438998),(1836,1085494518219399344),(1837,932353984181616687),(1839,10552186180188405760022),(1840,9150666051479267893455),(1841,127008962789574),(1842,127006546518185),(1843,1040450275608486038),(1844,132507057529009),(1845,10552465403365302730774),(1846,69520355917831526730317998),(1847,129757137567861),(1848,8855504605810728960144),(1849,3892551707),(1850,10469457947),(1851,616568195125877223662843969680),(1852,616566985941969825737838313646),(1853,10552240223384739512342),(1854,1040455771018895529),(1855,12953198685),(1856,1080949679992348697),(1858,1035907086716551247),(1859,1769685),(1861,14497095837),(1862,247610677356250354299502420008),(1863,106115489988765),(1864,1080970024246444060),(1865,4722722299677948223505),(1866,1414163272303001629),(1867,85772108447777),(1868,4722776353870404911121),(1869,869295345544462493),(1870,1040449721086631951),(1871,8892308031312724492433),(1872,1085474175777505425),(1873,10552240250872463220768),(1875,113812541128848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2424884ed0e15 0x25ea385c1b30f4e 0xff42558a0d01ae 0x39c27384e914ee) (w 0x1e3c4e287471cf6 0x6b40c7870b12da 0x1c2e1a4849109da 0x2dec073885111b9)) (q (w 0x214650a87b715b6 0x28dc3a380e709f1 0x504578878f15b6 0x249444b88090aaa) (w 0xd24428870b1256 0x13b40d981ad031e 0x43463f44918922 0x13b427484e30a96))) (q (q (w 0xcbc58d895907fa 0x35b463a881f0aaa 0x34943c787470b12 0x334c4df8cd51b16) (w 0x124669f83490922 0x1f44e887a109f1 0x2b4c0c488e101ce 0x6b44028c6d1c62)) (q (w 0x1554449890f031e 0x26fc70c44f99242 0x7bc49384f919a6 0x1e3c4e28a370e8e) (w 0x124448d896d15e2 0x392a1a4cd3f0692 0x1ec4fb8e2914a6 0x6cc0d6818f0826)))) (q (q (q (w 0x6b40c784131cae 0x124456988008923 0x43c4e2874715ee 0x32344b6878f01ce) (w 0x6b40c7841301d6 0x2a62248c3490366 0x153c23e8b0109be 0xd3422582cd1046)) (q (w 0x15542dd84451c7e 0x35b411a8d8b18ea 0x1944578867314ca 0x266466989f50cc2) (w 0xd2420980eb0922 0x33fc0f78c7c8923 0x12441598c151a16 0x38e413a43498692))) (q (q (w 0x19444e286c50312 0x104c630823512da 0x200c74987b88923 0x317c24884f991be) (w 0x63c1a484411cc2 0x104c07581b3035a 0xe8c32383d08e17 0x2b5424846478cc2)) (q (w 0x1e861d18da28923 0x1e8456a849109f1 0x191c4f980cf0d3e 0x334c2208e651cc2) (w 0xd24385841301d6 0x11040f78d42819f 0x3a8a067c349019e 0x6cc74e8da512de))))) (q (q (q (q (w 0x104c075818f035a 0x26942a640eb8692 0x3ac66989f503b2 0x1ec2cd85691cca) (w 0x31f2075c349019e 0x124667f84139a56 0x39942b480eb0566 0x33e1a480cf00f6)) (q (w 0x210a075c3fd1635 0x2da1a4c32d01ae 0x2bbc46b42238446 0x349c44d44f9910a) (w 0x384a2cdc8a7113e 0x238a323c1c70042 0x12e4212469f880e 0x17e2212c4ab07e2))) (q (q (w 0x1b8225cc1bb037a 0x255445346e1893e 0x2472385c8a51156 0x1a7e5f384d70d3e) (w 0x306a40fc00d1859 0xd141714425884a 0x214656483fa85c7 0xfbc1fb846b14fd)) (q (w 0x2142460cb4d08fa 0xbf432648ed87ea 0x2c7a173c2e70602 0xe341c1492f81ae) (w 0x25ee643889a92df 0x34a24d1c3a70c99 0x28b644d8a158aaa 0x150e29e854311ad)))) (q (q (q (w 0x2ff2529c1ad13e5 0x1f4a0fcc1f9013e 0x11042c24a778332 0x2bde29e88fa9533) (w 0x309c00384ab1505 0x2a0e4fe810f0a86 0xda58fc53d11f1 0x14f44154037800e)) (q (w 0x303e29e88fe977b 0x2576270896512b9 0x23f24b2c53d1201 0x14046c94c278a7a) (w 0xf8c1ef84e2985b 0x76c197894c98a7 0x12ac06b83490652 0x13ec276858916a2))) (q (q (w 0x13ac0868bbc81af 0x150c4fe8a83130a 0x20dc11a8ea28957 0x193411483c7050a) (w 0x1114235847b0b76 0x6b42a18ab9031e 0x2841d98538929b 0x14e619489cd05ca)) (q (w 0x120429c809d103d 0xd1c5398ab9129a 0x29943bd8a51065e 0x1d343a287430d42) (w 0x137c4a78b1b0bf6 0x2a042a684ab07fa 0x13b458f85431506 0x155406b85031ad2)))))) (q (q (q (q (q (w 0x27f457b8965184e 0x4400a8bbc81af 0x151c54180d70957 0x2a0c25589a5181e) (w 0x27f42a18b1f17ae 0x35c5d78a0a81af 0x150c58f8bd70956 0x214206bca8313fa)) (q (w 0x140429cc4fb09fe 0x138c4ae8bbc903f 0x276c53a8415021a 0x2c7c4fe80d7103e) (w 0x35e2a18a830956 0x30a24a6ce6317bd 0x10745ee8c13038a 0x39640568854929f))) (q (q (w 0x153461481fb10ab 0x13fc53c844112c6 0xf84034894f0a02 0x30f44b0841d0906) (w 0x27f406b856f1506 0x28046f840d78a86 0x25760d88a72929f 0x2c4c2358be50bd1)) (q (w 0x26164b08c2913be 0x14f606b853d10dd 0xcf419c895d1ad1 0x2614730495d8a7a) (w 0xf7c46049858882 0xba43404a83903e 0xa9c15687090026 0xf042158a73081e)))) (q (q (q (w 0x170411482830516 0x16d42dd8bbd0ac6 0x120c2228455013e 0xff441b8b4d08fa) (w 0x2f0c0ed81e503d2 0x1d5c49885751636 0x1e043bd86f70e86 0x2a0c6078a510b12)) (q (w 0x25744c28af70aaa 0x151c2a684ed031e 0x27f42ad80d70c9e 0x150c2398965163e) (w 0x27e5058c270a7a 0x27a06bc00b0955 0xfea04fc9fd161e 0x140427f891711a6))) (q (q (w 0x12ae20a89a4881f 0x27c58f80d71349 0x27e2a189fd17ae 0x1f4a06bcab110f1) (w 0x1422c453d89ea 0x156e06e81208a87 0x48409180dd0081 0x3762cc8b748083)) (q (w 0x193e48788cb07f5 0x219233ac09f0ce9 0x12343cd4709948a 0x66c0ca879c8e87) (w 0x285c04287b08eaf 0x27c27c809f15de 0x1e0604f8bd889f3 0x25b241bc93f156e))))) (q (q (q (q (w 0x53c4cd4931813e 0x1fea4aec09f0896 0x6443e64965832a 0x6643e0496d8fe2) (w 0x27f60cc8898930b 0x318a4aec23512b9 0x2e8a505c09f03ca 0x364c5494a518b4a)) (q (w 0x2a0e0d68dea94e7 0x2612549c1ab0a9d 0xd9427b4985832a 0x226c0cd87ac89ef) (w 0x226c32a88e49563 0x240c32a889e95ef 0x278c6cd88a8963f 0x7442b4871e93c7))) (q (q (w 0xe345154b518ace 0x27c4d681869457 0x2ef61a0867a935b 0xe125ecc2970775) (w 0x267c1c24bdd846a 0x239432988e0933f 0x2494329892097bf 0x240c32988fe981f)) (q (w 0x309e0c980169827 0x30f648f86531235 0xe02631c6531a35 0x13fc4d24c7f829e) (w 0x25ce4b988a8990f 0x1e22646cacf0781 0x26144b64789813e 0x2616281854e92db)))) (q (q (q (w 0x1f4a25dc4bb166d 0x1e9259bc7f70322 0x26e2647c7b703ca 0x27c72849b9813e) (w 0x330669a854e996b 0x9d2667c1a506e1 0x66c5a24cd598c2 0x246c0f2887899cb)) (q (w 0x346e04287a69a0b 0x229a3c7c09f0f1d 0x2d5a693c7f11bca 0x39344004b57813e) (w 0x34fe0ca87fe9a6b 0x32da4a5c09f1295 0x70225dcaff0976 0x324e1968c93021a))) (q (q (w 0xcb419782cd145d 0x61a517c1fb183e 0x27c0c54187813e 0x134e04f84d28317) (w 0x6320c4c09f0311 0x27c28f418d813e 0x147604f851c8a3f 0x135a28dc09f0a35)) (q (w 0x27c26c44d7813e 0x135604f84d489b3 0x11e2290c09f0a41 0x27c50b4479813e) (w 0x1b0604f86c0942f 0x2b1237ac09f0de9 0x27c5694ac5813e 0x2bee04f8afa95a7))))))) (q (q (q (q (q (q (w 0x187a3ccc09f0f31 0x27c328461f813e 0x2bc604f8af08ca3 0x2be23c8c09f0f21) (w 0x27c56d4af9813e 0x216604f885895b7 0x2e2a4aac09f12a9 0x27c6654b8b813e)) (q (w 0x256e04f895a996f 0x35ea3c9c09f0f25 0x27c6cc4ccb813e 0x2ce604f8b389ad3) (w 0x33ca4cdc09f1335 0x27c0ba4cf3813e 0x1b7e04f86de82eb 0x2baa6bdc09f1bad))) (q (q (w 0x27c2624aeb813e 0x26ee04f89ba898b 0x1e0a137c09f04dd 0x27c4c84783813e) (w 0x2b8604f8ae09323 0x2fba6ccc09f1c19 0x27c5214bef813e 0x94e04f82529487)) (q (w 0x261a6cdc09f1c51 0x27c5134987813e 0x1b3604f86cc944f 0x39ea6d1c09f1b49) (w 0x27c72f4da5813e 0x2a8604f8aa09baf 0x379a4acc09f12b1 0x27c7354de7813e)))) (q (q (q (w 0x33e04f80ce9be3 0x166a385c09f0e15 0x27c34f459b813e 0x61604f81848d3f) (w 0x2bba4d8c09f1361 0xcc6ab409f813e 0x355e6ff893095df 0x17a4213846b16dd)) (q (w 0x20c0f286c09bff 0x111455b851e9c1b 0x233c4d24e1396b6 0x1f44fd4e299226) (w 0x38c623e848107fa 0x217a726c18f08d6 0x1da40568d51046a 0xe9c40387e3036a))) (q (q (w 0x97c44a8a3f18ea 0x248c1ea864d070e 0x16943128bb316da 0x39342f285e91686) (w 0x2a1428988f30fc6 0x151c2a68b0f09da 0x28fe46789131c52 0x143c62e85a31b01)) (q (w 0x276a51fca3f1c9b 0x26c2728c913119e 0x82c5ac4e5781e2 0xe041c18577066e) (w 0x1bdc33989530772 0x21ea5acc7290e4a 0x39c07a8e5d8652 0x30042508b590d3e))))) (q (q (q (q (w 0xe9c17e8807028a 0xe1c12f8c7505d2 0x63c225864d080e 0x1894315828b123a) (w 0x248c44a85870b4a 0x17a45a18bbf1202 0x144c2e287e30bca 0x23cc72884ed150a)) (q (w 0x22ac72689a5161e 0x2444467891307aa 0x1f3251fca3f11c6 0x2bcc26b4b5993f6) (w 0x2b6656c84d49c9b 0x218a4f7c9ef09a5 0xf7c06e4d699ad2 0xf46a940dd898e))) (q (q (w 0x354e11a8966898f 0x27ea72fc18f1c61 0x65c3d44e63832e 0x109c0028c549cd7) (w 0x5144cd4cc5998a 0x26be4d784d89337 0x22144488de50fdd 0x3d456c4de59112)) (q (w 0xd601a82049cf7 0x3a0e34c89d70a39 0x89e14182270509 0x164a5dacbb50a8d) (w 0x1ec22c9c187127e 0x2140c54e898106 0xde01980369d27 0x201a74ec1db0d81)))) (q (q (q (w 0x12343de4ea3980a 0x3aa6183836c9d4b 0xcbc14585c91b21 0x17261df8d09077a) (w 0x18c2755ccbb0a8d 0x238a756c35319b6 0x3abe03e80910906 0x1b562a686d50a9d)) (q (w 0x21826aec2e51ab9 0x31042d44861821e 0x3ac615187bc9883 0xeca759c1410311) (w 0x5fc0c54eb5843a 0x44a75bc08302ff 0x9ca75cc005001a 0x82c60e4ebb8416))) (q (q (w 0x9d405f8059004e 0x1b140c5818904ee 0x2ca260ec2f30d42 0x98c5634ebd8c0a) (w 0x8542ca42639686 0x36ae75d8daa8b2b 0x1bdc1e08c1d077d 0x48405e8186983b)) (q (w 0x1b146f940bd81d2 0xe241dd4df38dee 0x8cc33281c70662 0x9d40ee81e30456) (w 0xeee37b86c504ee 0x31d20b1c1630161 0x5aa75fc36506be 0x58a054c0a90786)))))) (q (q (q (q (q (w 0x32bc5828535087e 0x58e48988cf031e 0x640a7814d0189 0x3644e28707031a) (w 0xba417d893115f6 0xaf442f8c751d5e 0x2dc03b81650562 0x10dc48084a70162)) (q (w 0x2c1429a852d087e 0x21ec08a878b02c6 0x3c44668653019e 0x24ac3f18a8111e6) (w 0x2d540c78caf150a 0x2c61978913119e 0xb0c05b843f167d 0x2a1454080b1124e))) (q (q (w 0x233c5aa818f195e 0x5a41e840b19226 0x4ec0c640b78172 0xc1449880a9138a) (w 0x10fc05b82bd18ea 0x23cc0788b3f0a9a 0x1e2c058807d0fc6 0x3a7c4938653019e)) (q (w 0x32bc542892b1502 0x244c4678b55031e 0x2c635086508153 0x301c63a40d9831a) (w 0x153421f80b7057a 0x2a1405481a9167e 0x244c5aa8caf1502 0x1ef2054c18f119e)))) (q (q (q (w 0x2a63f180a9032e 0x24aa05bccd1019d 0x233c4898653177e 0x58e32585ec822b) (w 0x9da054c0a91d2d 0x64c3de41659bbe 0x11b440385e90586 0x153c2a68acd0a6a)) (q (w 0x63c4c988cf1226 0x59c2a641698152 0x1ef40978193100e 0xf4c05482bd043e) (w 0x31d2097c18f079e 0x97c0978167873e 0x4be0c783d3079e 0x20b43de8193100d))) (q (q (w 0x2b3475f818f056e 0x6a605488cf1226 0x201c0c980b90f79 0x6a41e882650742) (w 0x4bc75f818f025a 0x2e60c7854f0152 0x201c0b5813b01b1 0x217c3de81930106)) (q (w 0xf0c15382b704c2 0x2e40928ebf01ce 0xda44958653031e 0x4960b489270152) (w 0x1ef4057807d01b1 0x225440381410326 0x4941e882650742 0x3afc094892b0ca6))))) (q (q (q (q (w 0x249c054818f06d2 0x2be05c80e702d2 0x64c3de82bd02cd 0xf4c1e7825f100e) (w 0xc2205cc18f015e 0x2e46018c75189e 0x2bc1e983cf04be 0x2a40c788cf1226)) (q (w 0x2a40cd88aa8153 0x65475140af8f7a 0x2a445588cf1226 0x6643f140af815e) (w 0x2a605488ab015e 0x1802057c23515f1 0xa6449940b98eea 0x4a61ab8b02824b))) (q (q (w 0x44a096c1970f99 0x7ec2c2412f95de 0x5a624f894a82cf 0x298a0b5c9af0319) (w 0x36420d4c2d90282 0x127c290421f8f0e 0x148411c8aac860b 0xe8655b85208613)) (q (w 0x6bc022835d026d 0x39c3f088790f76 0x61c5ad8ac1168a 0x1eec4d28df4808b) (w 0x2d6c5a280450fc2 0x170a022c8cb121e 0x2461041379bba 0xd740da43c3801e)))) (q (q (q (w 0x115431d8470887f 0x2fb45eb89a488db 0x1642253cc530a8e 0x195c40c452d9b26) (w 0x120c23e80690e1a 0x138c27480d50d8e 0x278c6c985470956 0xca2253cc53094e)) (q (w 0x387c16244ab85ce 0x17b628084a68b23 0x1932300c27f1531 0xb140e98e1f141e) (w 0x17942ce8601058b 0x10744ef85c50bd2 0x288442889a507f6 0x278c27d84ff17da))) (q (q (w 0x21fa253c4a70bda 0x23022f6c8970caa 0x28844d28b8d14d6 0x192e4f1854717da) (w 0x24944958b77123d 0x22ac32a892a8f0f 0x151c31f864a905b 0x24ce68982448c97)) (q (w 0x2ade49386571155 0x2bbe44e849f113d 0x2c0e5108c511699 0xdae1b583631add) (w 0x17ac2e285a316e1 0x2dc651085e9158e 0x178c3138cc50c99 0x2dc451085a30b32)))))))) (q (q (q (q (q (q (q (w 0x269431f8c5c96ef 0x28845f68bf2980f 0x1e5422c4bf38c96 0x151c31d86308f2b) (w 0x195c6404c218c96 0x10fc6104c4f9c32 0x192c2a385330a9e 0x14745778ab6887f)) (q (w 0x2b040a1869913ae 0x227c3f8843f10ca 0x14cc29184a7113a 0x2fcc2a7818f0a8e) (w 0x18b421c8b4c887f 0x195c327864b15df 0x151c295852f087e 0x10fe2a3863b17e6))) (q (q (w 0x229a325c50f13c5 0x32025f9c9250caa 0x10fa610cd250caa 0x195440c4c51917e) (w 0x19543e647398e72 0x127c73d4ddd8fca 0x39ee4fd87e49beb 0x11c40d38c110bd1)) (q (w 0x26941fd85170b8a 0x63c03e8b589823 0x2d6432a8e7a96b3 0x13b40068c110a16) (w 0x1f423e83fd087e 0x26942a6818f0902 0x6045f68c511442 0x345c0004b59894e)))) (q (q (q (w 0x53c4be85410d36 0x2d6439c809d1b22 0x63c0c085ed17e6 0x26942b7807d0a9a) (w 0x2884213848107fa 0x129c58f847d1602 0x2fb4628843f09da 0x109c71083fa8003)) (q (w 0x2fb400085091442 0x6253843f18a2 0x195c451889907f5 0x38c43e6464f8c9e) (w 0x13b42538657113a 0xfdc5df818f0a26 0x10fc284864f07d6 0x2d660008c5113c6))) (q (q (w 0x2d644788e5f0fc1 0x193c1fb83eb177e 0x44f185090a26 0x314421f84ed094e) (w 0x63c6d4887e8003 0x227c3d4892d0a9a 0x10fc00088a314f2 0x16443264b5998a2)) (q (w 0x2dc42f286250b4a 0x164621f84a70b8a 0x29e42538b5916de 0x314421f80011146) (w 0x23b45b74b5984d2 0x2d645b7c9e311db 0x41f08c51094e 0x17442da4b599146))))) (q (q (q (q (w 0x254c3ad83fd0ae6 0x135403e87250906 0x127c2aa80f115c6 0x15343e6818f156e) (w 0x111427688a90a26 0x229444f84a7113a 0x314421f800114f2 0x268a392c8a3114e)) (q (w 0x179464081b50c4a 0x37fc2e282ab055e 0xf842898a850a9a 0x10fc0008a79094e) (w 0x229c5ac8d9118a2 0x228c5b787251146 0x41f08c51094e 0x278c48b88ec8e4b))) (q (q (w 0x41f08c51094e 0x2b8a476c7250caa 0xe9c1e18d6b00fa 0x63c1f084ed036a) (w 0x2dc415582af0302 0x129c476843f0002 0x2d661d381b49347 0x189432689a31c7e)) (q (w 0x16442f282ab055e 0x129c2898a3f16e2 0x11ac5df8c5114f2 0xf84476843f150a) (w 0x24fc44945918002 0x3c45f387290d42 0x23c447f87e1156e 0x129c5df818f0b22)))) (q (q (q (w 0x195c00083e109da 0x23b421f85130e4a 0x16463928657187e 0x1c9624f814f1801) (w 0x23b640486550fe1 0x20b40c087250bd9 0x2c7c034848307fa 0x129c1fa850908b2)) (q (w 0x4222843f09da 0x167416285e89347 0x1612162c9e30bca 0x30041fe848304fe) (w 0x1104416849f029e 0x17a416281810bda 0x2fb45668a7908d6 0x129c4f18b1f0a2e))) (q (q (w 0x1114628843f09da 0x268c2c8800107c2 0x224c32b887e858b 0x4c1d481b496df) (w 0x16840df864d16b2 0x31242be85850c4a 0x11ac220851308f6 0xf8421f8a8508aa)) (q (w 0x2d6616285910002 0x300640286570fe1 0x304644f865711fd 0x2d6424183fd0e4a) (w 0x2a147108ab716de 0xf84222843f09da 0x60416285910002 0x313a162c54d094e)))))) (q (q (q (q (q (w 0x75c0e881d517da 0x2fb432742c5858a 0x268c1628a790a5e 0x621f8c510002) (w 0xb163f086570f99 0x23c221fc1431821 0x2ada253c89d0cae 0x120c03e8c1115c6)) (q (w 0x10fc2538e5707fa 0x2a147108c01058a 0x63c2a384ed0a02 0x42a681af0356) (w 0x2b44ef45919442 0xfd42e285e90a2e 0x2b4241472587de 0xff472b8ddc9347))) (q (q (w 0x304424f8ab696b3 0x2ad434d872309aa 0x6ac600843f031e 0x40d782c501e2) (w 0x10fe2768501094e 0x268e2f48b8d1345 0x2efa4f0c9e11139 0x142432783f7087e)) (q (w 0x10fe4f18a210c96 0x18ec2978aef1349 0x278c21f85471b26 0x268c4d2443f9442) (w 0x2884000863f0a9e 0x268e2a3843f17da 0x28d462c85431765 0x164a2a1ca21169a)))) (q (q (q (w 0x1ca44448aef8d42 0x2eac4d884d7173e 0x4cc003803b1086 0x2b424183fd18b2) (w 0x6046ff82c1056a 0x268c45f84ed103e 0x10fc5f68a2113aa 0x42a681ab031e)) (q (w 0x6040a78b588583 0x2c4c58f85ed169a 0x63c16085910e4a 0x2fb400089d50a9a) (w 0x26944d184ed087e 0x10fc5f689a3117e 0x16f439340019442 0x15542038b7d0d6a))) (q (q (w 0x8e411881368583 0x79416c876a826f 0x231c5428bf2887f 0x22c45428af68b23) (w 0x28fc41647258002 0x247c4618a848e4f 0x1ce23b5c8a50caa 0x1ce60058011002a)) (q (w 0x2192416c5991c01 0x21f24d1c7cd01ea 0x268c32a87e501ea 0x14840a785ec9347) (w 0x1c94225872113ae 0x2784393849f0b22 0xfd41fc8b1f09f6 0x28e40f349b18a12))))) (q (q (q (q (w 0x1cbc362875b04e6 0x53c11a85210e66 0x76c0fd8d910bda 0x1dac4d183fd0b0a) (w 0x26c435a8be7103a 0x112c3938441093e 0x1c944f08591163e 0xfd427d85090a16)) (q (w 0x261a1fcc4ed07f2 0x457b82350122 0x15340c78bf30bda 0x336a285c5e90516) (w 0x7ec60c864d060e 0x1ea45ab87be9347 0x56429449b18f4a 0x1be42818737036a))) (q (q (w 0x126c24f842b0302 0x32d470589d70a42 0x2d1404286990bce 0xe0a24dc18f0896) (w 0x1c222f3c257049e 0x228424d4709959e 0x1cde5f9800115ee 0x1cdc32a89150935)) (q (w 0x11745f9800115ee 0x1ce41fc8a6b07f6 0xa2c15a89b117da 0x268c2a6818f0bd2) (w 0x142c6c882ab1842 0x2c7c2f485e50442 0x2a0421e8b748937 0x53c24d450b87f6)))) (q (q (q (w 0x4285852f0b8a 0x17b45f6873907f2 0xb044f0449b963e 0x21441f784ff0ed6) (w 0x2fcc2208b1f0936 0x1c9c1fc84ed17da 0xfe639c800115ee 0x75c0e881d51841)) (q (w 0x22e41608e108937 0x164400588b5105a 0x1c9c2768725150a 0xee2285c3f90a02) (w 0x22943ee8875066e 0x16444bc869e8b23 0x1ccc39686f70e46 0xe9c17e8a130a42))) (q (q (w 0x24644478a030896 0x446e8d8b11f6 0x298443b4591870e 0x5140ed86731832) (w 0x224440189ef0e52 0xe1c160849f0d6a 0xca443745ed880e 0xee426b833701ce)) (q (w 0x1d343a586f715e6 0x227c3eb85550ae6 0xe1c20385ed11fa 0x1a7a1d3c2fd074e) (w 0x76c073857513da 0xee617e8c190652 0x3d419b82d915b1 0x127c2aa83b910d6))))))) (q (q (q (q (q (q (w 0x235c46f87d3110a 0xe9e00083a71136 0x208c6b682c11c7d 0x193470f8591074e) (w 0x161c11086250c56 0x17a42f2818f0516 0xfac29785c5177e 0x604220850b01ba)) (q (w 0xfe4280851317da 0x37627680010e4e 0x63c06e893f16dd 0x1424327852f0a9a) (w 0x1a8406e864b13c6 0x127c27684d50e52 0x278c28084a7156e 0x140425380f101ba))) (q (q (w 0x3744f18513058a 0xe9e0cc853e8583 0x37606e82c11821 0x444d865711c1) (w 0x2dbc62288a68583 0x2bd4162896d01e2 0x151c06e8a930a46 0x18b2162ca7d01ba)) (q (w 0x2e0421c83b98c76 0x3741fcc9a50a56 0xb1425388991146 0x227c06e854713c6) (w 0x142e06e8546858b 0x1a644eb8ad11241 0x129c6368195008a 0x195c29189e301ba)))) (q (q (q (w 0x14cc6008c11058a 0x232c1fc40458a16 0x1141628657121e 0x11628580dd13c6) (w 0x22d2162c5230a75 0x337431643f998a6 0x29ac4d244a79652 0x227a2c8c5470c8a)) (q (w 0x153c0c785231a4e 0x2142a385ed81ba 0x153c0d781a70f52 0x32d45f9464b81ba) (w 0x142c2918b1f0286 0x19543df8809010a 0x63c0d381af0c96 0x2022325c0dd0a9e))) (q (q (w 0x17b465a86550286 0x10e463d8d910122 0x2c7c0da8b8117e6 0x148c2958533134a) (w 0x126c39c854f031e 0x126e32580dd008a 0x17b63df86550f51 0x126e06e849b0a8d)) (q (w 0x3c46ee81a711d9 0x192e0c7818b1816 0x349c56886551011 0x192c34c89d717e6) (w 0x151c2918533163e 0x278406e854f031e 0x18fc2f4449b8936 0x17b415a85470c97))))) (q (q (q (q (w 0x126c04880851b22 0x301a24dc04501ba 0x17b6022849b17da 0x1c640d78b5b0fa1) (w 0x2c0088015002e 0x146c39986a10bda 0x126c51f849f0896 0x17b62998523008a)) (q (w 0x1ec44d285a318f5 0x36445f685ed1172 0x126c0228091010a 0x193e7008b268bdb) (w 0x17b606e85ed0a8d 0xad40b088c71349 0x2146c88bed0f72 0x3742f685470122))) (q (q (w 0x3742a780450936 0xfe46c98bf08bdb 0x11406e85ed0a8e 0x110459045ed8936) (w 0x126c659850a8d6b 0x32a2392c0dd008a 0x31744d2472781ba 0x242c62e83fa8e6f)) (q (w 0x151c297852b118e 0x1d2e2d1862c8e73 0x15ac32288c707f6 0x151c295852f0e72) (w 0x50c0a787ee8e73 0x148c2998cb50ed7 0x17b439387390a8e 0x17b606e80450936)))) (q (q (q (w 0x2692393cba71969 0x126c30385470e96 0x1142f688b911f2 0x23e439b473981ba) (w 0x1c9439c8e3f0b8e 0x17b4022849b1172 0x6d2022c0dd0a8e 0x317432286371b42)) (q (w 0x17ac29982b50556 0x153c28589a50b46 0x2bdc46d80dd1162 0x126e02282c10002) (w 0x277419787531109 0x2364435849b1b22 0x226c32b8655115e 0x22c457b8a3f11be))) (q (q (w 0x11446e82c101ba 0xaec0da449b8002 0x145431a882306ba 0x17ac299849b14a2) (w 0x22c44d285a30a9e 0x457b850b11b6 0x126e06e80450582 0xb0424d85911651)) (q (w 0x11445888db15ee 0x208a000c00101ba 0x2ca430386b504c6 0x171458c8156808b) (w 0x3504009800f0012 0x181c02282631686 0x166470086b50ada 0x2e62022cb291d7a)))))) (q (q (q (q (q (w 0x36042f240dd8cea 0x15cc57e85b482af 0x1e3c578874714ca 0x35b46c58c750aaa) (w 0x161c00085bd0b8e 0xf02160c1570b4a 0x25c46e5832f1952 0x1bc43a3857503ca)) (q (w 0x440686750f1e 0x2400780130b0e 0x126e63a85551902 0x17d4188819b0781) (w 0x1bc43a3876d0aea 0x372c4b886750f1e 0x161c00086310bf6 0x1cec63a85551902))) (q (q (w 0x169400780130012 0x372285c5cf17da 0x5c285832f1952 0x362c39d849b056a) (w 0x4c00780091902 0x16945f685cf0002 0xb042f4828b02ae 0x189c4d2864c8937)) (q (w 0x11b41fd450b8b46 0x20c0c4446d8c0a 0x11b428586308b23 0x387c0e485e904c2) (w 0x55c2d182c10936 0x2f4c5bb446d97da 0x17a45748ce31366 0x365406e887e8a17)))) (q (q (q (w 0x1204098807d031e 0x41c2738a8f01a2 0x189c1b68b770c9a 0x16942d18bed065e) (w 0x1e444d485e90516 0x169402589dd0002 0x11b42858d910b46 0x387c0ab82bb0556)) (q (w 0x12e16085e90936 0x55c2d18cc50a8d 0x1472025c04b0d8e 0x1f450b40d1893e) (w 0xc0c2968b76820f 0x55c02586070c62 0x22545f488888097 0x55e24f84d88263))) (q (q (w 0x12e51080450095 0xaee6d285931111 0x67c44286751455 0xd7466387d30fee) (w 0x18b431885a3065e 0x391441185c71162 0x1db43c742c194a2 0x3364160436d8bea)) (q (w 0xb06025889b0002 0x17ec24a84a711a9 0x1db42fa85f91c36 0x238c16c85550f1e) (w 0x22c444288df11ae 0x12c160886b11ba 0x226a022c001008a 0x32dc442446d9c2a))))) (q (q (q (q (w 0x129e0cb8a168937 0x24a285c1991569 0x5340a4840d0546 0x13640c5896b0782) (w 0x24e07881990a16 0x24c22d2caf309b1 0x6543fb45ed8002 0x191614b80dc8c6f)) (q (w 0x28a363cc3715e1 0x1c9650881f119c2 0x63239bc1ad1d35 0x3c474947398122) (w 0x6cc0d8879d0f82 0x11dc26c473b831e 0x1e4a23bc521031a 0x2d84328474b8286))) (q (q (w 0x21463688188901b 0x1e42457c18f14b1 0x36742a648b5952a 0x63c2a78159031e) (w 0x23b40c987f891db 0x1f52476c8af0f5e 0x22bc3d788ed032e 0x23b6378896a915f)) (q (w 0x18d2429c30310a5 0x1e424b8c62d1d52 0x9bc18e49798eb6 0xa1401a82829347) (w 0x14462888af4806b 0x19124d8c9d5134a 0x37844d249b38cae 0x278e188806093c3)))) (q (q (q (w 0x179414585870de5 0x112c45a46f38bd2 0x27b60588188916b 0x14821afc35f13a5) (w 0x21dc24f89ef8896 0x2515c86f10d6 0x18546194a3994a6 0x1b640808c671aca)) (q (w 0x1cb43b687230e66 0x2e344d24615893e 0x1e9471b87ec8e5b 0x29660c781b3035a) (w 0x30c2535c46908f9 0x29f613b82791a92 0x25de0008977113d 0x28ca547cb1b1149))) (q (q (w 0xe0c02a80210462 0x24c44e28adb0312 0x1d9a54acaf1133a 0x121a3b3c6f10ef6) (w 0xe343c144878912 0x39344984489828a 0x28ca56cc407156f 0x84400d825105ee)) (q (w 0x48c1e080bd0242 0xa7c5de42118316 0x28ce1df83bd0536 0x120c57bc43714f1) (w 0x8646b74b138902 0xa1c1e98a9b04b6 0x21741588d9f050a 0x243c04280910f76))))))))) (q (q (q (q (q (q (q (q (w 0x153a58fc07d0002 0x1204241854d15ee 0x1f44878b1f11c2 0x224c3a888fe95ef) (w 0x63c20a88f101e2 0x148c00081b10fc2 0x111448788cb134a 0x16d42f38b66963f)) (q (w 0x1d343a2867314ca 0x15540ed875d0af2 0x249c4498bfd0cb6 0x1154490870d0176) (w 0x1074540841f1236 0x13b46368e5711e2 0x11141fe8b1f0a8e 0x217447084810906))) (q (q (w 0x20c03f80850102 0x6b40d887bb0fc2 0x232457b818f0366 0x448788cb1072) (w 0x232c64345e780fa 0xff472b4745921e 0x2176206865a8e9b 0x10dc3f08e1308f9)) (q (w 0x31b447889a5136e 0x148c3a2880511fe 0x232c2a6854f13e6 0x147a57bc001121e) (w 0x2c7e29188ff18da 0x11d434c89d70a9a 0x238474089fb0316 0x13d407885e715ee)))) (q (q (q (w 0x269257bc9f31252 0x153448788cb1326 0x2efa57bcaf70fc2 0x2bde57b890f1196) (w 0x1d162a687450a9d 0x23c2525ca4b0001 0x224a3a2c74515ee 0x2bde19e8bef05b2)) (q (w 0x254451882311c75 0x117406f8435014a 0x2a0455e81210246 0x243441c88c909da) (w 0x238221ac90f1196 0x1c9c29589a51772 0x23fc48788cb0a8e 0x13b42ad843492a3))) (q (q (w 0x17d455d8574886b 0x10d419786110c2e 0x6142aa88f112a2 0x224c63688ff1242) (w 0x1a7451b868f0e8e 0x21e40c586990d36 0x2014494892715ee 0x172c70c44358bce)) (q (w 0xf141a78355141e 0x17d430785748ab7 0xca419582cd03b6 0x2a0451b87470ab6) (w 0x254434c869b0a8a 0x31b44908ccb0aaa 0x39c07888f11126 0x232c57b8879086a))))) (q (q (q (q (w 0x249c49487e1121e 0x6b40d881b30f76 0x10d62f3818f0002 0x253447083fd1b99) (w 0x110447f89511cc2 0x23fa2adcc6d1242 0x156c47880f1030a 0x179c49384351236)) (q (w 0x1f840d68805031e 0x1d1449480010362 0x37c256815c886b 0x10c421589fa8ab7) (w 0x232c22e8d4a8863 0x2942ad45cb921e 0x37c278811f09aa 0x3c421885cb0e02))) (q (q (w 0x196458f8b0f11e2 0x1eec1d5890d1192 0x1f840d688050366 0x1a4c21a860d0362) (w 0x1c8c347869913ae 0x179c0c781890d36 0x6b463680010e8a 0x31b2052c0010e8a)) (q (w 0x47e0008745035a 0x201447f8ad11c4d 0x169c5e888e10a46 0xee42cf84450c1a) (w 0x1a644eb80a5035a 0x179c0c7811f0312 0x143c2a380010e8a 0x7a401645a7886a)))) (q (q (q (w 0x140425d402d807e 0x155459a44bb961e 0x127c35184530e9e 0x3c472b816b09e2) (w 0x11d449384bb11e2 0x243446484730916 0x1f840d987bb1196 0x117c21a860d0362)) (q (w 0x62434d8747014a 0x1d142f3818f023e 0x5ae48d85a70002 0x10c424986ff0cb1) (w 0x23c2229c0010756 0x232c0b58453175e 0x18340d887e1121e 0x63c052845f086a))) (q (q (w 0x169c00087450bce 0x23844b088f082d7 0x23c2249c48b0862 0x1f84470896108a6) (w 0x111421a860d0362 0x179c0c780a508be 0x114e0b580010e8a 0x395c27883e70d49)) (q (w 0xeac48688c911e2 0x114c23a8baf0002 0x232c2d3816b0926 0x1f840d987bb121e) (w 0x111421a860d0362 0x63c08f80a508be 0x5ae00087450bce 0x18341d586fd0cb1)))))) (q (q (q (q (q (w 0x2692229c001086a 0x57406f87170852 0x24344648b0f0a46 0x6c43f0890f1196) (w 0x1a64349845f086a 0x179c0c7811f0312 0x1eec0d6880500e6 0x1d140d9845302d6)) (q (w 0x135206fc0a50002 0x10c438b855b09e2 0x232406f88f101e2 0x117c0d887e1121a) (w 0x1c8c34c8693014a 0x63c08f81890d36 0x114c0b580730bce 0x6cc3dd81ad100a))) (q (q (w 0x23fa06fc0010e8a 0x5ac05280df089a 0x4ac02440a588a6 0x120c10c80ab005e) (w 0x153c31a84430b06 0xbe287859f082e 0x2012024c1951075 0xa2c06e40ab832a)) (q (w 0x47e62489fe81bf 0x1c32095c2110779 0x2bc20aec10d021e 0x974326416b8002) (w 0x337c3038e188423 0x29406783591a22 0x259444f443183e2 0x114e589854e8887)))) (q (q (q (w 0x135a23ac9790b75 0x21fa249c81d1bfa 0x21ea278c8970672 0x2ccc3f7455b8a82) (w 0x110c4bb45838ff6 0x26e413b45a79112 0x21ec0548bc48b97 0x23fc0a788928bcf)) (q (w 0x184658586508c1f 0x9ca30bc2d915f1 0x26ac6b246a3852e 0x1a9627a80f509ae) (w 0xcd41c58dd30311 0x1e2435080fd0662 0x43288a1701ba 0x14346fb46fd8756))) (q (q (w 0xcdc19c87e31256 0x1bfe4678913065e 0x19ea386ce211255 0x5f46ed83810712) (w 0x2bec6dd8adc8e2f 0x19cc54e871715b6 0x1c5e1d580010ca2 0xe2c19a808b011e)) (q (w 0x1bc41df83c10dfa 0x1d161d580010cea 0x27a3a7ccad1255 0x20c4c3494d81de) (w 0xd541a78e3e92a3 0x25de048847892cb 0x44a4bcc0830d81 0x45a4d5c5011b7e))))) (q (q (q (q (w 0x15541b641178556 0x28c64968cd486db 0x237c46e86e111a9 0x209255dc8d711c6) (w 0x209629a8b550356 0x2b760c78deb12d9 0x15420abc40702ad 0x316c47e4af7831e)) (q (w 0x18c258fc9011617 0x2c8600289ab9356 0x17de2fb849f163d 0x249c4558a4310bd) (w 0x14247014b1f8152 0x2c9e1598d0a8a13 0x25f259ac0f10315 0xb3459c4b598162))) (q (q (w 0x22c25b0c0e70652 0x31bc6934b679442 0x10cc2ca4b6f9136 0xd7428986348867) (w 0x6cc15883d28b2b 0x2dde41688ca96eb 0x120a5beca850c69 0x137c62c4b9998b2)) (q (w 0xc0466f8e52974f 0xcac1948d1503e2 0x2ebe06783590c1a 0x2ee6067835919bd) (w 0x221456981ad0fed 0x2f3449889c5031e 0x7c468888230616 0x2ebc07380cf06b2)))) (q (q (q (w 0x2a642d44bb99772 0x2974317843d177b 0xab463c8ead0602 0x34c45883591432) (w 0xf325e9c0cf1992 0xd645dc8bd31c9e 0x212a5dccbaf019e 0x34425e9cc7d03e2)) (q (w 0xd641e68e4f0c7a 0x344c0e04be9819e 0x2fc614484830076 0x16a42c28c291a71) (w 0x3ab428a8127087a 0x393c67180d3179a 0x110406783591992 0x9fc3038c7697e7))) (q (q (w 0xd6450c8bf31a22 0x2ee45f482ad019e 0xf842424baf975e 0x15ec2414bb987be) (w 0x33c1ac862f17d3 0x2adc36886c097e7 0x13b424189df07fa 0x1b460c780e71b22)) (q (w 0x2f343688be9016d 0x85c6a3825f056e 0xd6450c828b1622 0xc8c01c81db019e) (w 0x7dc1d18d46816f 0x2dc1e680391432 0x329a368c0cf06b2 0xf343688b118c7a))))))) (q (q (q (q (q (q (w 0x2de0678359016e 0x1b460678e7717e5 0x33c5e68be910a5 0x73c10186d10366) (w 0x39b205bc039016e 0xc8e19183591622 0x1a449b89611d71 0xc8e19180390142)) (q (w 0x1b4638780ad1799 0x15ec0d98d1d08f9 0xc2c4298b4b087a 0xd6450c81cf0406) (w 0x2dc19186d10072 0x97c6a34853819e 0x6cc5f4cbe107a6 0x2dc19186d110a6))) (q (q (w 0x33c1ac8a190072 0xd647278bcc816f 0x26ac6878a288647 0x332406983591306) (w 0x29f205bc0b7019e 0x1af2368c2731b06 0x394a429c6d11aea 0x140466b49ab84be)) (q (w 0x299c4bc4a7d819e 0x20c59a49798f4e 0x2cd63ce87c10ff2 0x23c43d7829910a5) (w 0x2714724827897e7 0xdf437186e51352 0x2fcc4298d491c72 0xe945e6437d95aa)))) (q (q (q (w 0x26e43684853835a 0xdf41c3870f0516 0xca416681db1b22 0x2dc1958a7d126e) (w 0xdf6067885306b2 0x2f843d08cd31ca5 0x85c5c249b98366 0x30c44bc4bf387a6)) (q (w 0x2fcc0c7837d12f3 0xca46c8860d1372 0x24dc1ac832b03b6 0x2de05b8a7d019e) (w 0xf4c5f082fd1355 0xbf61ac860d179a 0x31844c3823511bd 0x63c0d6837d98d6))) (q (q (w 0x364405b8e35110a 0x2fcc72749ab975e 0x2ebc1ac89ab179a 0x31a40b449ab819e) (w 0x238c46a852311ae 0xc2c5a585011572 0x2f8412f88231d36 0x26ac0d98bcd07a6)) (q (w 0xd645d780b7110a 0x2fa45e640b7819e 0x28640d9830b99a6 0x286418549ab86b2) (w 0xe44d5430b86b2 0xe61ac8cc90652 0x26ae70c86531a49 0x6cc5f08cd30f42))))) (q (q (q (q (w 0xe8c15b870e8f43 0xe40d982fc94fb 0xf3201cc0b70f42 0xd5410b81f71622) (w 0x85e1aa81cf19c6 0xf3c17ec6430a99 0x2924092464386aa 0xa644a84baf9b22)) (q (w 0x5040f78d911492 0x190c0c781ad1012 0x190e32988970f7e 0xa2c1d28c6d130d) (w 0x261a5e6c3d3079e 0x20146368eb30cd6 0x65c0418bcd035a 0x7bc6078d91046a))) (q (q (w 0x232c3dd89b70fc2 0xd5410b86431126 0x7be01c80b703a2 0x39840278c2f1879) (w 0x13e464890d02ba 0x1042dd84630b6d 0x13d45bc84990be2 0x110416e804f11e2)) (q (w 0x76c19680e7124e 0x9e419782ed059a 0x26a41e68383070a 0xa2c4ce8a650d1e) (w 0x261c34c869b0d3a 0x6b44028c6d1d66 0x24344498839181e 0x20c71789291192)))) (q (q (q (w 0x232c4db87e1032e 0x36a46094041921e 0x65c02083d10516 0x9241d189b70fc2) (w 0x224c70c88cb0f76 0x2f6c6c88c0f121e 0x3acc51c88088083 0x1b0c3f289c5032e)) (q (w 0x234c5d78083136e 0x194c44b89170f7e 0x3492020cd910082 0x16da027ccd3137e) (w 0x15d210bc5550bae 0xa0c0ed85db8bb6 0x194c4958555054e 0x474259848e8c87))) (q (q (w 0x3b401f834b0246 0x71c340865b0db6 0x1e1a01fc1970cf6 0x175c1fe847d088a) (w 0x476329858d0ae6 0xba408e8679007d 0x8e432182311a4a 0x1a3c3a382170452)) (q (w 0x25f434c869b14ca 0x210448a83ab061e 0x24ac2aa814f11a2 0x1dba01fc1970ca6) (w 0x3a406d85f90cee 0x4760a782dd0946 0x26746f6838f18fd 0x2f1c2424217946e)))))) (q (q (q (q (q (w 0x16ec2db84450ba2 0x1a6c3a3869914ca 0x19ec0ed8aa68697 0xd2c11482310512) (w 0x1a6c3a3821705a6 0x1dc42aa86530d32 0x34b410882848697 0x38ac1a783c91a4a)) (q (w 0x11ac038404f809e 0xb9c0df85cd08de 0xca4195827b0d5a 0x269402783cd19be) (w 0x39c47a8a75143e 0x196c1a58da516b6 0x1f403f8081023a 0x1f940cb8809007e))) (q (q (w 0x234c49589b70aaa 0x245442088d10f7e 0x194c44b89171c56 0x350c61e8c13181e) (w 0x10452981550882 0x34b4643878c807f 0xd3c2738a710026 0xcac1a4884311e2)) (q (w 0x26dc3f080e701e2 0x34b2027c90f1196 0x340c670864d02ba 0x1c60e983a3054e) (w 0x5742e6846b15d9 0x3574193832b05ce 0x26940388e19069e 0x1c8c6aa88f117ae)))) (q (q (q (w 0x1f840278ad30d36 0x10c44938193136e 0x224c49488cb0f76 0x294c01f8805121e) (w 0x3ca01fc0411826 0x153c4d0854d190e 0x2dc01f8bde8083 0x4ba01fc1ef0072)) (q (w 0x16a45f88c2904fa 0x344421e81271aee 0x145467f872b1a2a 0xd645ed8cd30c0e) (w 0x29e423e404f8882 0x2d2a038c6250c9a 0x28642bd807119b2 0x2c641ac8bdb19c6))) (q (q (w 0x17c426940718882 0x16ec0a0838510a2 0x366c7258b35046a 0x26745328723138a) (w 0x1af435f86c3088a 0x214c4bc86d108e2 0xfec276818f126e 0x380431d860507fa)) (q (w 0x18bc6688ba10afa 0xa2c738826100e2 0x2c646a383a30e1e 0x341c22081db03fe) (w 0x2f6c6c88a1919c6 0xdf2038c359170a 0x1c44428e3510a6 0xe46c88b85031e))))) (q (q (q (q (w 0x1c601f835903de 0x344421e8a5d1779 0x181c28a872b1a2a 0xd6466f8823016f) (w 0x281c0278ce2823b 0x338a027c35903f6 0x279c093c0091a8e 0x1c466f811d009e)) (q (w 0xd6450c81ef0072 0x137c4fb4039807e 0x3acc59a403f8226 0x80c0998968809f) (w 0x62c0278a6680e3 0x47662480a0809f 0x1ea097c14112a1 0x27da099c1cf1a6e))) (q (q (w 0x55662a847b1572 0x26942d58ab90239 0x33b40aa847d0872 0x171c2e28009001e) (w 0x11041ea85eb0bd2 0x261aa834f17da 0xf5400483c90081 0x22fc4d2400997da)) (q (w 0x1065f6854f0a9a 0xca46ae810f007d 0x130c50783010a2e 0xf1c03d85e30c9a) (w 0x19042f4403f87aa 0x151c01f83cd023b 0x245f689b7134a 0x38c201fc0410366)))) (q (q (q (w 0x240c47387d709ea 0x1ebc6d488ee82ab 0x7be3508cca82bb 0x7bc0a787330a39) (w 0x2b8a0aec15d093e 0x5743e588871ace 0x36a4491415d9b22 0x5540ae88950f7a)) (q (w 0x5566c8807d00d2 0x1d643998b3311f9 0x2f746cd41ef83de 0x147c39986a10ce6) (w 0x7be0f78e89029e 0x7bc5338131110d 0x70c0aa8481088a 0x36440898325059a))) (q (q (w 0x340508cee8263 0x16f4574828b0262 0x105c20c84150bd6 0x2d341fe8439171a) (w 0xfbc45f85470a46 0x1040c781b3007e 0x2d9c5f689b70012 0x2601c83d514a6)) (q (w 0x26a4716828b1a55 0x1fdc0c78eb30d3a 0x6cc6308885035a 0xe1c53488231b22) (w 0x8d4145838319fe 0x31ac01c88df1c5a 0x1a744d48699133a 0x6b43fb818f1d66)))))))) (q (q (q (q (q (q (w 0x36440d98c61110a 0x334c411403f8012 0xe401f899913ea 0x2d8456d40098012) (w 0x28446878724807f 0x2dd466f8cff18fa 0xe400482b31a16 0xd3c1aa84128263)) (q (w 0x241598d0b0262 0x7ec46041318072 0xd642f58a090c16 0x342c1a7835518fa) (w 0x337c68041558566 0x342c0e78bd28387 0x17a413381c30566 0x342c098815513a6))) (q (q (w 0x2601c80090566 0x227a01cc57b1659 0x229444e88ab0dc2 0xdb44554131914e) (w 0x55600088a7114a 0x12a0e1cd3307f5 0x22ca0f7c473146a 0x25c4fb42038ad6)) (q (w 0x98614b8e2e8423 0x1c60ff81f500e1 0x1d5c3f881930f51 0xc9627d840e83eb) (w 0x2022c3d50089 0x1e84000434b87aa 0xdb60c8871086ab 0xb8a1bec6571a11)))) (q (q (q (w 0x2fb453f42e38caa 0x104e6298afe881f 0x2db420bca21084d 0x109e6298cdc8833) (w 0x3921e1c1d90785 0xcf435240e58372 0x84600282108863 0x17220c2c0f10309)) (q (w 0x1324249446f8cae 0x4de0dc8136890b 0xefa249c6550de5 0x2e9a259c3ab0002) (w 0x194c51344c38076 0x13ee000870a89a7 0x279a185c30b0645 0x6440c2432386a6))) (q (q (w 0xa5449e8188830b 0x2446c8457b8106 0x175e1458dd88b93 0x17c66158c4913bd) (w 0x2f4a302c1ad0a95 0x182e1598cff1a56 0x225a321cc630869 0x31b432988090282)) (q (w 0x1efc32987ba8cab 0x19de32180088cd7 0x149629385250e01 0x2254039823900bd) (w 0x2e3c293848b155a 0x24442258cb509ea 0x248c47987e3107a 0x1a640a180090f7a))))) (q (q (q (q (w 0x1a74389869b0e46 0x2de43dc40739816 0x148422588ef0fbe 0x302c34c89d700e6) (w 0x201c48080090286 0x6cc0d681b1031e 0xacc6d48d9080e7 0x1ef449188950516)) (q (w 0x24040d9818f0bd2 0x233c31f8a8a8cf3 0x244c03986790b8a 0x35aa039c653086a) (w 0x209c71f8e17030a 0x19e60738e9c830b 0x37940ae897f11f9 0x3644027869d1352))) (q (q (w 0x10f4304851682bb 0x57429185470c9a 0xca433c832682bb 0x314c3968b808653) (w 0xca417385450a56 0x24239815d1aba 0x6cc0d681b1031e 0xa2c6c8856900e6)) (q (w 0x49c03d83cd0bc6 0x29a403d85691c7a 0x1e42e2847082bb 0x1c9c540864b08b6) (w 0x7640078661029e 0x11cc4b281851ada 0x6b40d8818f0012 0xd3c03d85690366)))) (q (q (q (w 0x5741e48d2b0792 0x15a43058a6900e6 0x4cc6a2400f80f6 0xe7c1d183c519c6) (w 0x10d403d8569001e 0x6cc33b400f8ca6 0x32d4245852480e7 0x173c32c89250286)) (q (w 0x20243df890300e6 0xeac00788d1122a 0x6cc0d6818f0012 0x1ce07887d6801f) (w 0x1242007c00f019d 0x33c33582b31422 0x24404287a30f6a 0x240d9800f00fa))) (q (q (w 0x19ac4fa8aa0801f 0x96c5504079801e 0x364403c8d9f06aa 0x3c0048091010a) (w 0x2146c3407980fa 0x1e603c80ce8267 0x148c330895d1ad9 0x2a6c4cc80090a9a)) (q (w 0xf4c4b28b89070e 0x5760078aa10586 0x57413282670099 0xb0c5c483d306ae) (w 0x3c4fa404d801e 0x15344eb82c482bb 0x266a0c2c97f0d7a 0xa2c1e883871066)))))) (q (q (q (q (q (w 0x35b42258235030a 0x38fc70b8661028a 0x2a844cc807919a6 0x1e6004800f02ba) (w 0xa2c6b581971b51 0x2a841d283d10252 0x1cdc71f804d1b0e 0x574007899900f2)) (q (w 0x1e439b86611ada 0x3e0ae800f1332 0x13640486531009 0x39ca03cc3550c85) (w 0x194c44b4129973e 0x1e4067415d9126 0x341a007c009001e 0x74c0e6807999be))) (q (q (w 0x33e2b7800f06b2 0x391431a8d371b0d 0x12343cd89fb09da 0x24dc0c783590012) (w 0x34820c2c1b3001e 0x96e0e7800f06b2 0x61600484070309 0xf4c669825b024d)) (q (w 0xd643068c35030a 0x33e0678127801e 0x3a120c2c1f11b21 0xc9a0f8c0091cca) (w 0x183461a8e531a8a 0x7c4132c00f06b2 0x297454c41f18366 0x2f6c68a8d1104cf)))) (q (q (q (w 0x181c39583230366 0x2423981f1039e 0x9920f8c00f06b2 0xf4c162ccd304b6) (w 0x33c007835903e2 0x271449b804e819f 0x338c0ed82770d86 0x337c1e68d910516)) (q (w 0x13240ac8a7d0746 0x33c525818f03a6 0xe2027c00f06b2 0x39146718b810872) (w 0xd6428485010c6a 0x246e88039801e 0x338a027c1b3009e 0x33e0078cff06b2))) (q (q (w 0x7c61e98a4b0589 0x13e0078359009e 0xd640048cdf0b91 0x31840c242c5801e) (w 0x2423981b3019e 0x2dc6c8418584b6 0x6cc0c28c610266 0x3c1ac800908e6)) (q (w 0x3c1ac81f1058a 0x7c2027c0a5009e 0x2f6a05bc00f06b2 0x3c1ac86071a22) (w 0x49c28087f8830b 0x7dc10d88011746 0x1e74042800f04ca 0x13c0d681850012))))) (q (w 0x1fe2093c0b70366 0xa2c6c480f10072 0xe8c66f83cd1b22 0x24dc0d687c1024e) (w 0x13c00783590012 0x3a4405b818f03b6 0x338a01cc04f016e 0x2de007835903a6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572993),(1,14794586003383372562438),(4,12953509966),(7,16644579511),(9,1026919682631073939),(11,657604719695413264),(22,8539149479943677134524627072172039),(23,136904701501641),(24,109412682498185),(26,8486322025807343861928),(27,14429577351),(28,1080970025723289729),(31,55617339787097661344317466),(32,132505044271264),(34,136905372663886),(36,11806492703664504242205),(37,9187564034978701901902),(38,1117024659453255708),(39,1080970025722978333),(40,14362787926),(47,126033247002113479417102347),(48,891425031574052344718489354278),(56,932345739857944711),(57,83568924221463),(58,16616688715103144019930474951534026758),(60,69520355899816578263654568),(61,16175136961),(73,2096693378458565422175678352261156432077299289423905832985),(75,113812742217867),(76,113812742217863),(79,576510784042172438),(82,16107184240),(84,933921),(85,1080949679992610849),(87,4722848400468722704410),(88,2351232),(90,594269253716565678909459382412),(91,106115154419878),(92,1819518578539003956),(94,86448526675474819022266387),(98,282270278373146871828672757766),(99,13651108582381641228307),(101,127242468005662085500534803),(102,534854176828936409132123234440),(103,106115154444454),(104,12765664863547799822362),(107,1080977172481572918),(108,70370489188366),(110,576496490189815840),(111,797207507151290400),(114,262473513392659557448776220682),(117,13208765039629923311714),(121,1117010369224900760),(131,78623671582742),(138,87969588199537),(139,72846193157825370428661928),(142,16174784688),(143,8523413676186657964167),(146,1360149213027319825),(148,10469220379),(149,239478555724340992991440336951216474191485872852090890),(150,864774695634083857),(151,17833426938439130822189073),(152,13651626560119993008178),(153,6641602578039987363855),(154,534855084556336815274632355976),(155,2271899778879121177442568313651206),(156,614088687900872197106937569428),(168,122407096840672632358789126),(169,2434136759790973803798492227059736),(170,1035933475196633138),(171,103367400792108542871592982),(174,136355549028410),(176,136905372541104),(177,1085495068377718960),(178,50180385245266858240042181398203031566),(179,1040455772025577647),(180,4722884447410435317786),(181,3408064),(183,792729753228730503),(186,284753714275001728556503113753),(191,1771099123350495215630),(192,14362869846),(193,9187564032778806100141),(195,157232310468630),(196,157232310468622),(197,157232310435854),(198,157231907782670),(212,34759827313132582266470429),(223,873790146729820294),(224,873792345753075846),(225,72846193337987499277435056),(226,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(229,873797843311214726),(236,107214464712872),(243,109411771653779054783848495),(245,10846928735012546469894),(246,10847144907794660253702),(247,616566985757434843652125376704),(250,105563586428961),(252,932345739924816007),(256,1040438728521531560),(257,130304208887976),(258,1035927981128999046),(264,113812742455435),(267,8458685868383992670689152393953309),(271,12323208724203830894666),(273,6826088033726422458510),(275,8597218666330316988586),(283,2170465435547780508135207559380998),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(289,11678351531),(290,11544125578),(291,11678343306),(297,4722884429816101527578),(300,1026919682966642856),(301,106115154452649),(304,1080899647985541163),(305,136905372786861),(306,869295345477451944),(307,1040450824759984279),(311,3288653839),(338,2271877479334687806636249575604240),(349,157240632016918),(352,9187564034977695195214),(357,8855301946026721869968),(367,1338782651207984607975840436797446),(368,282280554095039643588122443794),(369,11806461178465904492561),(371,129757137494162),(382,1548448),(383,117661972979858),(386,12765664862997775466522),(388,31606166133276965496078020243272295203887317729286),(389,9187347844051491758214),(401,9187559539074045223080),(402,119311441690744),(420,116010759012502),(421,16712081537),(422,11585037213481465954351),(431,8892199941622327533721),(437,9187505471138766872729),(438,1288077326143430681),(439,1116998273120780461),(446,11806425149670160719904),(460,247606446115881701997610811420),(462,869298643206905946),(464,1292583126337929242),(467,10551929466764516515865),(472,1121531012155121824),(473,101167352111273),(474,11585037196439035723823),(475,1121521664561520785),(476,136904768725208),(477,4828285576670432177931104467669742351640838158),(481,8412526041763293757582),(490,16712081601),(491,1540348726412509251),(494,29922832695026112912244742),(499,14794739153262386675778),(508,14497112150),(511,16617114724944771795730637837180223498),(519,1117025214578606280),(520,12027736546106405347334),(521,8486475169637500305608),(523,1035945575932575944),(524,1035945575932559499),(528,1040455772629557383),(529,8523413693231168536710),(530,8486470661086043586694),(531,8597218685024632193230),(536,36574249186331140179812377),(537,36271648864092855810228258),(543,2353044271366085089298874074783786),(544,227),(545,105563585986593),(547,2028466290842674116885172300431366),(552,262471398731836522570574807046),(553,1026942224968188046),(555,130305953980587),(556,13691871370),(566,9150512907648506642489),(567,792351447766887042228163149856),(570,576519582752784426),(571,7018560560291902968519433935601686),(572,1504245711217672206),(578,12618392664777339625542),(579,15053052125886106165314),(580,4722776346173823598621),(583,14942371661443848749073),(585,72846488039983529633185824),(589,62264402427952780426870813),(594,12470404365078758055954),(595,576474497675304974),(596,136355885252788),(597,8707854095876281778322),(601,1441187618913386528),(604,203417369329699),(605,9187514494832977969346),(609,126458401448087),(610,576487143736950822),(611,109413756493959),(617,544997684231733304),(618,1540279456911474710),(619,1540279456911376406),(620,1540278906820018198),(621,977399330801049742),(626,118761685803158),(632,1116998264596930615),(635,869290946692645017),(636,7600707147087380480022),(637,1035933472109625382),(642,136903627759817),(645,1288077326546059289),(646,9187505488733100589209),(648,13490135185),(650,136904768413877),(653,1558296054712647754),(654,1558296054712647706),(655,1558296054712582170),(656,1558295504352788506),(662,1121515068901155010),(666,1026942224498704541),(667,33853944681719847509622818),(668,74962293182703810020827330),(669,12765628834750780792858),(670,7600743172038122463310),(671,10551929466763308433433),(672,3247018808627060539418),(673,9187514501980541804748),(676,120960708771993),(683,194620672491619),(684,1884387),(685,55010331046479033889194010),(686,8892141388229699272872),(701,38688024574639534145486865),(705,1558331239151779868),(712,1288055334098911249),(713,1288115261442097174),(714,136904768413849),(715,13282196226605859799080),(717,12766074746088867758106),(722,1932092074401251350),(723,1441257444344545336),(724,1080992019110232232),(725,1117020816129196200),(726,1117024664621220008),(737,1639371844329504812),(741,576487143736918030),(742,131957301805228),(745,38689869442725882091987023),(747,96218407903247),(749,13208449783257289736230),(755,1288129556637212686),(758,3506368),(760,8523413693780991590574),(761,13651113095330339184727),(763,13651113095330674696242),(768,1040440377453437071),(769,1675405039931916340),(770,120960776151197),(775,16107044891),(776,576490992228941846),(777,9150620988535831134255),(778,104878779481598909382877239),(779,4722884429266077171738),(783,576527280542253112),(793,1121523865061097589),(795,927827290380312609),(802,4722875425365424463904),(803,16616688715104353277841031299877453839),(805,16175046832),(807,8560329705974331457736),(808,3539072),(810,1117024659453255707),(813,14351864145614343323654),(814,2941243),(815,14499438098204019736582),(816,98967590600762),(817,128451098641342737766514699),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,1117024658647949328),(822,3449143),(823,3481969),(824,1769629),(825,3547451),(826,3383424),(829,14315123789751604543522),(830,111230326070596805665177648),(831,3481873),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(837,3318037),(839,3449113),(840,3547417),(841,3416349),(842,8892357570907484659857),(843,3383583),(847,103371644007116257754800150),(848,3547423),(849,11142342363015744405542),(851,503637843795665278203456558679590902759458),(852,3187015),(853,3186983),(855,2150183023526277184971203076702218),(858,136904701575337),(861,3383599),(864,1771099121151471960078),(866,3547439),(867,576524531696025650),(868,11437526296992653131814),(869,1612345298024734790),(870,1734183115005916004366),(871,3383607),(873,16624574905800796888285198),(874,132504171708576),(875,11843327642267988451354),(876,3547447),(878,13356375013869389955087),(879,4722848401019082522671),(880,111829881547431942942285874),(883,13208332681418425950255),(887,117657945169943),(890,38688024556625685391785998),(891,3547457),(892,14647165200672710262850),(893,2028448957264014187361744988487686),(894,2028404388097574244853803695472654),(895,72846303946340462097801271),(896,14942313105852063088706),(897,1035908187906162790),(898,15052993570294320398402),(899,80273610948722),(900,1116998272919207993),(902,1085494517547597938),(903,1121502422705299632),(905,3481935),(906,3514703),(907,1115127105272572548936901141727482351823437830),(908,702641815480746012),(909,3187027),(911,8560329705972183711912),(913,3449175),(917,136903694680245),(920,3514715),(924,1288072927291588630),(925,86445317270823745631150108),(926,1288077325875019802),(929,684626315781464088),(930,2028436574841048498591740620718112),(931,3449191),(932,106115490029721),(933,1288079524898250777),(934,7342200505934513651737),(935,111230325503078931186376752),(936,3394610777814538125334),(937,163354646046384696539016463816118745096239),(941,3481963),(945,7896138818633998917771),(947,124528251295934270784405529),(948,3210003717241516040217),(949,10469728283),(950,3449203),(956,576509136654090295),(958,3449209),(959,2332704912893443004169322554957849),(960,1558296054712647739),(961,576493741612023834),(962,122408203798455938494070850),(964,576496490458251296),(965,1116994424628682904),(967,3440768),(968,3473536),(969,1288059731944095769),(970,14497177738),(971,38688983926947801589170246),(972,299616552525258930575983132742),(994,684627416971264024),(1012,9150670554527394300072),(1013,963152109616575732607795412998),(1029,72846340947973834312057026),(1030,576496490458316832),(1032,819754099772031030),(1034,80273610948666),(1036,864771402066083904),(1038,12618090910408166268998),(1039,8892366596801189044418),(1041,927840490828922958),(1042,9187505479386580361361),(1043,963869287847886934),(1045,80273610948698),(1046,136905372786883),(1047,7383693398171521643463519716663340),(1049,1310813),(1051,3394610782212584636438),(1053,96718788228419618752167965),(1055,4722848418613416312911),(1057,100616455241874),(1058,819750799357165583),(1059,136905572950073),(1061,96768768704678),(1062,13761568335255637671942),(1063,1121531013564825817),(1065,136902151168157),(1066,596756922740532746383950880911),(1067,1117024664621359281),(1068,12765561280206010277917),(1069,116009685147786),(1070,963148483613934191257938182154),(1072,972895730905047175),(1078,134156258082877),(1111,14362001441),(1114,4722852930459380867114),(1117,100059182391339),(1119,14564319433),(1120,1117025214175764678),(1142,15200626059232449781792),(1174,1080969473349263407),(1175,116010826260627),(1176,3506304),(1177,13892944043),(1178,2629919),(1180,2941231),(1181,1035913683047817277),(1183,1288079525166710806),(1184,113813010899089),(1185,9187564044322335940742),(1186,13872496542763753201752),(1187,15435874331),(1188,3088695),(1189,576511335945879578),(1190,4722776342875020197913),(1191,127008761110697),(1193,3481959),(1194,4722884455657577693222),(1195,1035907085977903119),(1196,576527279736946744),(1197,544999334170386520),(1199,13893189703),(1200,127008023109834),(1201,74962256293719262832951494),(1203,11142297321521979711530),(1205,11806425149669892284448),(1206,105563586494497),(1207,11584848044703789326362),(1208,75264192533143952200892568),(1209,8855301932278463569979),(1210,13892698183),(1211,1504245711217672239),(1213,8486466157489234174016),(1214,1288079525166710798),(1215,11142315338119512449038),(1216,7637848342013284106256),(1217,16443138194),(1218,14429716633),(1219,1771099123350495248398),(1220,2629947),(1221,767614100285683728870908674075),(1222,1044962122311065775),(1223,559606930624056423382736355374),(1224,4722659249833927426065),(1225,13490192537),(1226,16711418009),(1227,125907034644600),(1230,3416379),(1231,1292565532004139034),(1232,125357345996953),(1233,11437233557518913028111),(1234,125359158264002),(1235,10738671706),(1236,3481903),(1237,9150666023438097121409),(1238,2066283055127843782678),(1239,1292580927314640918),(1240,125357345939601),(1241,508942495779250208),(1242,2547999),(1243,125357346267289),(1244,7121271975400650711160),(1245,4722830383871055749134),(1246,869290946961080477),(1247,106114617548960),(1248,8412679174597394219031),(1249,1040432131183337622),(1250,3514655),(1251,1121530459983323305),(1252,856757874586225719177231654945),(1253,100066296799286),(1254,7932924192900087103622),(1255,14315123807345938333762),(1256,14430003350),(1257,1085473625686343855),(1258,14765203601),(1259,3416411),(1260,2842967),(1261,125358822719682),(1262,1121528812863504568),(1263,127008023109774),(1264,8892371100401084678320),(1265,59822521210098784730594229708680224808),(1266,1396163716999208998),(1268,16174915760),(1269,1085494517078286505),(1270,70370891874318),(1271,12765628834200420999194),(1272,113812742463627),(1273,1310877),(1274,132504104575136),(1276,1035945575462789254),(1277,3247018808625516978190),(1278,107215268880409),(1279,1040432130981970062),(1280,1040455771153162409),(1281,126450683011155),(1282,85769557909565),(1283,15503745190),(1285,4722830383870988599310),(1286,13208413754460270542886),(1287,136355885293748),(1289,1035913683047768091),(1290,109412029908202684592807978),(1291,70370891841550),(1292,16711983288),(1293,132505715417264),(1294,96718788228417968880746513),(1295,118211392684167),(1296,1695939),(1297,1035927975893524519),(1298,1080963975791370294),(1300,113809588076679),(1301,104579684274942151886290970),(1302,7342742365850772844723108072390698),(1303,38385170492571267276562905856058064922),(1304,91282754745906969293742122),(1305,64474048483590812123112580156039102481),(1306,9187505488733838868674),(1307,3416435),(1309,11142315338119445266446),(1310,1116998267818156087),(1311,16712081522),(1312,1396163716999209010),(1313,508942496047685664),(1314,1116998270905163831),(1315,1445688469694529562),(1316,136351119769643),(1318,1286289),(1319,96718788480624496352821280),(1320,1121528812863414441),(1321,1581213),(1322,96216797241383),(1323,4036587345214876296287292840751223722029154338),(1324,86445317365402086047965238),(1325,1116999922856960055),(1326,119310837670039),(1327,96218677321870),(1328,11585073225236054728730),(1329,3209985700644520198170),(1330,3416427),(1331,117657945194519),(1333,121509928083654),(1334,1080943079768596527),(1335,83568722632727),(1337,9187577558973267247304),(1339,927825091357057057),(1340,1026942225639629000),(1341,864770300876283968),(1344,1026940026482163906),(1345,1121521664561520797),(1346,1121521666105114818),(1347,100616455241779),(1348,1116998273120706712),(1350,864749956622573611),(1351,886434588447054839993682411584),(1352,1035933475129811008),(1353,14496800913),(1354,1427393350175690777636576004053539818221813778),(1355,968389382498762887),(1356,15503769766),(1357,106115020226720),(1358,2028404386284037923462673126735878),(1359,1040432681274704047),(1361,136905573728361),(1362,132506990739505),(1364,15638012064),(1365,932341341543014539),(1366,2028466291749516060052333485178886),(1367,136905573990569),(1368,927847086018904097),(1369,869290946759630990),(1370,1288077324331466777),(1371,576509136654090262),(1372,14765531281),(1373,13651626560120932646962),(1374,693282995252667918627511648273),(1375,1292566082363932698),(1376,10551947485560401297437),(1377,136903627784342),(1378,2066283061724913516558),(1379,136905372786864),(1380,9150670554529273585864),(1381,10551947470165225160721),(1382,1026940025743884441),(1383,1116992773347090489),(1384,12765628834750780792861),(1385,1288061931168702486),(1386,85772108693537),(1387,96768767647759),(1388,4722830402015615115286),(1389,70370891874326),(1390,9187505476087911219233),(1391,123324084731801904668377138),(1392,576504185160384529),(1393,34759975017706602023297038),(1394,576504186167099414),(1395,1085494518957400233),(1397,4722884455657577725994),(1399,1950144406665560086),(1400,3408000),(1401,3514711),(1402,14496768145),(1403,14765719585),(1404,576493191252230170),(1405,576491542320398358),(1406,13892149319),(1408,13893189767),(1409,1040456873080905932),(1410,1802273),(1411,1802329),(1412,1035891143395270746),(1413,13651113095330674720818),(1414,75264635363109006095343816),(1415,16711909591),(1416,9187559539074447900839),(1417,1026942225639661710),(1418,15906570445),(1419,15089733922307694616582),(1421,13208413754460270772294),(1422,117269494144196338226946082),(1423,1080969475363061820),(1424,9187577528181639495819),(1425,487304290122605574901487157182466651111458),(1426,1121523315976364201),(1427,132506520658095),(1428,1121530463808970968),(1429,1558304301049856011),(1431,828762948696744071),(1432,108203104088588605979025455),(1433,1558296054712582203),(1435,927827295346475041),(1436,576493741612089370),(1437,106114683740217),(1438,1310809),(1439,1117010368755138712),(1440,1040450275608510671),(1441,136905372827879),(1442,1288072926284955665),(1443,824254949143756935),(1444,96718234826095207838384153),(1446,13893206214),(1447,13892698187),(1448,127008962429102),(1449,14765236369),(1450,13758603409),(1451,544971292731113504),(1452,576510784042172430),(1454,1026939475719635101),(1455,1414234198319259698),(1457,106115489857593),(1458,284758551638698843234070356047),(1459,1597518),(1460,1121523315976626377),(1461,96718788228419618550841369),(1463,510089330380716707653997682720),(1464,1121528812729393328),(1465,127558852821031),(1466,106115221545105),(1467,136904701403248),(1468,4464503924086947323918),(1469,576504185160417297),(1470,9187523509178924023992),(1471,1288077323928805393),(1472,118761685942470),(1473,247605539200129040543652315146),(1474,72542670448848202592682128),(1475,1085494518957547718),(1476,1085473625686147217),(1477,576524531696156754),(1478,132506990485703),(1480,118207567044679),(1481,1630361895557636173),(1482,13318999609771288756258),(1483,127008761258150),(1484,8486479672687170011270),(1485,14765531293),(1486,16617195862012337906097615701350211602),(1487,10469466139),(1488,1044962122311327951),(1490,127008090284233),(1492,1666466566462398514),(1493,117659959230487),(1494,136903627743435),(1496,122105197422654854925770786),(1497,1035947225669820618),(1498,136903694721208),(1499,16616688715104353167133541411229655046),(1500,13893132430),(1501,118761685901513),(1503,136904500068512),(1504,123616834470152191827386402),(1505,13208413748962376736809),(1506,1288077325875019790),(1508,819750800968704143),(1509,7464543302034975121872213387386988),(1511,13893156879),(1512,8855486620551492485288),(1513,8412539555311223431340),(1514,10551947485560669921312),(1515,14430101705),(1516,96718788444595699669467183),(1519,1117024662808698958),(1521,1121523315305160857),(1522,100067437764751),(1523,12618090910408166268950),(1525,27808651550416138681237526),(1526,1974501),(1527,2066283061724913541134),(1530,932356186829086859),(1531,119311374639250),(1532,8486322025257252274310),(1533,282280555164959807612756787240),(1534,96218408665226),(1535,1044962122311000233),(1537,106115020071065),(1538,1026927378205712529),(1540,1040428282691272873),(1541,1288079523354746894),(1542,96218677100583),(1543,136355549028458),(1545,136355549028442),(1546,16174669997),(1547,316932297315501115712523730970),(1549,8486470663288824971398),(1550,71947061667895796566125446952206467086),(1551,1040432681274695830),(1553,968387731553378443),(1554,1040455771824242862),(1555,5387097863744825597981),(1556,1040455773166624934),(1557,69823804979453883109982342),(1558,16711983319),(1559,2089335797133173826439968242941962),(1560,1080943079298834479),(1564,3367548648892260790728930442054176270729756678),(1565,11437499272096421175334),(1566,1117024664419311718),(1568,8855486620552029077654),(1569,13060772240176380764199),(1571,75264635255000071962632344),(1573,1072111691360620170398830813226),(1574,1121528813870399654),(1577,14497276099),(1578,14832722058),(1579,1049465171377447046),(1580,1035947225669755014),(1583,131955220938810),(1584,113259361722383),(1586,4722776353871411855374),(1587,1540279456911474743),(1589,113260167282715),(1590,131951865233435),(1591,927847080649941007),(1592,163425616307353245215308726278),(1593,797233348962942992),(1594,98967590600818),(1598,8412526042313250930856),(1599,1414180314800414770),(1600,864790096045736000),(1601,927847086019190848),(1602,864749957629435968),(1603,1026942225639727298),(1604,12416573609),(1605,121510397894802),(1606,792356585258758943291015036960),(1607,8486322008206566809616),(1608,1026938926232256672),(1609,532372856547274895651708911754),(1610,1121502422503882858),(1611,75264155684704447117074579),(1612,8486321992267675230262),(1613,6715263390865646919705),(1614,1080949682140209180),(1615,1121502421899878560),(1616,1040455770549117063),(1617,10551947481162623344672),(1618,96768768532615),(1620,1769505),(1621,1040428282691289257),(1622,13577348635934797389872),(1623,14497095825),(1624,1121528814205984944),(1626,32342160285471891928596494),(1627,4722659249284238802973),(1628,1117024664621359272),(1629,131957033476281),(1630,13355929156955920621615),(1631,1121523315976298665),(1632,8412710711339724832925),(1633,14497095833),(1635,9003074067446503940253),(1636,1121502422369714342),(1637,1288115259294613518),(1638,1049435481946030249),(1639,614076596982460083579682824349),(1644,2007256),(1647,106115221545133),(1648,96768768655499),(1649,101167352152230),(1650,1288072928499548177),(1651,1026932878246936729),(1652,1099010816069042349),(1653,74962256293718159898493070),(1655,113812943519882),(1656,136902151209113),(1657,1288061932712206361),(1658,927841582420713487),(1659,909827189817065526),(1660,136903694753973),(1661,13208386729564038815782),(1662,128106460790951),(1663,106115154485424),(1665,130303940485286),(1666,8855473083357954695207),(1667,8486331036855224877224),(1670,132502963740838),(1673,13892935819),(1676,9150666051479267508390),(1677,79170139275279),(1679,14462490573459618586630),(1681,58639691477378641496719494),(1684,13355924648408021327914),(1685,16174678189),(1687,7600851288121161212048),(1688,1085494516071661743),(1690,708171221461708926612297605152),(1693,113259362271345),(1694,131955220938866),(1695,125904550895649),(1696,124806650757288),(1697,74962256293718160435437736),(1698,1026919682631073959),(1700,8855085706165807865899),(1702,1121502422705234089),(1703,931005871798895127404382470200),(1704,1085463728873414798),(1705,91277847448039477437923375),(1706,103367622207080622914215958),(1707,576510782230208526),(1708,2028374673607142817089751238328326),(1709,2028404388097315963414624241598479),(1710,968375087236817043),(1711,1040432681274720431),(1712,132506654736553),(1713,106114684625049),(1714,11437499272096421175318),(1716,569507429804526140724150132768),(1717,810742502202212376),(1718,98967590600810),(1720,8486430115490425069607),(1721,3039519),(1723,828762948898177171),(1724,11806492703664571342873),(1725,2213875024314650247182),(1726,11437247068317056942099),(1727,75264524642109965081100456),(1730,1819518574713471015),(1731,810742502202146832),(1733,1035926881885814886),(1734,16175136989),(1735,106115490054177),(1736,1425454),(1737,16711983320),(1738,91282385702865980080119822),(1739,83572548124705),(1740,4464621008333423632416),(1741,1288108665379086368),(1743,869298093920878737),(1745,702631914573660174),(1746,1288115259294613526),(1747,1288079523153321998),(1748,32342123247851515010088977),(1749,411078048925822023393198867443441444667426),(1750,10847144907794660253719),(1751,136903694655641),(1752,7342512083313423121744144143638577),(1753,869295894964731965),(1754,1914089222441812010),(1755,932341891634380939),(1756,8523413693231168536719),(1757,14351864159359312551942),(1758,1121521664561225873),(1759,136905573728409),(1760,1286297),(1761,70126220951324129169359015),(1762,14462706763836066160646),(1763,16711360545),(1764,9150404794861318774800),(1765,7158165463545855164550),(1767,1396207697397170198),(1769,2028404386283927211470834052063238),(1770,13872496542763753201720),(1771,1288108661419540502),(1773,14351864157160289263626),(1775,247607957310063223079140941863),(1777,9187505490931452477597),(1778,7600761170491632517134),(1779,7600761190282103619606),(1780,125357345972377),(1781,1121521664561250461),(1782,112443752355270242096021554),(1783,10884029392041627942946),(1784,1288142746280001558),(1785,8782736489774992637541603795533838),(1786,284753715345052496971002429465),(1787,1121528813870317752),(1788,14942159963120948363279),(1789,11142099159290017587238),(1790,117659958722583),(1794,32342123274879160088264721),(1795,127006680727726),(1796,5756032705081943482384),(1798,31131869213123432084062225),(1799,13208332681419566997542),(1802,9150512902143969075257),(1803,810742502202245148),(1804,1080962878159519856),(1805,111829881506892948957519927),(1806,27203930336646697224339496),(1807,16174784685),(1808,136905372786893),(1809,487301631484064890391735115939970007236679),(1810,11437733490063571353655),(1811,106110926061674),(1812,14832697458),(1815,131948911910955),(1817,113253590360079),(1822,132504104665261),(1823,98967590600794),(1824,16174817453),(1825,16643981339),(1826,136903694672053),(1827,86445796863649464919375904),(1829,1288115264999538735),(1832,14497153138),(1834,34759975017706603835293718),(1835,3247018808625516986393),(1836,1085494518219399344),(1837,932353984181616687),(1838,828760198038306870),(1840,9150666051479267893455),(1841,3247018808625047150606),(1842,127006546518185),(1843,1040450275608486038),(1844,132507057529009),(1845,864770297587572761),(1847,129757137567861),(1848,8855504605810728960144),(1850,10469457947),(1852,616566985941969825737838313646),(1854,1040455771018895529),(1855,12953198685),(1857,1292583676697788442),(1859,1769685),(1861,14497095837),(1862,247610677356250354299502420008),(1863,106115489988765),(1865,1288072926284922897),(1866,1414163272303001629),(1868,4722776353870404911121),(1872,1085474175777505425),(1874,79172488536143),(1875,113812541128848),(1877,131957033500857),(1878,1121515066753458342),(1880,648581026087968817),(1881,1288061931168702478),(1882,100617193644201),(1883,1771099123350495215633),(1884,117657945956491),(1885,11142090152090762821673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c39582670645 0xd64195800908e6 0x26e464e4127801e 0x13c306800910a6) (w 0x3c1ac80391992 0x1c3c58880ce8073 0x992027c00f06b2 0xd6412d832300f2)) (q (w 0x172a027c04f001e 0xe423981b318c2 0x260048d910516 0x7fc004830b1709) (w 0x13c007835903b6 0x26e4164400984b6 0x18340048cc9016e 0x2612d800f06b2))) (q (q (w 0x337c0fd812704c9 0x3c1ac825b0012 0x39941324009809e 0x243878cff0746) (w 0x3c1ea800f009e 0x28dc2fb8a028013 0x4340e4400f8d8e 0x3bc437404f821e)) (q (w 0xd1c44b40798fae 0x88460440b78f96 0x53c44240cf97fe 0x53c4f7412791ae) (w 0x2e7c55f8cca830b 0x7de19e890283e3 0x7fe6658e750311 0x28a10dc94d0fa5)))) (q (q (q (w 0x2b6a051c007001a 0x13c4431425b81de 0x22a419c892884cb 0x86c442426790f2) (w 0x21fa10dc8d710d6 0x227c44d87a91d32 0x24447042c58002 0x45e15781168617)) (q (w 0x15642fc82cd1385 0x2bf440e43298aa6 0x1a6c4eb87230a42 0x21d21a7c49f0d32) (w 0x11c06643558202 0x336260880a808f 0x6060c0800900a1 0x392095c0530255))) (q (q (w 0xe041bf80590496 0x8ac1c58c4a86af 0x144453c4359851a 0x10d64a0854f13aa) (w 0x193222dcb551921 0x26544b64471909e 0x12461ae8dbe8917 0x4400a8c270e31)) (q (w 0xe7c3a444f18016 0x2b3402389a48a13 0x14cc0e781d106ca 0x1932023c52f0a56) (w 0x2c542e643658762 0xfe4197877e8763 0x1cac43488830fa2 0x1fd43838e451b5e))))) (q (q (q (q (w 0x4400a88b903b2 0x148c29989a50016 0x167c11085690a8e 0x235c3a288888a4b) (w 0x22dc47b886f113e 0x21470445599052 0x41298b59058a 0x2d6404287bc8b93)) (q (w 0x1726000814f0b92 0x1a842e48d1b03fd 0x17260008a250ca2 0x172444d849b0fed) (w 0x19aa24dc0010ab2 0x26a44988d950106 0x24922acc69d138a 0x17264538877149e))) (q (q (w 0x220c0008cb71131 0x63c14586310792 0xfec29987f50c76 0x151c295852f03aa) (w 0x1122e5c54f0b3e 0xfe446185a916ca 0xfa445c88cf118e 0x2d3463545f78b0e)) (q (w 0x20dc6b4460982d2 0x6cc1538d911756 0x182400080390362 0x63c24f84c90516) (w 0x14bc29985230a9e 0x34d46c846098a8e 0x63c5788001054e 0x1ccc4eb86a10a9e)))) (q (q (q (w 0x18242258b650a36 0x10e42d185870a66 0x148c2e585f7134a 0x127c0ea8547039a) (w 0x182e0a288908c13 0xa9c6c886a11b35 0x147400087330366 0x153c0c7860b02d2)) (q (w 0x14cc24f86091006 0x364228ec5470a46 0x37f43d88d971c1a 0xadc1538cf110de) (w 0x97c14580010072 0x101c5a688d68c13 0x18243c889530ae6 0x10e429784c90b0e))) (q (q (w 0x148c2fb89a50b46 0x23ec2aa81d5039a 0x151c28e88fd0b96 0x147c0a288948a3b) (w 0xaa410f46098e5e 0x112c30487131a76 0x2404493852308e6 0x87e2a38533100e)) (q (w 0x14bc10f8b4d11c5 0x147448e89230a8e 0x17dc4d284390b46 0x151c0e685230b96) (w 0x2e040c0421f83aa 0x17dc4d28439043e 0x148c0ea81cd0b96 0x1f4210fc5470a56)))))) (q (q (q (q (q (w 0x147645c88690efe 0x227a0d4c1a910dd 0xee22e5c00101ba 0xb1210fc547043e) (w 0x10542a7818f01ba 0x274427489a51362 0x4544836f0216 0x153a1b7c32f03aa)) (q (w 0x151c145836f0792 0x15644be436f843e 0x31845d28de50c26 0x2f5c6c880090a46) (w 0x7541458c53134a 0x63c15382b70a66 0x87c1b782b9079e 0x126a12fc25f0a8e))) (q (q (w 0x4d60c781b5026a 0x341c6468b6f0c25 0x4d415489b11b22 0x14cc29181cd0516) (w 0x363421d8bbb06de 0x153c0c78b810872 0x26945d286510dee 0x97c00081d518a6)) (q (w 0x74c2a3852b043e 0x97e19c8492826b 0x269215cc1331045 0x26921b7c8991146) (w 0x14cc21dc7ff0fea 0x223444189a48937 0x15665cf8e748a57 0x226a2fbce83030d)))) (q (q (q (w 0x612304c7f7071a 0x65444c460b893e 0x13d43b346138fea 0x190e11a87828c77) (w 0x26746b28b3b14c1 0x196634d866d0d32 0x227a1f3c45d07cd 0x1ec233bc7d7066e)) (q (w 0x249a33cc89f0336 0x174c3ee46a59d4a 0x3072356c7d70fc6 0x449687bb0336) (w 0x22a441c890d1192 0x226c29f87cc8da3 0x1e443ad85b48db7 0x444f88a70896))) (q (q (w 0x2484370891a8de7 0x1c1e478892711fe 0x264a385ccb90a9d 0xa3c13a470f8362) (w 0x196c34281ed045a 0x38434386890d56 0x2af418e84b105de 0x101c20480c90242)) (q (w 0x2de4347866d1352 0x1a6c34e89fb17de 0x1ff43f9873b010a 0x6cc3ce818f0fce) (w 0x1fb419e84f501de 0x1aa4343422d8012 0xbbc02180e10822 0x1a3c09081230962))))) (q (q (q (q (w 0x62c5bc869b0192 0x2f3c562404389ea 0x1fb419e80ef031e 0x8b45e787f68813) (w 0x1a2c2f780b88d0f 0xbbc2b880e10c42 0x19b4090831d0962 0x1a6c064877d0d1e)) (q (w 0x1024343818b16f2 0x3bc0d9879d031e 0x243f6833d09ea 0x2e61fe822d0fee) (w 0x1a6c00f868f0245 0x3bc5f7818b0086 0x2e45e7833d09ea 0x6cc3ce818f07fa))) (q (q (w 0x8b43fb80090fda 0x12dc3cc8804803f 0x7b407082b30962 0x76c3598689050e) (w 0xc7417786650006 0x48455e80bd0636 0x1a8434886d91b22 0x1f4040808300fe)) (q (w 0x7c26b89fb0e52 0x1f9c3f984f5067a 0x3bc0d9879d031e 0xe6a001c0090fda) (w 0xa2c374807d0dfa 0x82c14186830512 0x8a41188d9103b6 0xd346b2831f05e6)))) (q (q (q (w 0x26743368c7f070a 0x1fcc15d86990d36 0x15643fd87e70ffa 0x1fbc40382d91006) (w 0x10e7118572803f 0xd1c3f680090fe1 0x29dc44d40b9867a 0x2f9c4ec8858817b)) (q (w 0x3d456c40c9893e 0x2e605c87c081c3 0xcd458e8dfb0cf5 0x3ec6be422d8662) (w 0x24fc0a7834e85df 0x11942da434f81e2 0x82c2ba440988be 0x291c0244215842a))) (q (q (w 0x1554447445f871a 0x326443b44659122 0x12de2158b1a8963 0x1eea2b8c71508f1) (w 0x4b2310c8a90336 0x228c44c87a91bd2 0x1eac3da8de88d07 0x6640cd86878f36)) (q (w 0x1a260fa86838d06 0x185624f86150f01 0x26600480991031 0xf4345c03b1085) (w 0xf600488190132 0x364204cc14f0a41 0x4b450b468f83f2 0x2400080e70212))))))) (q (q (q (q (q (q (w 0x9a403880831086 0x206434780090f52 0x3072038c03d0012 0x23343de812d8106) (w 0x4b614a812c8d1f 0x16aa374c34709a5 0x17cc47447119552 0x15942af88f71222)) (q (w 0x3e0078af08be7 0x28a2392c0830f75 0x6643f247278066 0x1cbe09686508e5b) (w 0x2dac58e8dbb0a15 0x243441c88930e6f 0x1bdc14b87e11192 0x17b432880dd138a))) (q (q (w 0x364400c80090002 0x243441c87368e77 0x290c3c487e11192 0x108239bc6510dee) (w 0xd7459744218882 0x1c1ae8dbf1306 0x3c42768e548eaf 0x364c47c89130332)) (q (w 0x2d1a3acc88d0fb6 0x36f46eb476f800e 0x17b456d89c50ab2 0x140fc477f8002) (w 0xb9c1978e7883f3 0xa2c2e283c10bca 0x2dc42878a8514f2 0x2c2398b010096)))) (q (q (q (w 0x1d6421080090002 0x1400380710302 0x12aa173c1f90eae 0x143c5428a7908d6) (w 0x160a210c00b000e 0x10842a385230a66 0xcbc1c68b01088a 0x1bdc173873b0e6e)) (q (w 0x17b432889c50e62 0x1d6400480010032 0x1400380710302 0x1c9c0fc8d910eae) (w 0x64533877e8033 0x6043ac80090016 0x1d5c002800700e2 0x1d6456e81f91b22))) (q (q (w 0x1c00280710302 0x663ab80090016 0x6600c850110c1 0xb9e00480010ca1) (w 0x25b4210c5031951 0x1cde69f88a28957 0x26c2255c0090955 0x7d44b68737002a)) (q (w 0x65438c473b8012 0x26c201ec03d0eaf 0x444d847598016 0x25b439d8759007a) (w 0xf6004873703ea 0xb2a39bc7571031 0x42c60f42cb839e 0x15fc1128d188e77))))) (q (q (q (q (w 0x1d666f986508eaf 0x1e1e2a78c870a99 0x15323c6c7f50ffe 0x40d8870f0936) (w 0x200c225851a8e1f 0x1c843fb852313ae 0xc5f380410a9a 0x201c3e0849f01ea)) (q (w 0x243f687f50e1e 0x41ea880909da 0x3bc00f40038ff6 0x140c0c780f58f82) (w 0x1fb400187f90f1a 0x132001c0010012 0x1fd43ff8003177e 0x1fb4537801e8a37))) (q (q (w 0xc1200fc18f0012 0x1f8c3e5844b028a 0xa8c453470f8fae 0x350462647218f72) (w 0x2f2450f478d9a8a 0x24fa3cccc291856 0x1c34547a181de 0x1e2208a990846)) (q (w 0x20d2345c9bd0cc1 0x1e8e0dc81bd1a52 0x62c0c380811b75 0x116e0d5845a8103) (w 0x34ea3d7c3a51d1d 0x249c23989f30356 0x6ac75888aa8fe7 0x2dac6e947f9835a)))) (q (q (q (w 0x20de0788ad89017 0x1ef2427c0ef1d6d 0x21ec5f780830366 0x1642428c18f0012) (w 0x113c02f48538326 0x1d41478a9d1246 0x78c0ee8ddf04ea 0xb5c16789ad1352)) (q (w 0x20c07786990d3a 0x392c0a7880710a2 0x6cc0d6833d0f7a 0x20f44db80410fc6) (w 0x233c4898911119a 0x240444a800910f6 0x17e51f892b0152 0x79c13c81dd0a6d))) (q (q (w 0x26a4293838f0722 0x1a7465a81f114ca 0x8d465180910d32 0x20f440381e7828a) (w 0x173c054800910f6 0x294c02f88e31202 0x17e42f8923112a 0x6cc3de82991b51)) (q (w 0x17c4938923022a 0x240444a885f0152 0x20c0548b5880bf 0x2d8a0f8c7bd1202) (w 0x7c444a428f870e 0x328a0f8c85f00be 0x225449889c50152 0x1f45ac42cf9202)))))) (q (q (q (q (q (w 0x153c55c80a91626 0x7c40d982cf11c6 0x240444a885f1226 0x594097405f80be) (w 0x596759869d1352 0x1b720f8c1b30229 0xb3e3c88a170eb6 0x17c455838b1129)) (q (w 0x22ac42f828d0f12 0x372293c05f0002 0x20321a1c2910686 0x196c58e833f0726) (w 0x23cc22d8807027e 0x30740c480e901da 0x244c0488ae5074e 0x4b43de86a1119e))) (q (q (w 0x194441e88cd1222 0x22ac3f181990002 0x1dfa36ec85f00be 0x17ac4a1832b01ce) (w 0x21ec145892b0032 0x2c7c3c4832f068e 0x233c48983bd1af2 0x194436e88e30dee)) (q (w 0x22ac3f181990002 0x201a3bfc85f00be 0x3a456d813d1b7a 0x224046867b0cb6) (w 0xeb44958c1d0a4e 0x233c4898347067e 0x244409687bd0686 0x4328883d119a)))) (q (q (q (w 0x17c45587e30332 0xb3a293c77f10be 0x2812167ca1704da 0xb3c07888f308b6) (w 0x249c14585e90b7a 0x1dfc293864501ba 0x4b43de86dd11c6 0x1f8c0cc89230ca2)) (q (w 0x244c48888cd107a 0x22ac000885f119e 0x1a543de412d80be 0xa2c14b8295124e) (w 0x22ac42f88cf1226 0x1a3a167c12d00be 0x244c488883d1362 0x22ac000885f119e))) (q (q (w 0x1944167812d00be 0x17e054805f0002 0x52456d80c30a41 0x312096c9310e62) (w 0x14c17b801b06ee 0x1cf409081230636 0x1a8434886d90bce 0x21ec08080a9119a)) (q (w 0x2b6c1bb831a8037 0x31632886d901de 0x2ff2090c3bf1155 0xacc09041239a26) (w 0xd8c18641218516 0x17c66f8c74859f 0x1f40c442f7878a 0x486090805e878b))))) (q (q (q (q (w 0xb8c17080c1030d 0x244443d85151256 0x38c16742e18f7a 0xcdc49587e30c0e) (w 0x178c17042cf8672 0xaac63a82cf056a 0x17c15988ab055e 0x69c09c42e1859a)) (q (w 0x357c071830d0c0e 0x14d432640e380be 0xd1c49586070b46 0x233c48980e30fc6) (w 0x38e167887b065e 0x281406e82e10bca 0xabc4558c750716 0x17c14582b30556))) (q (q (w 0x194437b8931138a 0x4e617682cd070e 0x3972071c1cf01c5 0xcbc16680e70626) (w 0x238c1e28480859f 0x248c2de8901116a 0x16e449889c5088a 0x4e42f485bd1246)) (q (w 0x1e443ad8af90f06 0xb860e68ccc8273 0x26b4171c1db1095 0x274c3f1832f01de) (w 0xacc63a839f06be 0xc36004887b00be 0x337c4df81b10f15 0xacc03d82e1061a)))) (q (q (q (w 0x4e4000800907aa 0xb3c56d413980be 0x22ac0008af901ba 0x23ca186c28b059f) (w 0x24ac1fe8b0f1cae 0x2534471865308fa 0x1734276846b091a 0x31cc32689010762)) (q (w 0xe7c004887b0756 0x14243f18139124e 0x17c15682a718ea 0x3143c1435f861a) (w 0x181c4958653067a 0x4e4493800910f6 0xa9c63a85090fc6 0x316186805f055a))) (q (q (w 0xec649586531299 0x21ec1e485450e56 0x31d428487e30012 0xf1602f82ad054e) (w 0xf141e783610761 0x1f8c062835f1202 0xe7c004887b0a12 0x17c15682a718ea)) (q (w 0x31609c8927061a 0x96e004825b10f5 0x249c2a687f9059d 0x1e0c50285330272) (w 0x96c3f142cf9156 0x233c48982cf136e 0x198c227890084b7 0xa1c54e807500fa)))))))) (q (q (q (q (q (q (q (w 0x76c0f481e11246 0xb5c1e6832f063a 0xe141c38391071e 0x1a744ce866d0706) (w 0x3bc67986990d36 0x6c43de88070fc6 0x4540f8887b035a 0x20f412d80010072)) (q (w 0x249c02f8911119a 0xe648e80c50272 0x37450287f913e5 0x3e423b40758cae) (w 0xbec4e141158942 0x7a654d8c7483c3 0xd1c43d873b0fc5 0x7c6197805f0672))) (q (q (w 0x7c449585011bed 0x445580dd065e 0x23cc054805f0566 0x180424141f18516) (w 0x14942d6425b883a 0x215a09ac135174a 0x1f8a09ac1350a02 0xb3e28185010762)) (q (w 0x106c4d285470152 0x4d44c6857d10f6 0x5140628229019e 0x96c47187f3100e) (w 0x249c22088951202 0x2a4467891303e2 0x151a09ac8f300be 0x21ec20d89a5059e)))) (q (q (q (w 0x233c489898d0afa 0x240444a84410152 0x7c602f892711e6 0x276a12dc5011971) (w 0x96c48988cf174a 0x7c402f813505c2 0x27842a341f191e6 0x7c448988cf026a)) (q (w 0x96c4f48a8084b7 0x23cc467891303e2 0x76c4f24135826a 0x11bc197807483e3) (w 0x2a402f88cf153e 0x21ec5ea890084b7 0x194437886a104b6 0x409a80a90cea))) (q (q (w 0x1c3437f425b8756 0xddc57d42cf8672 0xeac0008adb101a 0x2a408082cf05af) (w 0xb3e12d8927026a 0x249c1678d3110f5 0x2d5a12dc05f04b6 0x179c08083391346)) (q (w 0x1a8409a80a910f6 0xeac00086510db2 0x96e12d8894859f 0xf4c1e6839f05ed) (w 0xc360a1890085ef 0x201c0d689bd03d1 0xbdc19789ad061a 0x17c05481db03e6))))) (q (q (q (q (w 0x2443d81350202 0x22aa0f4c25b1156 0x3aaa1afc25b0f5e 0x4e45cb857f134a) (w 0x244c17b88950282 0x22ac22080a9119e 0x7a4141822904b6 0x4e61af880700be)) (q (w 0x194c1fe89eb124d 0x1f8c27a8a1709ae 0x2a465f8d631256 0x1c8c43d81010882) (w 0xa1c03e85e70d36 0x22ac004805f03d2 0x4e609c813504b6 0x128438084050cb5))) (q (q (w 0x117433d81c7092e 0x8e472b890118ce 0x13b454287230462 0x504395869b018a) (w 0xcec403892b15a6 0xf3c3f181ad067a 0x20f4080839f0e92 0x233c4898911119a)) (q (w 0x2443d81350152 0xa9c63a82e91246 0xcbc02f8139055a 0x13b43a641e9912a) (w 0x225439581410b0a 0x9fc50b86531256 0x31d422080a900fa 0xacc49382ad054e)))) (q (q (q (w 0x21ec09a810100be 0x201c09c83c90012 0x96e0d887e3035a 0x5040628a551359) (w 0x7a409c805f0152 0x2443d81350202 0x225412d81ad100e 0x1b640f88580818b)) (q (w 0x194c55b865107fa 0xd84495870b09ea 0xe7c3a483cf0fc6 0x110409a8101018a) (w 0xa9c63a800910f6 0x17c1598927055a 0x44a062c1e90272 0x131c0698a05034e))) (q (q (w 0x7ec1938585183e 0x110409a84c900be 0x22ac06e832f0f12 0x409c828b0152) (w 0x69c50240d3818a 0x34c43d83370fc6 0xa2c054878901ba 0x31445580010272)) (q (w 0x44e6268b3e81a7 0x244c0898bbf1a31 0x34c09a84c9119e 0x7ec5cb81391cfa) (w 0x244c4d0805f0882 0x1f8a089c0d3119e 0xb3c19b892b132a 0x34c089887b01ba)))))) (q (q (q (q (q (w 0xa2c06280011156 0x238a062c0a90272 0x302c48040d381c2 0x201c3de80a9010a) (w 0x3bc0d387e281c3 0x40548ae101c2 0x432886a10f7a 0x38a42a640e18756)) (q (w 0x24ac28987e28227 0x2a406e8b57066e 0x238a09ac3ab0002 0x275428180e1082e) (w 0x8a42dc84450226 0x17ac18780c5044e 0x16f43c8875b1246 0x151c09a828b0bd2))) (q (q (w 0x17c1d580011c52 0x23cc20b80d281c3 0x1f8c3b3892b0a02 0x8a42dc844501c2) (w 0x17ac2f482270b7a 0x151c27681350516 0x19d43c8875b1c52 0x247405483ab0002)) (q (w 0x17c491830f018a 0x28fc17085aa81a7 0x22ac15985eb018a 0x2b6a069c05f01a6) (w 0xc22070c0a9061a 0x11144eb8403081a 0x105c34c855b0072 0x225448082bb0252)))) (q (q (q (w 0x2a144798d3d08ba 0x384329892b0a02 0x6b43f1880701de 0x244441e81b10366) (w 0x247405488cf1226 0x249c491830f018a 0x153472884ed01a6 0xcdc09540399c52)) (q (w 0x1f8c07787930316 0x1fe43de8807035e 0x1bc434686a10546 0x22ac33a8651026a) (w 0x38a42a680390002 0x233441e8e5109da 0x34c49380a91222 0x1d603a880c8073))) (q (q (w 0x1f44718c2319dd 0x2b046d38ad111e6 0x151c3de85231202 0xc3c0548acd0a22) (w 0x233c02f83ef1246 0x281440640d39226 0x201c06987e3066e 0x1cc432886a10152)) (q (w 0x23ca069c0391262 0x35e427684ff0036 0x14cc3f18547066e 0x194418780d31bd2) (w 0x233c01c86750de2 0x6c4673401b9226 0x201c3a5890081a7 0xfbc06987e30a66))))) (q (q (q (q (w 0x201a089c913119e 0x13fc0d68bab01c2 0x34c18785470a9a 0xe41f7801b1156) (w 0x22ac0898913119e 0xe432886a10036 0x23cc0168aac8037 0x12041fe841500fa)) (q (w 0x1114227844908fa 0x275c568851f11c6 0x50c34c869b0bee 0x6cc3de80ef0e96) (w 0x24740548911107a 0x286a016c429018a 0x24ac32989270566 0x233c489854f177e))) (q (q (w 0x1a7a070c00100be 0x13fc21b88f3169a 0x1a6c2a3872309da 0x314016874b0a46) (w 0x3bc0d688071246 0x233c1f780d30fc6 0x407089011226 0x134a00dc0390036)) (q (w 0xb944c1402d867a 0x281429980e30c9a 0x48406e8c75070e 0x179414582af0556) (w 0x1bc445580a90bd2 0x24000805f0cea 0x316201cc01b10f6 0x2d340fc85471502)))) (q (q (q (w 0x1f8a070c5c50c7e 0x244c2768acd0ece 0x2445580a9119e 0xe2071c01b10f6) (w 0x314467891301c2 0xe600d887b00be 0x2b3449586e90fc5 0x24744678913150a)) (q (w 0x21ec00488ab018a 0x1d3a070c4ed0036 0x2ecc3de85010546 0x151c070846b1282) (w 0x17c45585bd0c7e 0xe449386750eca 0x2400080c5123a 0xfa02fc01b10f6))) (q (q (w 0x24043268387029e 0x251419785fb112a 0x1dec054892b09a6 0x4062891d0cea) (w 0x151c276805f0012 0x6c43d8039124e 0x120c078810680bf 0x144c47989f90fc6)) (q (w 0xfbc02f8b0f0032 0x4054854701c2 0x249c00d887b0012 0xee202fc0c50072) (w 0x642828b4d18ae 0x12242d9851e8227 0xff444a8b1b028a 0x1cc44558923169a))))))) (q (q (q (q (q (q (w 0x24743c787471262 0x201c29180090002 0x384089892b1202 0x14bc2998039124e) (w 0x17c48988cf134a 0xe6062801b10f6 0x22ac00080a900e9 0x17e00d887b0012)) (q (w 0xd1c35289b10fc5 0x2445588cf1226 0xe4471801b10f6 0x171420740758b9e) (w 0x2b44491411387de 0x148c398803911c6 0x151c4808533100e 0x21ec00480011262))) (q (q (w 0x20dc479412b8036 0xfbc49587e30976 0x34ec07080751362 0x4467891300be) (w 0x238c00d887b0012 0x13b4062891d0072 0x189443640398256 0x17142f485e50242)) (q (w 0x2a44678913150a 0x2400086750de2 0x249c095801b10f6 0x44c071405f8072) (w 0x2400086751256 0x4ac062801b10f6 0x17a00dc039124e 0x4ac00d8bbf0a8a)))) (q (q (q (w 0x62a00dc8cf1226 0x17a43ab4039832e 0x212454f844103f6 0x321423c405f8012) (w 0x59c1fe88a71136 0xe203ac0091092 0x30a43d4889d01e2 0x1a8438980750136)) (q (w 0xd743e686510f22 0x1f40fd800100be 0x244248a9f0882 0x21240fd827d1a06) (w 0x3459040398012 0x1d60cb8e9280bf 0x194408586a10f9a 0x1ea4240889b0846))) (q (q (w 0x39c02f8d19056a 0x1bc18082fb1086 0x2ff412c8005001a 0x44a78039050e) (w 0x212422081fb1146 0x41454440398012 0x17e00482450392 0x226c32886a100e9)) (q (w 0xd443d484810f9a 0x1bc12c82b500ce 0x43ab805f19c2 0x280407388a31132) (w 0xe44e18d5f0076 0x21240fd844102ce 0x26c735406f8012 0x324c21180a9942e))))) (q (q (q (q (w 0x9641438ce100fa 0x41ae83530f9a 0x39c0fd88a31132 0x28040b389c30076) (w 0x212422080391abe 0x12aa01cc06f0012 0x226c2118ae10d06 0x47c4ff8001013a)) (q (w 0x346415a87a901ce 0xe41418441019e 0xee004884903f6 0x22743e684f51cc5) (w 0xec0e5810d020a 0xad415587a91902 0xff444c88ad1a32 0x33c0fd828302ce))) (q (q (w 0x27fc03e8441023e 0xee00488490072 0x41421180a90f99 0x7ec0048001021a) (w 0x320a037c0e700fa 0x1bc40c809d012a 0xc3c01d860d131e 0x27fc220811f0ade)) (q (w 0xee00488490072 0x30a444e80f1094d 0xd743e6848d1136 0xaa445487570f52) (w 0x270c17d8c81022e 0x33c03e803b183e 0x110401c89ff0506 0x21240fd88a30002)))) (q (q (q (w 0x53c0c640398012 0xb5424e85f88077 0x1d743af865b0df2 0x84c2ea85c30a6e) (w 0x10bc02b802504aa 0x1b1467d8279098a 0x28dc3c889530ca2 0x155423a846315e2)) (q (w 0x2a64be87ca80df 0x17f44a984b70085 0x194c2c4895b0f22 0x117427684c90fb2) (w 0x1f943ed87d11502 0x2b22021c01b0a02 0x10c3f040c58fb6 0x1f7400d8555018a))) (q (q (w 0x1f44540850109fe 0x1f32021c7df0fb6 0x246c880010eb2 0x9fc086828b031e) (w 0x1f1472c854d17ca 0x110401b8e611852 0x1f423484550a02 0x1f4c021896113be)) (q (w 0xde3ed87d11502 0xacc3e081e70f8d 0x15342f4818f035a 0x1e6c24687e10b8a) (w 0x1f0c0048ab90f92 0x1f2c01b87df1502 0x1f6c3e889a50fae 0xe1c737404389fe)))))) (q (q (q (q (q (w 0x161c1df861b018b 0x17a42f2818f0516 0x1c22067c5c50a9a 0x25b41c68049145e) (w 0x2d546c887c1029e 0xff452e879b12ee 0x33c3f08963091a 0x24c437b877b0e2a)) (q (w 0x13b422086510cea 0x11cc28087e51502 0xdc3eb844b0f96 0x1f6c3e889a50fbe) (w 0x10c3e6800109fe 0x33e22d879a8087 0x19a42e082310b6d 0x1d6c58d84010e0a))) (q (q (w 0x1d1c17a82150bfa 0x1e3c4ac895b0f22 0x162400d85550f96 0x1f3c3e187e10ca6) (w 0x2a0422e84ed0fb2 0xdc3ef87db0fa2 0x14043f280430fba 0x38617085ea806f)) (q (w 0xdc28080430a71 0x1e6a01bc7db0fa2 0x63c41940e3852a 0x43621c8d8c820b) (w 0xdc2a389a51702 0x1e6a08bc7d10fb6 0x2bc400081b31d26 0x63c39989d70d42)))) (q (q (q (w 0xdc7438116823f 0x116c0a087c0822f 0xa8c3cd803f0243 0x1f843e887db077e) (w 0x4ae3e68001022e 0xdc1c686710f81 0x48412941358f9a 0x4ac15187c90f36)) (q (w 0x1f6c1978135077e 0x1f3408b87e10fa2 0x48600086750de2 0x3743e082a3019d) (w 0x1f843e887db0092 0x4843e68001022e 0x33e00086750de2 0x63c4b685330a95))) (q (q (w 0x1f2c00d8037019e 0x153c0d98742819f 0x45c3f080370fa6 0x2eec4d24121819e) (w 0x1f4401b85470242 0x3a643cd40378fb6 0x63c0d681ab0002 0x40048baa8243)) (q (w 0x1c3c4eb811f15e2 0x2cfc3eb81210f82 0x1f4c01b87df0faa 0x4ae03d87e0823f) (w 0x29141a2834117f5 0xe041258521060a 0x1bdc3398731077a 0x24c41c684890f12))))) (q (q (q (q (w 0x4ac00087cd0ca2 0x63c09087c1028a 0xdc3ea87e50fb2 0x1532090c7d70896) (w 0x1f7c3f081211b1a 0x47e3e9811f087a 0x2a140008e210d59 0x1f443ed811f07aa)) (q (w 0x1f843e980370faa 0x214435411f89da 0x21447241218f4a 0x13d4481412b8f7e) (w 0x135c26c849f0fae 0x218c11a812e826b 0x36443f687a510ee 0x63c4f98802825f))) (q (q (w 0x4e60c6818b0282 0x303a0e5c9b70fbd 0x1ee40d98bbf0082 0x231c048808311be) (w 0x1a9c00d41e79216 0x28dc0f2860d03d3 0x36ec138818d0d32 0x6e411581dd0cf6)) (q (w 0x23144848ddf03c6 0x246c888bb046a 0x183471341f18002 0x26d409c42278002) (w 0x21dc0f380ef1aca 0x21dc19e80010012 0x72c00d80010012 0x444882271492)))) (q (q (q (w 0x4e648588c704d2 0x1b045f7833303e1 0x35240f380ef02ca 0x6cc3ef88030f72) (w 0x9a40c781b1035a 0x2314484800910ee 0x4e42e78c0f1122 0x173c6078bbf0002)) (q (w 0x4e6463890b0272 0x14cc6f281910fdd 0xb0c0b141658a46 0x21c0b241639712) (w 0x10f43e581630f4e 0x153429789a5159a 0x574020854f110a 0x8d444688830002))) (q (q (w 0x220c4468bbf0272 0x3632043c139046a 0xb4411b4163887a 0xc6c0ee81e305b6) (w 0x194c43e4165863a 0x72e000800910f2 0xe5c0af84ad091d 0x1bac06d813d0196)) (q (w 0xccc0e38685046e 0x6e400083ab17de 0x77434d822f046a 0x1a6434986c103c6) (w 0x4f604180ef0316 0xc440afc1650035 0x1b0434d866d027a 0x30c407780830316))))))))) (q (q (q (q (q (q (q (q (w 0x6cc3e587ef0f4e 0x220471781b1035a 0x400488bb1116 0x21c0c78139046a) (w 0x1a6c336815e827b 0x2924041833d0316 0x6cc1a587cb0f4e 0x444588810362)) (q (w 0x63c09c823504d2 0x218a09ec13d010e 0x1f2a0afc0010012 0x409e80ef0362) (w 0x4e411a808702be 0x259c49c8b30810f 0x2eaa09ecaa30273 0x4004878701a6))) (q (q (w 0x14bc2e2864c82bf 0x79e077803682cb 0x7c62ac899f03fd 0x3aca113c2030bd1) (w 0x20c0a08193157e 0x9f607787ca84b7 0x14bc4d2810d1699 0xa2c4f08d70821b)) (q (w 0x3184077817f0d9a 0x21ac2a78caf031e 0x406987d30012 0x1ea0bfcb670a5e) (w 0x2694086817f087a 0x2fb45b380870002 0x42b4807a821b 0xaa603d800082ff)))) (q (q (q (w 0x2214161c2d90035 0x1f4c630833d17de 0x15340c781b10366 0xf5400488e510d6) (w 0x1e62167c10d0002 0x2440f859d0882 0xb562a3800102fe 0x4d439486a11bad)) (q (w 0xf545a6801b07fa 0x2eac28b83f50002 0x63c21e82d500a2 0x1044db8ab90a8e) (w 0x4340bf82a9059e 0xf54134800916ce 0x333c4fa410d8002 0x240e981cd1c7a))) (q (q (w 0x19640c342a987aa 0x432083cc859f 0x33ec32e837e85ab 0x6c41b842f785b2) (w 0x400483d1079a 0xc0600083d505f7 0x1f2c5408ae300a1 0x400488831112)) (q (w 0x2b8c0d4430989da 0x6a6000800900a2 0x47c0d482011501 0x10f400185ab0612) (w 0x6cc2a38c6109da 0xf44197818f035a 0x1ec31f82d50e92 0x173c13480090602))))) (q (q (q (q (w 0x434239800107aa 0x39a42e2856b0036 0x6cc5c4411f8002 0x57c0c642018002) (w 0x7fc2ac818f09e2 0x318413a86c3138a 0x14bc0868473010e 0xa2c5f682010a66)) (q (w 0x7fa0afc11f0bd2 0x318413a86c3138a 0x57c2a6818f035a 0x47c10085e90516) (w 0x4342398001010e 0x3bc4d88d6a823f 0x50412d8d7b1b0e 0x20440bf81d90122))) (q (q (w 0x385c33080010012 0xe1c1d283a3073e 0x4340008087023e 0x43415f811c821b) (w 0x89403d411d8002 0x43400082bf079a 0xb640f8410d823a 0x21c2ac89871862)) (q (w 0xa64097411d821a 0x400488790f4a 0x363a08fc10d04d2 0xb6418d818b065e) (w 0x33c43e0801b01de 0x2402687ef0fda 0x33c413e412f8002 0x4004815d10c6)))) (q (q (q (w 0x323c14c8d0482bf 0x4004827904ea 0x2efa0bfc10d010e 0x4f20f8c0830f56) (w 0x1d4c21f832f0bf6 0x16ec2db83d90ba2 0x4e435e856114ca 0x4e630689670aaa)) (q (w 0x193209ecdc30afd 0x18ac31283cf0a8a 0x168473882c9043e 0x4f60008009027a) (w 0x75410f854503e1 0x9a473882c90c9a 0xd9c4e341f1821a 0x255a0f8c00103e2))) (q (q (w 0x240c78d690272 0x87c16442018002 0x8041e7821d0c52 0x6c145808703e2) (w 0x110409e800119e2 0x14aa0f8c269021a 0x146c54280510a3a 0x14bc29985010a1e)) (q (w 0xd940ea821f0a46 0xf2410e8e710592 0x8960008009065e 0x6b46b48eb3025d) (w 0x271411283cf031e 0x9d435f86c30cda 0x21c004813d03e2 0x434220801b0516)))))) (q (q (q (q (q (w 0x4be0008cf104d2 0x4e46c58b51177d 0xf3c1b081d90cc2 0x4bc0d982b7057a) (w 0x4004828b0036 0x3182097c08704d2 0x298c08e80510f32 0x9a416c84410282)) (q (w 0xcbc07a80010012 0x3d6000836906ce 0x1b9401b89c519e5 0x504531838500a2) (w 0x4e209ec0010012 0x2014400879d0532 0x21c16c80f5027a 0xda4197818f021a))) (q (q (w 0xf440d681b3079a 0x3ada07ac001025e 0x21c3d38c3102be 0x6cc0c780f5021a) (w 0x6c000812f07a2 0xa640ce884e81eb 0x2a144018caf0f72 0x231c043852f0a66)) (q (w 0x1f7c08689211216 0x4be07a800119e2 0x4f614c81971d6d 0x3bc09e8ab90f71) (w 0x248467887df025e 0x434043800101ea 0x21bc6d387ec81eb 0x4be00080090a66)))) (q (q (q (w 0x1e940ac8193023d 0xf3a08fc0010012 0x181428983d1044a 0x6c08f87ed035a) (w 0x49436189c5025e 0x21e40438269108a 0x21a408683b70f4a 0x3d4000800910e6)) (q (w 0x1fb41db811e81eb 0xe94004887310d2 0x18ba08fc00101ea 0x2d4448341258c7a) (w 0x1ed414c801b0272 0x24485890f111a 0x4086808704d2 0x177c052412f823e))) (q (q (w 0x26a40868c6104ea 0x6c16c837f0dc6 0x17c45d540a5810e 0x4f613480091bae) (w 0x8042ee8b310f6d 0x4f40bf87250106 0x3a9c5df89b7031e 0x26a44a989c5014a)) (q (w 0xb641bf86e30dca 0xe1c086808704d2 0x4bc220801b023e 0x472052c00101ea) (w 0x1fbc3d380830326 0x3d400d811f074a 0x96c3dc411d8002 0x21c08e80a51006))))) (q (q (q (q (w 0x407a83a5070e 0x4e42ee82f6814b 0x220c461811d83ca 0x43404388cb118e) (w 0x223408e8906825f 0x4bc1db890b121e 0x3d41c3810d010e 0x3d6052811f0002)) (q (w 0x3d45a88c25076d 0x9a400080090882 0x26aa052c01b014a 0x3d60eb81d103aa) (w 0x14401b89d11361 0x240c680e70202 0x29407a81cb0002 0x114c55c411d821a))) (q (q (w 0x47403e809117be 0x33cc429866b0366 0x19541c286e5138a 0xb6407a80870002) (w 0x1340e5801b02ba 0x4529810d014a 0xe8c1cf89aa810f 0x140420940a58002)) (q (w 0x4361f183e901eb 0x157c2fa8d7319e5 0x311a08ec2d90aca 0x400485450c92) (w 0x36c25180ca823f 0x32e0a080e905ba 0x36e1c782d30701 0x4be3f286530fc1)))) (q (q (q (w 0xea09cc10100a1 0x322417d403b8122 0x40438d91079a 0x1340ba8c12827b) (w 0x57e0e5812f02ba 0x26b437780ef022d 0x218c54081a882eb 0x5d443487c90242)) (q (w 0x13b400080090ab2 0x33f42a38b4d0006 0x76c0af816500f6 0xc1c3268d030036) (w 0xcbc004813d03ae 0x6cc0d8818f079a 0x21c6c883d1035a 0x572001c64b0002))) (q (q (w 0x1a6c336831b0586 0x6b40268c130e96 0x4bc07783cd065e 0x72c00083d10362) (w 0x155410b40038006 0x19a461e804d0eee 0xf3c48a8d19035a 0xcbc105833d03b6)) (q (w 0x359418f81b90462 0x1a6c4ce866d070a 0x3bc0a78acb0d32 0x6c2208c1305b2) (w 0x1424097815d181e 0x72c33589ab05d2 0xacc15682a70562 0x40438d910006))))))) (q (q (q (q (q (q (w 0x138c4c087ac8007 0x125423c80a70a02 0x74015815b00a2 0x1d4418285210046) (w 0x85c2aa85b307ba 0x47406586690eee 0x275c30680010012 0x36c34e87130cfe)) (q (w 0x8e40dc8a610722 0x50c34c899d070a 0x19b418f8d650416 0xb640ac82bb0d36) (w 0x743ec8152803b 0xc7c1c881b90416 0x29841c280db1aca 0x1a6434d899d0cda))) (q (q (w 0x183400083ab0576 0xb640ac8ad50286 0x29e0f386ee803b 0x13b42808be700a1) (w 0x32c67c86608197 0x61c00e869b0e46 0x240ac814315aa 0xac4153828b1a9a)) (q (w 0xc67880a70036 0x7600080871b22 0x353467c8e8b1c2d 0x40438d910006) (w 0x361c5658660823b 0x6b400f412f9ad6 0x1a840978361079e 0x140406580510e52)))) (q (q (q (w 0x24053801d023a 0x6c15882a71a9a 0x21c6c8800319e2 0xd3c435401d8002) (w 0x14044318051144a 0x20440cb8cf909da 0x353400487c90f4a 0xf5400d82b1054e)) (q (w 0x21c6c8800319e2 0x2bbc394401f8002 0x33e41e780cb035a 0x1f7c6b68c95032e) (w 0x7c053801d0f72 0xa9c6a6800919e2 0x6c0438d910562 0x2f4200ec0030002))) (q (q (w 0x18b42978b0318aa 0x340c6708cd90c9a 0x1e9c065848d110a 0x76c391888d1126) (w 0x164c4d6869b0cb2 0xcbc1ea8d4d014e 0x6c0d9818f06d2 0xc00483cd0ed6)) (q (w 0x364400e83d1035a 0x18b200fc001010e 0x15145818c5517a2 0x904101864d0a5e) (w 0x400183d51a9a 0x6a2065c0871b22 0x7244d28c97160e 0xd40fe807d005e))))) (q (q (q (q (w 0x32c1418db7050a 0x110400d818f065e 0x1f24434887310c6 0xd8440887ed06d2) (w 0x28944358d4d079a 0x741e881ad0366 0x4004800307aa 0x7e0438d91003e)) (q (w 0xf3400f862919b1 0x760008003003a 0x1f5c2ac865919e5 0x21bc3fd80791112) (w 0x161200fc0010012 0x1a6c1fe866d1b9e 0x16a42ac8da50a82 0x140428781ad00a2))) (q (q (w 0x33e41e7862f09da 0xf546a683610c0e 0x6c16c80790882 0x365c004886f1112) (w 0x7447c88b9076e 0x21c6c8800319e2 0x6b400f40358002 0xd471f89bf054e)) (q (w 0xc6a68cf10036 0x7400080871b22 0xc1e382fc8007 0x37d4028401d8002) (w 0x38fc2768501065e 0x1f6c16c8d931432 0x2463e801b132e 0xe7c1d180871b22)))) (q (q (q (w 0x183400e80010006 0xc1708124803f 0x364400e801f06ce 0x6fa00fc001010e) (w 0x24cc1418aab02de 0xc1d180871b22 0x157405240358002 0xe7c1d180871b22)) (q (w 0x3642052c0010006 0x7c052808701c2 0x50416740cb803a 0x63c065804d014e) (w 0x2946b18003074a 0x6c00e8001003e 0x13464483d2809b 0x21c6c8801f014a))) (q (q (w 0x1ea00ec01d0002 0xe8c40882ad05c2 0x40048003073e 0x2ed200fc0871b22) (w 0x72c1b380510a02 0xe7c1d18811003e 0x40018009003a 0x19ec42e8578809b)) (q (w 0x2ec25880db03b6 0x21ac01a801b0506 0x26743a38875091a 0x8c434c869b1812) (w 0x1da45bf82290472 0x1e940a0804d0f92 0x7c43c81cb076e 0x1fb410382ad1ac6)))))) (q (q (q (q (q (w 0x21cc43488771022 0x74407886710e2 0xe1c0438d910012 0xc1cf83a50746) (w 0x15542ed401d8002 0x24cc141801b03b6 0x2244447848d110a 0x327c0d987a71126)) (q (w 0x19840438d91055a 0x741ea839f0746 0x1a6c3a380010006 0x19841568caa803f) (w 0xc1cf83a3003a 0xd60438d910002 0x221403e893314bd 0xd400f8e93178a))) (q (q (w 0x29c0d987a7031e 0x36441568c9f0362 0xe7c1d18661010e 0xc004801d10c6) (w 0x47c2a3401f8002 0x6c400f80510a02 0x19841568009193e 0x21c6c8839f0746)) (q (w 0x7e0008003003a 0xab400f80e102b9 0xe8c1cf801d0cc2 0x40438d910006) (w 0x41a001c0b10003 0x42c1b9401d8002 0x102c36586f8803f 0x11d411d8c710d6e)))) (q (q (q (w 0x43c787470896 0x1362978b02806b 0x22a44b980ab0f11 0x226a03dc0011126) (w 0x2444f640878c6e 0x45ec40a58002 0x66c0cc879a8163 0x6ec0db86d28197)) (q (w 0x113429040db8372 0x52408a40e1829a 0x45654788a8820f 0x4764498b1b111d) (w 0x83c16c833106ad 0xb641388610823f 0xf02092c0010c2e 0x4311412f8002))) (q (q (w 0x50e000861c827b 0xef20a9c0010bc1 0x450b415b8002 0x57e00086f482bb) (w 0x1de20b2c00115f5 0x43cb41758002 0x6a6000867482ff 0x19420dfc0010c3d)) (q (w 0x43c741cb8002 0x79e0008af083b3 0x1e420f8c0011261 0x441f41fd8002) (w 0x85e0008af88403 0x174a112c00115b5 0x45b5423b8002 0x9c6000895484b7))))) (q (q (q (q (w 0x32da13ec0011715 0x459c42998002 0xade0008c64854f 0x1e2215ec0010dbd) (w 0x45bd42c38002 0xb3e0008aea8593 0x287216ac0010989 0x44dd42f78002)) (q (w 0xbf60008ae485f7 0x2642180c0010f05 0x457043098002 0xc460008d4e861b) (w 0x368a129c00104a5 0x46f343338002 0x27e000809e8677 0x252a1a5c0011415))) (q (q (w 0x427c434f8002 0xd5e0008c1c86a3 0x3720b4c00102d1 0x41dd40dd8002) (w 0x126000804886bf 0x2a521b0c0010c2d 0x44a643658002 0xdce000883a86cf)) (q (w 0x2b621c7c0011465 0x404943918002 0xe5e0008d568127 0x22d21d1c00108e9) (w 0x45e543a58002 0x36600080d88763 0xfa1dcc001156d 0x4363403f8002)))) (q (q (q (w 0xef6000857a8777 0x20321dfc0010911 0x405743c18002 0xf160008b58815f) (w 0x172210dc0010435 0x406f43c78002 0xd0e000834281bf 0x190a1e4c0010e5d)) (q (w 0x400743d18002 0xf76000880a801f 0x4b21fac00108bd 0x460b412d8002) (w 0x6000806e880b 0x1a8a037c9731125 0x222447f88fd046a 0x103e33681d88817))) (q (q (w 0x227a209c22906c1 0x30ea20dc8a5145a 0x2b3c06e440f881e 0x10e616c8164886f) (w 0x33da21fc3a510d5 0x16f44378877074a 0x1e0fd80068893 0x11360fe85551b69)) (q (w 0x16da22fc8dd11be 0x7f43ad83a51612 0x8a422f82290b7a 0x39145d544638b7a) (w 0x18c4557836b0406 0x15ac47e81570c72 0x5fa1b5c18104ba 0x13cc27780f9173a)))))))) (q (q (q (q (q (w 0x55c276836b124a 0x101c47e823b093e 0x2bcc41a89090302 0x5c4255417f83e2) (w 0x27c1b0818f10ee 0x190431f80e7029e 0x18c0bf88fd084a 0x2244002800d00d6)) (q (w 0x117c2318919048a 0x18e12e82290b7a 0x350a035c4131121 0x137c10185e31d5a) (w 0x59c4a782871086 0x3422081fb131a 0x3612e824300ce 0x53c006806b10ed))) (q (q (w 0x1aa006c89100c6 0x1c43b8891029e 0x9741218063001a 0x1b140e5400791fa) (w 0x9740038244801b 0x22141d28888800f 0xcbc207844880d7 0x19c22b822913a6)) (q (w 0x5c6320825d0486 0x5c444f83a51135 0x8a42de81db00d6 0x9a40318039000e) (w 0x15fa0b8c25d0486 0x30ea0bfcd030bc6 0x240c43786d90672 0x103a101c3a50396)))) (q (q (q (w 0x1ac101886b1c2a 0x1c11485bd02e2 0x11040bf81fb03b6 0x2b1c031825d0486) (w 0x18c220817f04f6 0x2c3a0b8c25d0486 0x40418f436b8c7e 0x10fc437440f85b2)) (q (w 0x72c36c840f0827 0x7ec1b5818100d6 0x18c11485bd03b6 0xdae12e8243000e) (w 0x11041b58b0f0845 0x1631f800500c6 0x80e46b8203113d 0xe94435846d1875))) (q (q (w 0x30ec20942038406 0x1b6410183cd065e 0x7ec13d806b0396 0x5c40028ceb03b6) (w 0x18c22082290b7a 0x9741218067000e 0x1612e82450c82 0x612003c4e90301)) (q (w 0x1400d4063892a 0x39c4e18dfc800b 0x2244138888e80cf 0xed417c83ba82e3) (w 0x80e0e5867305a6 0xf32121c1b1014d 0xe1c68c857f0442 0x23f422083b51446))))) (q (q (w 0x21bc16c81cb0ce6 0x9160ed88890036 0x212c15685091c7d 0x227c1228d9119be) (w 0xcf419c81db0fae 0xb640b2831f065e 0x240c0e586d910de 0x60212ec8890036)) (q (w 0x4f427684cb09c6 0x17f424a8e1d068a 0xba41668b0b0bf2 0x2444f8ce3064e) (w 0xff447e801b0aaa 0x4f7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,156548001685547136136507382776407676731426),(1,287),(2,15906488491),(3,118760544583766),(4,1581239),(6,303),(7,1035891693687857202),(9,1026919682631073939),(11,657604719695413264),(12,136903090692231),(13,114),(14,9596829718),(15,614083246332735893521032347799),(22,4464621029226359218201),(23,136904701501641),(24,109412682498185),(26,80076315231497168894443141128726043989931039884722186),(27,14429650968),(28,127005874454574),(29,10551947481162623344662),(30,113811735674913),(31,6789226010846232313882),(32,132505044271264),(33,1040450825363849240),(34,136905372663886),(35,8154334685021546479769),(36,1441187618846343197),(37,9187564034978701901902),(38,127008895639759),(39,7932973750639742083210),(40,14362787926),(47,614076899213919485887660507270),(48,891425031574052344718489354278),(49,12766097217358364532795),(51,8523359630242349793303),(53,927800904047345706),(55,1080969474155085885),(56,932345737978658880),(57,83568924221463),(58,1288072925815160849),(60,100065759412247),(61,1080969474155085872),(64,963203791195364248659031146513),(67,927847086824210465),(73,255944015925097430782885836500776364438212028731244569),(75,113812742217867),(76,1558295504352788539),(79,50031738748950),(81,113259563843727),(82,43433863675930),(83,10200997911),(84,10552222207335150583822),(85,1080949679992610849),(87,481917599077490714),(88,11806425149670160793647),(90,594269253716565678909459382412),(91,1116976274834145337),(92,702645112874147868),(94,927847086555775009),(98,129757136986173),(99,13651108582381641228307),(100,284754017687192385712879280150),(101,83572547919905),(102,72846340947973834647601346),(103,118210386133016),(104,12765664863547799822362),(105,1026932878247207065),(107,1080977172481572918),(108,1745010702),(109,247723820377620494),(110,35737886392352),(111,97311141593120),(112,1558295504352829451),(113,5608458752491461664792),(114,262473513392659557448776220682),(117,13208765039629923311714),(121,1117010369224900760),(122,9187514494833246453960),(130,761889),(131,104584702257691367991533587),(134,1121522765482541251),(137,136355616964813),(138,886437612163876186140134916160),(139,132505580797976),(142,108207716328559133046915130),(143,427413762655321143917864083924467887513646),(144,927841588460568591),(145,932341341610098830),(146,34758794277445106273533967),(147,13825064987),(148,10469220379),(149,1117005966950203407),(150,50032745381907),(151,1441187618644951072),(152,13651626560119993008178),(153,6641602578039987363855),(154,103372307846721725492936726),(155,2271899778879121177442568313651206),(156,117659958435863),(158,1693419987324829752),(161,1693419988130267192),(168,122407096840672632358789126),(169,1657386792527921200),(170,1035933475196633138),(171,103367400792108542871592982),(173,1441187618913452064),(174,2147663886),(175,2398328957551801188366),(176,136905372541104),(177,132505983983817),(178,30790016974870),(179,1040455772025577647),(180,517964540790104090),(181,3408064),(183,792729753228730503),(184,1035891140911906854),(186,48384350666807),(191,8892398123648451731622),(192,1753174),(193,9187564032778806100141),(194,12765628834200420999227),(195,157232310468630),(196,157232310468622),(197,157232310435854),(198,157231907782670),(212,413),(223,66528238829624),(224,873792345753075846),(225,72846193337987499277435056),(226,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(229,432),(236,420),(240,8523229028602338467990),(243,416),(244,61479228956678916948735770943967002658),(245,10846928735012546469894),(246,10847144907794660253702),(247,616566985757434843652125376704),(248,428),(250,105563586428961),(251,1116942189436788761),(252,113811735830663),(254,424),(255,157240632016910),(256,481935743771099215),(257,4243233067197262110767),(258,1035927981128999046),(264,113812742455435),(266,1612345298024603689),(267,32438948806682),(269,927841588997636128),(271,136903694622893),(273,6826088033726422458510),(274,2147696662),(275,1085466478055350440),(278,64473683330876377718920003313610309666),(283,2170465435547780508135207559380998),(285,4243215057748501389391),(286,10994736874783114616842),(287,10994736881380184383498),(289,106113677058071),(290,614090802155997468945369391143),(291,11678343306),(297,517946946456313882),(300,1026919682966642856),(301,11806208973589042167833),(302,1117024661197766678),(303,72846488039983529633177632),(304,1080899647985541163),(305,136905372786861),(306,1116998272918437945),(307,9150666030035837517881),(311,3288653839),(312,517972787932479526),(317,34349414365616178254461673867905573592143086805036),(318,63779392733266),(327,106113609998393),(332,292766414593589277),(338,2271877479334687806636249575604240),(339,32989308665882),(340,132504104575133),(347,409871001766641678),(348,7600869300870537412623),(349,157240632016918),(350,481918149437308975),(352,9187564034977695195214),(353,35738154827808),(354,927847086018789408),(356,43432856993809),(357,1080969475833340048),(359,517972787932512298),(362,26391433527334),(363,2398342472750273396758),(367,1338782651207984607975840436797446),(368,128104917229737),(369,96768768704551),(371,3539127),(375,11437373171306787553299),(379,11806208971939372072977),(381,463901001410535438),(382,43433863675926),(383,117661972979858),(384,32989308600346),(386,12765664862997775466522),(388,292766964282212369),(389,1080977167783157775),(390,43432856961041),(392,113648177709826064551198776),(401,9187559539074045223080),(402,119311441690744),(404,111834013960417611940257874),(409,85765866651662),(413,927827288299667478),(417,292759817054060569),(420,116010759012502),(421,463901001343385614),(422,11585037213481465954351),(423,50583642456090),(424,927820692035207190),(426,1035927976699158551),(427,8782530966338704686193726175051790),(428,130873009199297203173449773),(431,589385676195812714046778662438842814054414),(432,517946396431958042),(434,145657469730896578290034604044681839067154),(435,409860005374984217),(438,1288077326143430681),(439,121509458214976),(441,11806208973589243494429),(446,11806425149670160719904),(455,7870367244415686452791706793541649),(456,463919145969901590),(459,50029926785038),(460,247606446115881701997610811420),(462,869298643206905946),(464,1292583126337929242),(465,58830449360938),(467,10551929466764516515865),(472,911199133549191299056666550380),(473,101167352111273),(474,11585037196439035723823),(475,1121521664561520785),(476,48384350666774),(477,63779392602162),(478,2398346971400554889233),(479,409863304178384925),(480,35738154893344),(481,8412526041763293757582),(482,50031738748942),(483,96723216019022085041291296),(484,30225580753343275612766225),(488,481918149437284378),(490,16712081601),(491,1540348726412509251),(494,3568255355679117545971117879083974603999223814),(499,14795212040019890470978),(506,2398342472749400956954),(508,14497112150),(511,16617114724944771795730637837180223498),(514,19647258443765338347929626),(516,199018786078797),(517,11142914333913523806246),(519,11437499287489785290790),(520,12027736546106405347334),(523,1035945575932575944),(524,1035945575932559499),(525,896338109278166472930401714218),(528,14429659169),(530,8486470661086043586694),(531,8597218685024632193230),(536,36574249186331140179812377),(537,36271648864092855810228258),(538,8412647638952427331729),(539,9150404799259365212192),(540,517946396499173398),(541,121509457920028),(544,227),(545,105563585986593),(547,2028466290842674116885172300431366),(550,517973337956999210),(552,262471398731836522570574807046),(553,1026942224968188046),(556,13691871370),(557,1026938925560864913),(562,126451555524666),(566,9150512907648506642489),(567,792351447766887042228163149856),(568,9187564045974690799804),(578,12618392664777339625542),(579,15053052125886106165314),(581,1121501871070216225),(584,136905573720217),(585,72846488039983529633185824),(589,14832697372),(594,12470404365078758055954),(596,136355885252788),(600,1035927977571672118),(601,1441187618913386528),(604,203417369329699),(605,9187514494832977969346),(609,126458401448087),(617,544997684231733304),(618,1540279456911474710),(620,1540278906820018198),(621,977399330801049742),(626,118761685803158),(632,107212853870625),(635,869290946692645017),(637,1035933472109625382),(642,136903627759817),(644,12953493657),(645,1288077326546059289),(646,9187505488733100589209),(648,13490135185),(650,136904768413877),(655,1558296054712582170),(656,1558295504352788506),(661,14832697402),(662,1121515068901155010),(666,1026942224498704541),(669,12765628834750780792858),(670,7600743172038122463310),(671,10551929466763308433433),(673,9187514501980541804748),(676,120960708771993),(683,194620672491619),(684,1277979),(696,1932087675817869326),(705,1558331239151779868),(712,1288055334098911249),(713,1288115261442097174),(714,136904768413849),(715,13282196226605859799080),(717,12766074746088867758106),(722,1932092074401251350),(723,1441257444344545336),(724,1080992019110232232),(741,864740610236874784),(747,96218407903247),(758,3506368),(761,24832032869),(769,1675405039931916340),(770,120960776151197),(772,7600923335263932358715),(773,104576326629737570555781179),(775,16107044891),(777,107215269888033),(778,36574249208860685067837495),(784,1080969473349779489),(793,1121523865061097589),(797,124528251295933721028591641),(803,16616688715104353277841031299877453839),(807,8560329705974331457736),(813,14351864145614343323654),(815,14499438098204019736582),(816,98967590600762),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(822,3449143),(823,3481969),(824,1769629),(825,3547451),(827,864774697379110967),(828,105562780680225),(829,14315123789751604543522),(830,111230326070596805665177648),(832,14499591230488700059682),(834,14794739135668052885538),(835,86321326653456),(836,12886081569),(837,58337312412494697623429178),(843,3383583),(848,3547423),(849,11142342363015744405542),(851,503637843795665278203456558679590902759458),(852,3187015),(853,3186983),(855,2150183023526277184971203076702218),(858,136904701575337),(861,3383599),(866,3547439),(868,11437526296992653131814),(871,3383607),(872,130875075275209289555632142),(874,132504171708576),(875,11843327642267988451354),(876,3547447),(877,708163969235181989925675720736),(880,111829881547431942942285874),(883,13208332681418425950255),(889,864750508660351040),(891,3547457),(893,2028448957264014187361744988487686),(894,2028404388097574244853803695472654),(896,14942313105852063088706),(897,1035908187906162790),(898,15052993570294320398402),(899,13651671604913836523570),(900,1116998272919207993),(904,1117020816128934048),(907,1115127105272572548936901141727482351823437830),(908,702641815480746012),(909,3187027),(911,8560329705972183711912),(912,864770300876505137),(914,1080943082922696719),(915,13892771975),(918,1116976278525190177),(920,3514715),(923,7084252366119948566561),(924,1288072927291588630),(926,1288077325875019802),(930,2028436574841048498591740620718112),(931,3449191),(939,9150666051479267647654),(941,3481963),(945,7896138818633998917771),(947,124528251295934270784405529),(950,3449203),(951,100617059221639),(958,3449209),(960,1558296054712647739),(962,122408203798455938494070850),(963,125358755561632),(966,75264524642111064458494120),(970,14497177738),(976,10551947470167238508569),(977,199017712181283),(994,684627416971264024),(1012,9150670554527394300072),(1013,963152109616575732607795412998),(1032,819754099772031030),(1034,80273610948666),(1036,864771402066083904),(1038,12618090910408166268998),(1039,8892366596801189044418),(1041,927840490828922958),(1042,9187505479386580361361),(1043,963869287847886934),(1045,80273610948698),(1046,136905372786883),(1047,7383693398171521643463519716663340),(1049,1310813),(1057,100616455241874),(1058,819750799357165583),(1059,136905572950073),(1061,96768768704678),(1062,13761568335255637671942),(1066,596756922740532746383950880911),(1069,116009685147786),(1072,972895730905047175),(1111,14362001441),(1117,100059182391339),(1119,14564319433),(1120,1117025214175764678),(1142,15200626059232449781792),(1174,1080969473349263407),(1175,116010826260627),(1178,2629919),(1181,1035913683047817277),(1183,1288079525166710806),(1184,113813010899089),(1187,15435874331),(1188,3088695),(1191,127008761110697),(1193,3481959),(1197,544999334170386520),(1199,13893189703),(1200,127008023109834),(1203,11142297321521979711530),(1205,11806425149669892284448),(1206,105563586494497),(1207,11584848044703789326362),(1208,75264192533143952200892568),(1209,8855301932278463569979),(1210,13892698183),(1213,8486466157489234174016),(1214,1288079525166710798),(1215,11142315338119512449038),(1218,14429716633),(1220,2629947),(1221,767614100285683728870908674075),(1222,1044962122311065775),(1226,16711418009),(1227,125907034644600),(1230,3416379),(1232,125357345996953),(1234,125359158264002),(1235,10738671706),(1236,3481903),(1239,1292580927314640918),(1240,125357345939601),(1241,508942495779250208),(1242,2547999),(1243,125357346267289),(1246,869290946961080477),(1247,106114617548960),(1248,8412679174597394219031),(1250,3514655),(1252,856757874586225719177231654945),(1253,100066296799286),(1254,7932924192900087103622),(1255,14315123807345938333762),(1256,14430003350),(1258,14765203601),(1259,3416411),(1262,1121528812863504568),(1263,127008023109774),(1264,8892371100401084678320),(1265,59822521210098784730594229708680224808),(1272,113812742463627),(1273,1310877),(1274,132504104575136),(1276,1035945575462789254),(1278,107215268880409),(1279,1040432130981970062),(1283,15503745190),(1286,13208413754460270542886),(1287,136355885293748),(1289,1035913683047768091),(1290,109412029908202684592807978),(1292,16711983288),(1296,1695939),(1297,1035927975893524519),(1301,104579684274942151886290970),(1304,91282754745906969293742122),(1306,9187505488733838868674),(1307,3416435),(1309,11142315338119445266446),(1310,1116998267818156087),(1312,1396163716999209010),(1313,508942496047685664),(1314,1116998270905163831),(1316,136351119769643),(1318,1286289),(1320,1121528812863414441),(1323,4036587345214876296287292840751223722029154338),(1324,86445317365402086047965238),(1325,1116999922856960055),(1328,11585073225236054728730),(1329,3209985700644520198170),(1330,3416427),(1331,117657945194519),(1333,121509928083654),(1334,1080943079768596527),(1337,9187577558973267247304),(1340,1026942225639629000),(1341,864770300876283968),(1344,1026940026482163906),(1345,1121521664561520797),(1346,1121521666105114818),(1347,100616455241779),(1350,864749956622573611),(1352,1035933475129811008),(1353,14496800913),(1355,968389382498762887),(1359,1040432681274704047),(1362,132506990739505),(1368,927847086018904097),(1369,869290946759630990),(1370,1288077324331466777),(1372,14765531281),(1373,13651626560120932646962),(1375,1292566082363932698),(1377,136903627784342),(1382,1026940025743884441),(1383,1116992773347090489),(1385,1288061931168702486),(1386,85772108693537),(1387,96768767647759),(1391,123324084731801904668377138),(1395,1085494518957400233),(1401,3514711),(1402,14496768145),(1403,14765719585),(1410,1802273),(1411,1802329),(1413,13651113095330674720818),(1414,75264635363109006095343816),(1415,16711909591),(1419,15089733922307694616582),(1421,13208413754460270772294),(1425,487304290122605574901487157182466651111458),(1426,1121523315976364201),(1427,132506520658095),(1428,1121530463808970968),(1429,1558304301049856011),(1432,108203104088588605979025455),(1433,1558296054712582203),(1435,927827295346475041),(1438,1310809),(1439,1117010368755138712),(1440,1040450275608510671),(1441,136905372827879),(1442,1288072926284955665),(1444,96718234826095207838384153),(1446,13893206214),(1447,13892698187),(1449,14765236369),(1450,13758603409),(1451,544971292731113504),(1454,1026939475719635101),(1455,1414234198319259698),(1459,1597518),(1460,1121523315976626377),(1464,1121528812729393328),(1465,127558852821031),(1466,106115221545105),(1467,136904701403248),(1470,9187523509178924023992),(1473,247605539200129040543652315146),(1475,1085494518957547718),(1478,132506990485703),(1480,118207567044679),(1481,1630361895557636173),(1482,13318999609771288756258),(1483,127008761258150),(1484,8486479672687170011270),(1485,14765531293),(1487,10469466139),(1488,1044962122311327951),(1490,127008090284233),(1492,1666466566462398514),(1493,117659959230487),(1494,136903627743435),(1496,122105197422654854925770786),(1497,1035947225669820618),(1499,16616688715104353167133541411229655046),(1500,13893132430),(1503,136904500068512),(1504,123616834470152191827386402),(1505,13208413748962376736809),(1506,1288077325875019790),(1513,8412539555311223431340),(1521,1121523315305160857),(1522,100067437764751),(1523,12618090910408166268950),(1525,27808651550416138681237526),(1526,1974501),(1530,932356186829086859),(1531,119311374639250),(1532,8486322025257252274310),(1534,96218408665226),(1537,106115020071065),(1538,1026927378205712529),(1542,96218677100583),(1546,16174669997),(1549,8486470663288824971398),(1551,1040432681274695830),(1556,1040455773166624934),(1558,16711983319),(1559,2089335797133173826439968242941962),(1564,3367548648892260790728930442054176270729756678),(1565,11437499272096421175334),(1568,8855486620552029077654),(1569,13060772240176380764199),(1573,1072111691360620170398830813226),(1574,1121528813870399654),(1577,14497276099),(1580,1035947225669755014),(1583,131955220938810),(1584,113259361722383),(1587,1540279456911474743),(1590,131951865233435),(1591,927847080649941007),(1592,163425616307353245215308726278),(1600,864790096045736000),(1603,1026942225639727298),(1604,12416573609),(1605,121510397894802),(1608,1026938926232256672),(1613,6715263390865646919705),(1616,1040455770549117063),(1617,10551947481162623344672),(1618,96768768532615),(1620,1769505),(1622,13577348635934797389872),(1623,14497095825),(1624,1121528814205984944),(1629,131957033476281),(1630,13355929156955920621615),(1631,1121523315976298665),(1632,8412710711339724832925),(1633,14497095833),(1635,9003074067446503940253),(1647,106115221545133),(1648,96768768655499),(1649,101167352152230),(1650,1288072928499548177),(1652,1099010816069042349),(1658,927841582420713487),(1661,13208386729564038815782),(1665,130303940485286),(1670,132502963740838),(1673,13892935819),(1676,9150666051479267508390),(1677,79170139275279),(1679,14462490573459618586630),(1681,58639691477378641496719494),(1684,13355924648408021327914),(1685,16174678189),(1687,7600851288121161212048),(1697,74962256293718160435437736),(1698,1026919682631073959),(1704,1085463728873414798),(1705,91277847448039477437923375),(1706,103367622207080622914215958),(1708,2028374673607142817089751238328326),(1709,2028404388097315963414624241598479),(1710,968375087236817043),(1712,132506654736553),(1714,11437499272096421175318),(1718,98967590600810),(1723,828762948898177171),(1727,75264524642109965081100456),(1730,1819518574713471015),(1731,810742502202146832),(1733,1035926881885814886),(1736,1425454),(1739,83572548124705),(1740,4464621008333423632416),(1741,1288108665379086368),(1743,869298093920878737),(1749,411078048925822023393198867443441444667426),(1750,10847144907794660253719),(1752,7342512083313423121744144143638577),(1753,869295894964731965),(1755,932341891634380939),(1756,8523413693231168536719),(1757,14351864159359312551942),(1758,1121521664561225873),(1760,1286297),(1762,14462706763836066160646),(1763,16711360545),(1764,9150404794861318774800),(1765,7158165463545855164550),(1769,2028404386283927211470834052063238),(1770,13872496542763753201720),(1771,1288108661419540502),(1773,14351864157160289263626),(1777,9187505490931452477597),(1780,125357345972377),(1781,1121521664561250461),(1782,112443752355270242096021554),(1783,10884029392041627942946),(1784,1288142746280001558),(1787,1121528813870317752),(1788,14942159963120948363279),(1794,32342123274879160088264721),(1795,127006680727726),(1799,13208332681419566997542),(1804,1080962878159519856),(1805,111829881506892948957519927),(1806,27203930336646697224339496),(1807,16174784685),(1808,136905372786893),(1810,11437733490063571353655),(1817,113253590360079),(1823,98967590600794),(1824,16174817453),(1825,16643981339),(1826,136903694672053),(1827,86445796863649464919375904),(1836,1085494518219399344),(1837,932353984181616687),(1843,1040450275608486038),(1845,864770297587572761),(1855,12953198685),(1861,14497095837),(1862,247610677356250354299502420008),(1865,1288072926284922897),(1866,1414163272303001629),(1872,1085474175777505425),(1878,1121515066753458342),(1881,1288061931168702478),(1882,100617193644201),(1884,117657945956491),(1885,11142090152090762821673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f42e584ed1951 0x10ac0ed827b065e 0x17042df8b1b19f6 0x23ec33e85550b12) (w 0x11041458eb51a86 0x254c33788ff11fa 0x1df40f38a3703fa 0x2400d890303b2)) (q (w 0x338402f828284f7 0x348a02fcca50642 0x162467d81db19c2 0x329402f8a9f11f6) (w 0x23fc47e88b904f6 0x6c48181fd12a6 0x30ba02fc0e704ba 0x23ec0298555018e))) (q (q (w 0x73c1668d19015e 0x312c67183270712 0x23dc45b844106b2 0x102c0ed81e7146e) (w 0x2444f829704ea 0x8d447f80e704ba 0x1b1447e805f1b22 0x31e444801b0396)) (q (w 0x2c6c21585fd1c39 0x15540ef8dd50b7e 0x23ec33e838b0712 0x31c19787570162) (w 0x3644205829703b6 0x974004889f00be 0x23fc47e844101ce 0x19bc0e586c50dee)))) (q (q (q (w 0x7643be81fd12a6 0x17e444801b1206 0x133c2fc8a8704b9 0xff427481810996) (w 0x15542698b1b09da 0x23f4220875711f6 0x28dc0fe895311fe 0x17c00d890303ce)) (q (w 0x162467d40c7865e 0x36446a188fb03bf 0x21bc004889f0816 0x31c0ed82191876) (w 0x23fc47e8441065e 0x254c0e586d90d8a 0x222400d890303fa 0x227c2058d90818f))) (q (q (w 0x8660ed800903f6 0x9ee11a898b015d 0x337c0f985091a89 0x227c3eb827b1b22) (w 0xb6461d86c9067a 0x77c47d821910de 0x23fc47e88f903b6 0x254c0e586d90d8a)) (q (w 0x222400d890303fa 0x212c6c841f3818e 0x734110827b055b 0x77c47d8d190afe) (w 0x1b1447f88fd0882 0x7f44a981cb0db2 0xcac43782d91206 0x6c063805f03e6))))) (q (q (q (q (w 0xff4003427b9112 0x2c6c2fc84ed099a 0x1e00d855509a6 0xe2c14b8bb706bd) (w 0x2bc1da889f017e 0x50c6c885ff048a 0x81c2c3822105c2 0x1c47d8d190afe)) (q (w 0xb6413d8027062a 0x7cc195886f04ba 0x28dc3be805f018e 0x79c0ec867312a6) (w 0x110448181cb03fa 0x23dc41488b70036 0x1e44488ff11fa 0xa5c4b5817904e9))) (q (q (w 0x1e202fc6c50dee 0x25fc14583cd06d2 0xe1c02f889f02fa 0x1b1411a80af076a) (w 0x197a02fc1cb0ce6 0x1ac405d83610296 0x32840f681c90452 0x8244258ce10506)) (q (w 0x20a445b84410516 0x76c2b7801b1172 0x1e205dc8891b22 0x22241878b9f1b82) (w 0x30c4268602818f 0x17d42fc84af05f2 0xd8412985af0472 0x17c05d8153018e)))) (q (q (q (w 0x76c013857f0b0e 0x22dc2208c3b0636 0x183447f88fd1052 0x1b6416c830f000e) (w 0x28dc0fe866f0396 0x17e444801b03ce 0x17e46f680c31099 0x31e21981528177)) (q (w 0x1dc4081871b0949 0x2ec25780c30393 0x16bc2fa85f91bda 0x8e411882f3018e) (w 0x19bc16c836104a6 0x7ce0f38a3703fa 0x37b405d84af0391 0x31c2d785f50bf2))) (q (q (w 0x38fc66f889e8177 0x31e19782e90662 0xb6411c82310175 0x79c51b81fd0cde) (w 0x269205dc1f3017e 0x181c317864d0b3e 0x22e447c8cdf1c7e 0x1bf205fc441197e)) (q (w 0x20a445b889f075e 0x18e41d841c991ee 0xe1c0e480bf0b7a 0x7cc0be80bb06fe) (w 0x183447e8829116e 0x19bc0e5867305b2 0xcbc2b7888903fa 0x6c2208cbf018e)))))) (q (q (q (q (q (w 0xf341cf8e3e8177 0x8e46ed41c999be 0xa741d6867b06fe 0xa2c10781c9113e) (w 0x110465f80c70176 0x23f447b8829116e 0x6c0e5867305b2 0x2ba05dc32f1112)) (q (w 0x2ec6c88a3b02fa 0x1b1416c88fd062a 0x2ee444801b0396 0x9bc0a985c11ba5) (w 0x19bc47b8829116e 0xf3444f41f383fa 0x7cc4bf828b052e 0x2bc1da838705e6))) (q (q (w 0xcbc33986c503c6 0x72c36c831f0416 0x8a41d6837e83e7 0xa2c0e48283113e) (w 0x1bf20e4c32f1112 0x2fc44f83af0046 0x37b42d7837f070e 0x19a4355877703da)) (q (w 0x54c2de85c10cf6 0x7cc6c880c70392 0x82c2bf85870b42 0xcbc05d831f03b6) (w 0x22dc220856f00be 0x23fc47e88f71052 0x1b6416c80070c1a 0x7f433781cb0ce6)))) (q (q (q (w 0x222400d81e7146e 0x2ee11082e080bf 0x10f459885a91b22 0x23f431786310b0e) (w 0x17ec0fe8953000e 0xb6402f88fb1616 0x6c44481e7146e 0x15cc2688180817f)) (q (w 0x31e07385871882 0xff426884eb0301 0x1c720e4c0e7092a 0x6042528a3507ce) (w 0x7242b9858b090a 0x3224063862d09da 0xc6c51180c31b22 0x12bc05f832f1876))) (q (q (w 0x155458585f90bf6 0x254c51b805f11f6 0x7f40f386d915e6 0xc3c16c81cb03e2) (w 0x23dc45b88f90036 0x222447f88fd1172 0x2f0456f405f800e 0x1fea05fc12f04b6)) (q (w 0x30e0c7819f1bd6 0xcbc1ae87d7017e 0x23e458585fb0c5e 0x222445c88f71052) (w 0x1554004889f0c1a 0x30a05fc8fd0036 0x1f5c44f88b911f2 0x4bc6d883c08187))))) (q (q (q (q (w 0x30a063c1fd0eb6 0x1c020e4c0090b2a 0x140422e81810932 0x38fc12481c716fa) (w 0x9f42058d910766 0x18bc67185fb03b6 0x724063832f0c6a 0x162c28a80bf05a6)) (q (w 0x22dc47c85870b1a 0x23fc45c88f71052 0x21bc004889f000e 0x1bc447e855500be) (w 0x28dc0e586c50352 0x2fe444801b03ce 0x3562063c1cf0645 0x96c09789b30412))) (q (q (w 0x38fc3eb80c30492 0x338c197835b06ba 0x15cc0ed802b018e 0x1bc44a980bf19f6) (w 0x15bc0d4855503fa 0x23f447b88290036 0x227c003888911fe 0x2fe02f886f0012)) (q (w 0x36446818cc70ff5 0xf044d9828b071a 0x189c44488b901ba 0x227c47f857f172e) (w 0x253c1a98e3f065e 0x30c22080bf11f6 0x17c437800906ba 0x23b46c841c9800e)))) (q (q (q (w 0x72410c81fb0d76 0x23fc197835d0186 0x21bc004889f000e 0x30e05f88fb00be) (w 0x17c437800d0431 0x602006c0bf11f6 0x3ab427684df0772 0xcac67183fd01ce)) (q (w 0x23ec061800d0b0a 0x1c02f886f017e 0x2bcc0f8400d8882 0x16141fe881d00bf) (w 0x60400d84ed0882 0x2ec2d440bf801a 0x119413e40bb887a 0xb6425840c3893e))) (q (q (w 0x30c671827d001e 0x6c24f85fb0c0e 0x2bcc63384b0801f 0x6c006849f03e2) (w 0x30ba061c18109da 0x32f416785c1089e 0x22ec16e82d319f6 0x17e443b887910ea)) (q (w 0x1d1c24f80c31c36 0x2bcc1eb81fd0eb6 0x17cc276800d03e2 0x6c0c081d90eda) (w 0x223c59888628187 0x1d1c06181c99122 0x36440e78ce303b2 0x161c21e80bb0b52))))))) (q (q (q (q (q (q (w 0x3405f800f0c5e 0x218a007c01b0302 0x319a05dc49f18ce 0x6c24f81f115e6) (w 0x1bea05fc18109da 0x1e045958b93096a 0x1b84201827d05ba 0x21dc40788750962)) (q (w 0x1d6c0ec876d0e62 0x135440e802903fa 0x7c457980bb093e 0x2bcc1eb80bf0036) (w 0x17cc276800d03e2 0x2ee0c081d90eda 0x1f7a05fc0f10fb9 0x2fc2aa823b0126))) (q (q (w 0xcb416685f9037a 0x6c24f84d501ce 0xcb416687070262 0x39c05d800906ba) (w 0x1db437b83d709aa 0x7640e589c515e6 0x60424f84ed03e2 0x32ec2bf832f001a)) (q (w 0x3e00d8441001e 0x24e43282d902a9 0x37b205dcb3110c9 0x2ec45340bf8ee6) (w 0x140400740bb914a 0x30e16c80ae801f 0x5a20f9c08f0319 0x21cc6434219828a)))) (q (q (q (w 0x2ae4432423b90d2 0x6760ce819f0f4a 0x140c01b87090782 0xe341d585010a5e) (w 0x2a02122c8630fda 0x916122886910e6 0xdc3f6823b0339 0x8ec2a6419d8a06)) (q (w 0x12c411483a284b7 0x107c2228bf910ee 0x21144ef84830902 0x29644358eb300fa) (w 0x67411d8ab904b6 0x218c3f681f1138a 0x1f220cec24510ca 0x148c4e58ab91936))) (q (q (w 0x63c02888630432 0x8ee4d887a48433 0x21940cf81a10f92 0x68643488730432) (w 0xa9c182805d0fd5 0xe340a283bf071e 0x7c439881a90de2 0x26c443e87a510c6)) (q (w 0x219c40788710a26 0xa40d0886910e6 0x7c4579881d17ce 0x674437805109da) (w 0x2bcc5f38bab0fda 0x21bc02884ed03e2 0x270443241a1833a 0x7c45798be70342))))) (q (q (q (q (w 0x13b4434887310de 0x4820cec19d00a2 0x5741fe807d0906 0x21a441284ed0772) (w 0x1440ce850f10e6 0x2eac3d281970a02 0x21cc280850f104a 0x6863e4819d10d2)) (q (w 0x7c45798be710dd 0x86627680511756 0x21d425880eb10f1 0x4844ef881f0906) (w 0x7641e2874700fa 0x1e940cb886f10c6 0x68443e821908b6 0x67443488730f92))) (q (q (w 0x2f9a075c19d1b82 0x6443f6405f80be 0x8ea0cec7c90a66 0x67443488730326) (w 0x67429987ec833b 0x33045cd419d960a 0x3ac2a341a1835a 0x2eaa10cc5330036)) (q (w 0x19c211dc0e71cce 0x69c2a4424581d6 0x9764a981fc84b7 0xfea137c2d90775) (w 0x754260852f02c6 0x74c6548a0f19d2 0xea430941638b8e 0x148c1008b6684f7)))) (q (q (q (w 0x12a424f827b0c9a 0x58c1f688b9118e 0x27d4187805103a6 0x58e00d85c7031e) (w 0x17ec100c49b0c99 0xfa444c81bf033e 0x13b4281811713ea 0x7543c388d318a6)) (q (w 0x58c70f818f0b8e 0x291452d89a0822f 0x45c0c781d513ea 0x1fd40cf87d0822f) (w 0x63c6e38bbf1132 0x63c08b89f307aa 0x11c42a3411783aa 0x58e1d485c70a66))) (q (q (w 0x73465882ab1afd 0x283c299864c833f 0x58c1d485c703a6 0x220c30a83f8837f) (w 0x2e1a0e6c8b911a6 0x73429a427b971a 0x9ec0df81d50a46 0x7362e381630882)) (q (w 0x124a13dc0e7013d 0x9ec167c87f04ca 0xce40b242e1861e 0x222444f831585b2) (w 0xb8627380e705c2 0xc3c24f826f059d 0x58c2fd82a9022e 0x171c1d481cd0c9a)))))) (q (q (q (q (q (w 0x9bc12f889e84df 0x19342fd82a9022e 0x97e2e383a9039a 0xc3c12f82e100a1) (w 0x17ec0df82a9022e 0x58c0e984a9097a 0x171c1d481cd0c9a 0x9be13d84e684bf)) (q (w 0x9bc028849f0775 0x97c481889705b2 0x19342fd84a9097a 0x45c0e9830f039a) (w 0x6fc0b183a90b8e 0x225c6a9891e837f 0x21fc6a988a4839b 0x1b141e381cd16ae))) (q (q (w 0x364414581cb0dee 0xaa40df8c151a56 0x6c0b18117061e 0x6fe5cf80c282c7) (w 0x5141b9838d0dad 0x23f440188a71122 0x37e06f85e8839b 0x171c187887f04ca)) (q (w 0x36420e9ce41022e 0x36da0dfc2ab037e 0x6fc69542418482 0x6fe00d816303a6) (w 0x45c0df8a3d0399 0x6fe00d8e4102c6 0x22440a2838d04a5 0x58c47e8803114e)))) (q (q (q (w 0xb520a2c01b1c82 0x30c11a8a1303ca 0x34ac14582ab1b22 0x11040df819f02c6) (w 0x51418785c70036 0x1d544f18dec828b 0xcd434286690ee6 0x1db406f81638662)) (q (w 0x223c23281d90e8e 0x51443f888b1026 0x11040df860d033e 0x92418785cf0036) (w 0x37e72081170b8e 0xc6208bc2911645 0x105a0a2c31b1b5a 0x21ba0cfc41908b2))) (q (q (w 0x30a0dfc863078a 0x7363308d6d029e 0x2022092c12501b1 0x74e3fd87ef0c2a) (w 0x6443e580c90fad 0x32bc5df84ed03a6 0x29c56a818f07d2 0x25b44578009033a)) (q (w 0x26940c887d08193 0x32629180c90936 0x74e3ed81910ffd 0xdc0c887f51921) (w 0x63c29781d30192 0xb6444440c98a66 0x22ba0e9c16500be 0x64c3da4249930a))))) (q (q (q (q (w 0x34a12fc49b134a 0x7d4278825f07e6 0x922069c0c90a5e 0x265c47c86610c2a) (w 0x11c4d881d703aa 0x240ce818f0a46 0x144424d819506de 0x185429540478192)) (q (w 0x144c28188d3115e 0x67402388b90a9e 0x126c0ca836f0012 0x324291818f0a22) (w 0xa4c13b404781a6 0x5ec6ed867b03ba 0xe6c12882748193 0x17d2069c37905e6))) (q (q (w 0x8ac124c5571b0a 0x1bb4069837f057a 0x7940f186650e7e 0xc7c0a58179028e) (w 0x1b1416c812502ca 0x1db40e586730db2 0x310c2fa40d383b2 0x1cfc17982f91876)) (q (w 0x8ac11986650192 0x5dc057825306c2 0x1db406980fd01ee 0x72c0ec86c50db2) (w 0x12d413e40c985b2 0x15a432740d38932 0x1e3207bc56707e6 0xaac6fb8b29060e)))) (q (q (q (w 0x1ad44b8425f855e 0x9ee19c815a84df 0x802154c5a503e1 0x15b41f98387071a) (w 0x15a455242018ad6 0xabe14b890f0ad6 0xb3e34b893f1119 0x1bc40ad82011119)) (q (w 0x209c0cc80f1059e 0x286461687db065e 0x23e4640856d0922 0xb3e0eb81d503a2) (w 0x242c0c2819f11b5 0xfdc1f981e713ae 0x754413849f111a 0x23e448981d103ae))) (q (q (w 0x338c00f832c833f 0x243c48581df03b6 0xb340ec874717da 0x362c48b801b054e) (w 0x75c0e88c810402 0x23e4446814f03aa 0x9da00fc19f059e 0x15a42b3809116e6)) (q (w 0x2cc0d78030833f 0x7540e882c7016a 0xc403284588063 0x1f404184811b0e) (w 0x15fc2be81db04ee 0x7f44d4819f11b6 0x26346c882af17da 0x15a41fb8567003e)))))))) (q (q (q (q (q (q (q (w 0x7540eb81d11902 0x8040a78252803f 0x7446408873111a 0x23e400f81d503ae) (w 0xcbc671401f8036 0x2ce087876e8063 0x2fe205acb27003d 0x23ac03e8ba1152e)) (q (w 0x11c1cb8445092a 0x126c599878102d2 0x8a432685230a66 0x94c1b08d91070e) (w 0x79c4eb801b039a 0x75c44688f9029e 0x15b40e883f30ace 0x21cc2b5856903aa))) (q (q (w 0x2232023c01f0012 0x24443981e51476 0x246c881cb0d8a 0x242c02388db003e) (w 0x43c38f8906821f 0x240e885690ace 0x140c1b8410f803e 0x12346c3854f16ea)) (q (w 0x7440eb80b5121e 0x236c00f800903aa 0x2d6616810f008e 0x63c0d880a702b9) (w 0x7c0048873016a 0x2d40d98132821f 0x7540e881d7021e 0x2d602388db003e)))) (q (q (q (w 0x3de05a804701ed 0x6cc2a784ed02e9 0x2fb4487848d1b0e 0x3dc6c5840710e6) (w 0x7440eb81d5104e 0x2d400f800911b6 0x32a40ae401f808e 0x11e03e84dd01ce)) (q (w 0x11fa05ac28b02bd 0x53c1d04047808e 0x1ec43d38dd701ef 0x32c7358036821f) (w 0x3de07b893e8267 0x372c19780b50505 0x216c0e088190142 0x4cc241807d00d2))) (q (q (w 0x2406a83e301ce 0x11c08584dd10c2 0x7600e8482808f 0x39c40c87c50332) (w 0x1374430800901aa 0x3dc43f40698216 0x26cc43f40b5913e 0x25c02340f79126)) (q (w 0x1564112404780d2 0x76073801c80d3 0x25b40658bf71525 0x301400b409781aa) (w 0x66c04b81090e6e 0x3541f18071003a 0x7600f80470012 0x1c6032806d02d9))))) (q (q (q (q (w 0x25e5fb8c8b15ed 0x11c17f83f10ec5 0x25ba084c01d01aa 0x23f444487fb046a) (w 0x26744eb8521113e 0x42e15d85590d32 0xe1c08783090169 0x42c03881730346)) (q (w 0x19403681091b22 0x2424a80e7088a 0x12fc6458eb9012e 0x354023801d05fe) (w 0x36440018dd680cb 0x4ec112400397ea 0xc0d1807702da 0xbfc25f806500d2))) (q (q (w 0x3ae404b80e71916 0xe06a8047003a 0x6041fe84950551 0xe00184e101ce) (w 0xc06a87270231 0x20640d08718803b 0x5c0ae819b0326 0x39c03e80330136)) (q (w 0x7c00e80d507c6 0x11e00e84e10906 0x282032c79508fd 0x194019811115ea) (w 0x137400180d5008e 0x842001c01d09c2 0x27c400e800309c2 0xe00e84e10006)))) (q (q (q (w 0x36200ec01f16b9 0x116a019cd9118c2 0x7c4d24047803e 0x1a600f8b0c80cb) (w 0x2b32036c01f1509 0x7c0094071803e 0x1de00f8bbe8027 0x14d204bc01f0a19)) (q (w 0x7c4db40a1803e 0x35600f8a78816b 0x378a084c01f1809 0x7c6f5410b803e) (w 0x46600f83c2821f 0x37a2099c01f0a85 0x7c541413b803e 0x5ce00f8c9082db))) (q (q (w 0x27820cfc01f1361 0x7c12c41a3803e 0x74600f8dbc839b 0x35120eac01f17a5) (w 0x7c0f741d7803e 0x33600f80cc83df 0x114a100c01f0869 0x7c3c64211803e)) (q (w 0xabe00f83b684b3 0x1320e1c01f0385 0x7c0d0404d803e 0x7e00f825e8343) (w 0x404024893515a5 0xc733425f832a 0xf6404c40039682 0x66c06e409987b6)))))) (q (q (q (q (q (w 0xb3612686ae858f 0x262167c5010005 0x220445b81f10e62 0xb8602685468133) (w 0x62a17fc38d1d29 0x1bdc350812f0bae 0xc2603e815e860f 0x622106c20d03d5)) (q (w 0x211a0a6c08b029a 0xeec0b2805f0bf6 0xc8e54883a28643 0xc9e3e9850b11a9) (w 0xcae46e8ce50f6d 0x61a163c2a3058d 0x39ac3e6432d957e 0x27f43e840cb8196))) (q (q (w 0x10740ba805086b3 0x162409e435f87fa 0x6f4707883086d3 0x2641ff436b836e) (w 0xdce6bb8ce286df 0xc6e18d89b5030d 0xe3e454806f0781 0x27141cdc26d1d65)) (q (w 0x224c0f8807b0602 0x22a4055806f100a 0x83c3238eb2873f 0x1ec4e282d30496) (w 0x8941538301071e 0x224c486883903e2 0x22a4055806f100a 0xb5203dcc6d0132)))) (q (q (q (w 0x7f44d48a3b1ab6 0x155449042d58132 0xe861c3837e871f 0xa0e1418b5f0795) (w 0x224c30782d90635 0x8de04c8236874b 0x19921d4c0990f09 0x26433343b18132)) (q (w 0xefe04c89ce876f 0x196a1e1c0990e09 0x26432f43c78132 0xf5e04c8b16879b) (w 0x30ba1ecc09918e1 0x26461c43db8132 0xfb604c8df887cf 0x36ea1f9c0991bb5))) (q (q (w 0x2640a843f78132 0xd5e04c835682a3 0xd9209bc099026d 0x26438b43658132) (w 0xffe04c874487f7 0xf22201c099090d 0x2641ee43c98132 0xb7e04c82de87bb)) (q (w 0x2040c0990101 0x26401a40018132 0x26604c80c8806b 0x4a2064c6f102b5) (w 0x24160412982b2 0x102e08684ba8583 0x212a0f7c3d503dd 0xde413a416f82de))))) (q (q (q (q (w 0x1b140c484b307ab 0x17b40e589c50dee 0x105e0a083008827 0x107e43f825310c9) (w 0x63c0fa820112d9 0x806161841e83eb 0xb0c0ad82a31b91 0x1cf220fc1cb0dee)) (q (w 0x2832211c101135e 0xf62215c4d31722 0x112c69485b5049e 0xf665fe8d90849f) (w 0x240a12ec25d19f5 0xe9c3e54433813e 0x3c43cd43a7910a 0x223c5338156886b))) (q (q (w 0xe7a21ec889110a 0xfcc33d439f98da 0xdfc02c838087e7 0x66408487e08703) (w 0x22a446580ab0c42 0xa9c18982248157 0x254c3b681628627 0x76406e85550716)) (q (w 0x24845ab82c303fa 0xe9221fc839121a 0x6021d2c33701de 0x224c16c8a6313be) (w 0x15407244498c1e 0x114e54688a681cb 0x115e472833d0fa5 0x361a22dc3c70cf5)))) (q (q (q (w 0x117660189bd09ee 0x19cc6b283af06fd 0xb640ec81cb0cda 0x4044e8818088bf) (w 0x764336831f01ce 0x16140ed881505b2 0x118e0e281c107be 0x91a235c3df0b09)) (q (w 0x714231886902ce 0x71600d81c107be 0x442123c52302d1 0x4464e88c530a06) (w 0x702231c0010899 0x2854463447196ce 0x70411481fd0eb6 0x20ac0e2870308e2))) (q (q (w 0x15c40f841c18036 0x3bc18d41c5880e 0x78460f433d867a 0xcf616c833c83c3) (w 0x11c6530898904f5 0x180c19f82f902b5 0x227c0a7887e82b7 0xe2c10482a485f3)) (q (w 0x9ec5ab86c90712 0x11de04283c488eb 0x59223cc3570395 0xa3e16c8253051e) (w 0x17d41e385650cf5 0x6e416c822b0466 0xafc4b087108467 0x13fc28080cd01aa))))))) (q (q (q (q (q (q (w 0x2d9c2a7854d0daa 0xc941fc40cd88e6 0x1eaa06ac3eb0992 0x5408842bf832e) (w 0x44600480470016 0x240ce83ab0131 0xdc0c8843a8133 0x13fc65741118222)) (q (w 0xc940888ab8864b 0x63c29881728223 0x44456a8037057e 0x63c4c2818f0a9a) (w 0x49471980d8806f 0x25b402380ca8223 0xa2410e81cc82e7 0x66c40c41cd850e))) (q (q (w 0xebc21c4017802e 0x26c6c8421d84a6 0xafe39688ac8513 0x108401b835902e5) (w 0x5ce33483c2806f 0x11e215ac2b51b21 0x136c2754325852e 0x1aa420843ab89d2)) (q (w 0x52411243c3877e 0x8c012827087d7 0x16402d83a28823 0x16e1078eba80b3) (w 0x10ca210c2ab1b21 0x227a219c4f501e2 0x36aa21cc2f902d2 0xa2c425443b8716)))) (q (q (q (w 0x7b41d886b288f3 0x47e1d6811e83db 0x3a4c3d3447d9aca 0x121e4a78d42890b) (w 0x161c09e89491875 0x224c23b87ba827b 0xd5c53d447791fe 0x72c6c8892d0da2)) (q (w 0x10b41e68dc48913 0xf3602f82a9004a 0x13b40bb82470aa1 0x2bcc0c7881d0552) (w 0x17a0bbc49f03e2 0x8643f6424789da 0x124639e8a2a891f 0x1fec481833904bd))) (q (q (w 0x73460f425f90de 0x5166f781448927 0x98613c826104ed 0x9e647d803b111d) (w 0x7860fd81e10925 0x8940c480e700fa 0x139a249c1f1138a 0x18e075887700c6)) (q (w 0xba411b8029056d 0x2244330806b0896 0x17a46b085bd0b8e 0xf1a014c88b08e6) (w 0x21dc1df844b025a 0x7c44e2814d10e2 0x2dc0be830680d7 0x15641fe813b056e))))) (q (q (q (q (w 0x220c0fd849302ce 0x11c0c0417d8396 0xc346aa87a7056f 0x220c09d80a70f96) (w 0x29c4ea87a6860f 0xc1c2ac8593168a 0x218c5ab828b0346 0x1104448844b02fa)) (q (w 0x7c457989c51106 0xa2c014417d912e 0xbf41ab82910292 0x5f46c88091014a) (w 0x21fc0e588131116 0x5260cf80a68053 0x4ae469887d0256 0xbfc23a813b0ff9))) (q (q (w 0x274403182d9014e 0x173c3d184910302 0x784042814f08e6 0x18e6c880e700fa) (w 0x226443281490589 0x36440f0812b00c6 0x275c53289c50db2 0x1bc4073807d133a)) (q (w 0x5ac0f881cb014a 0x11cc0d4809f078a 0x2722014c029029e 0x275c579852309da) (w 0x5ac0f8854d0a9e 0xa40c78037115e 0x2b3c02440298036 0x18e09087ed033e)))) (q (q (q (w 0xd1c1e080c50285 0x26340bf87d70b0e 0x1564220813b0a66 0x1dec45c849303f6) (w 0x4ec03c40c58352 0xb6419c81650b4e 0x227c44488b910de 0x1b52095c1cb0dee)) (q (w 0xccc3d8828b0356 0x364404883c906ae 0x22e447b8829018a 0x1f5a062c1cb1112) (w 0x22e422181990276 0x3140954143913e 0x240c00d8143113e 0x28c42140298052))) (q (q (w 0xc1425c84508147 0x60424f816901f2 0x1f4044808d13be 0x27c1e28731146e) (w 0x3160a781f102d6 0x71c5d8834501b9 0xb74169838b07da 0x3644339834d07a2)) (q (w 0x237c24981cb078a 0x2084442812711ca 0x4ae014889b11b2 0x156440e80a1160d) (w 0x6040f8849315e6 0x281c5cb8c2907fa 0xc12050c1fb02ce 0x277c0c08149969e)))))) (q (q (q (q (q (w 0x67c3d3417d80fa 0xf240d1c7cb02ff 0x21fc44b81a90ece 0x277a17ec88b1026) (w 0x1f40a4430590aa 0x6040b583c513ae 0x13b417e814f060a 0x2d9c02680410a8e)) (q (w 0x110409580a11b22 0x8e41fd404d8052 0x30ec07e838b0412 0xf142388b5706c2) (w 0x237c435846d013e 0x2084442812711ca 0x72c36c889b11b2 0x17a45f285848143))) (q (q (w 0xd7c5a684830b8a 0x28417084ed01d6 0x136014804d0882 0x2860fd812313fd) (w 0x6a091ca6b1699 0xc245fe404d809a 0x4ae68687630516 0x1b14139828b1cb1)) (q (w 0x76c6c881cb046a 0x110447e8c2902ce 0x19c0954149883a 0xdcc009832f05ca) (w 0x274686882b0556 0x11045738b970142 0x22240a481fb03f2 0x18ec0cf87d68027)))) (q (q (q (w 0x36440d483c90f62 0x20a40a481810026 0x227c44488b911ee 0xa402688d71206) (w 0x13b40ed813c8027 0x19e0018c291742 0x1b3c09d863b0fad 0x19c0c0825f1482)) (q (w 0xa446b88b90882 0xb6444f89030672 0x134444801310de 0x4ec04340138036) (w 0x102026c0bd1162 0xa40268a21031e 0x4ec3e540138026 0x2942498d908053))) (q (q (w 0x15415083f2809b 0xf1404f838b0712 0xb64153821707fe 0x2454420887d1252) (w 0xa841fd4067829e 0x123452687a6810f 0x221402688930ab2 0x53c02640a18026)) (q (w 0x67c0238326817b 0x18242498d9118c2 0xf144e286f708de 0x22c40a781f10396) (w 0x4c05080bd11c2 0x355415b85928143 0x220c0cf87cb014e 0x2bcc095c7a7017b))))) (q (q (q (q (w 0x224c0f882c7138a 0x4f644b886304ca 0x11c43f08dc112e5 0x4f40a78879074a) (w 0x21a0a4c0130142 0x1e7c3d98b570716 0x18a043c121083e 0x18e0cf80a7048a)) (q (w 0x21a452d8e2508d5 0x23c043806307ca 0x27c37b86d90116 0x52416481cb078a) (w 0x28409e814f00ce 0x14cc12d40638026 0x298c30487d30302 0x11b416c8471067a))) (q (q (w 0x53c03188e510d6 0x18e00980a1027a 0x14cc2468b530f61 0x19e47f804d0ab2) (w 0xb1c03c819f0f61 0x19c43783391aca 0x240c47f81cb0db2 0x18c45c88d71112)) (q (w 0xb2c67140638026 0x364419781fb153e 0x222c3d383c9058e 0x121a033c8931026) (w 0x67c05b40878882 0x19c0438d911366 0x21e00988931106 0x2bc11a81bb1b55)))) (q (q (q (w 0x3141a0838b0be6 0x25ac1be89df052e 0x1b1451b807d1b22 0x5ac1e284930dee) (w 0xc3c239856f0396 0x293439240a1829e 0xf142498d91073e 0x293440440af829e)) (q (w 0x11bc041838d0f7e 0x124c46986f71b22 0x53c05081cb078a 0x4c0318087015e) (w 0xf12003c013000e 0x224c133844900fa 0x1c031801310f2 0x202409d8436810f))) (q (q (w 0x225c46982a30532 0x1c24053831a8143 0xb6405087bf033e 0x234c44b887d029e) (w 0x15642918b528143 0x127c080842317d6 0x277c22283fd0302 0x1e9c04d89410906)) (q (w 0x9946cc8d91058e 0x1c04380a110c6 0x1cc40be408780c6 0x2860a781f1078a) (w 0x23fa043c063010e 0x269c3eb40af858e 0xff412f84310356 0x26c4ef84830302))))))))) (q (q (q (q (q (q (q (q (w 0x36646c880af0f62 0x240c47f886f0672 0x18c00380871112 0x4c05540078026) (w 0xdbc1544063800e 0x154c19480d301ce 0x21e01b88af090e 0x14a2055c8830345)) (q (w 0x1cd43a0855701a6 0x3fc057c3c7076e 0x3840438d910076 0x15bc5588107030a) (w 0x12e457981cb0d42 0x1484230816b146e 0x5a424f81f10e62 0xee0a78037115e))) (q (q (w 0x21e469819f057d 0x1cd40128057078d 0x14a416e82a9031a 0xca406985f901ce) (w 0x72c35084870aa6 0x1cc429084610972 0x53c0b4849f03e2 0x9427783c2818b)) (q (w 0xaa402f818d085a 0x11840e586a10e72 0x127c0f887310a42 0x174057402582d2) (w 0x3fc07c827512fe 0x364414b802502f6 0x118401d8087018a 0x28dc29085f30972)))) (q (q (q (w 0x5ac0b486c50e62 0x65400981cb03e2 0x18c055814f093e 0xdc457819b0332) (w 0x1f5a009c56f000e 0x22e422186790212 0x1c0cc8013004b 0x2ac0a7821c8027)) (q (w 0x22bc08081990336 0xc54481403b806e 0x674080803b1112 0x1c01b88af0026) (w 0x11144af81768027 0x127c0f887310a42 0x2ac0a78037115e 0x1c0cd81990026))) (q (q (w 0x1e0038199004a 0x21943d0819f0f99 0x72c02682c50d42 0xbe444f88991136) (w 0x28443f401390fe 0x4e44f8013004b 0x22bc0c788330871 0x1c00980370077)) (q (w 0x158c0a940078036 0x8d46d540138ac2 0x1762568402809b 0x18e0fd80a303c1) (w 0x8f4043c3b10d71 0xe2415081448147 0x23c1fd40af8716 0x57414e82a10116))))) (q (q (q (q (w 0x59c6c8408b87fe 0x34e2708348818b 0xdfa057c0af04f5 0xdcc6e540e18462) (w 0x12209ec1fb01ff 0x1bc40a0838d0626 0x3f40c541498352 0x6dc351883881fb)) (q (w 0x59e1bd831e82a7 0xc920bbc0910649 0x222c40988931c66 0xcec0238c6082f7) (w 0x5f60f889c50316 0x61617580c106c9 0x4da0c6c38d082d 0x841d185b5025a))) (q (q (w 0x2ccc233809f078a 0xcbc215412d8b6a 0x10941a4892f03b6 0x132059c0b31836) (w 0x13648c89051062 0x2d5c19c8d99015d 0x2414418887505b2 0x19b40d486f11236)) (q (w 0xfdc33d40af83b2 0xb4c1ed82d4826f 0xf4415e814b028e 0x210448a8d911492) (w 0x20bc6f64195924a 0xe2c33487610eee 0x66e0ec876d0712 0xb4c1b2814f1205)))) (q (q (q (w 0x210448a85f505ba 0x16da0d1c1d90eda 0x1820ddc23104aa 0x6543aa8c1505c6) (w 0x68c17a81bb0cd2 0x8540cd82c30516 0x15542e78841122a 0x7643a3891f124a)) (q (w 0x82412e4061912e 0x3740cd8213032b 0x1840f0c5550782 0x173c492816b14ca) (w 0x1c48f8841122a 0x15c1d84061912e 0x8940c483a30042 0x37b416e837706ea))) (q (q (w 0xe2c33481c70eee 0x1db40f889c50712 0x1e04481405783b2 0x37b40ad85ef096a) (w 0x2f040cf87770fca 0x68c15182f50f7e 0x245410a80570586 0x6a437888d31082)) (q (w 0x1db43a381f10e62 0x15a0adc55503b2 0x56c1e080dd0542 0x18449489250aaa) (w 0x2454420891f112e 0x4ec3ee4061800e 0x1fc0c4415b9002 0x3a41ee83b100ff)))))) (q (q (q (q (q (w 0x19ec152808101da 0x29c6b24081838e 0x4ec04281fe81db 0x34420a81808347) (w 0x19409188890ab2 0x44c03885470a46 0x67c3d381a3110a 0x7c439889c50276)) (q (w 0x3a342da40d19106 0x33ec2de858f089a 0x222c42581db0bd2 0xe4c109c2691122) (w 0xa2c0ec87470fde 0x85e05b80dd04a2 0x84e0ea82e90425 0x29c1cc82ed02c9))) (q (q (w 0x56410988631786 0x7643a38c15042e 0x119444788131116 0x2dc06e82510516) (w 0x9ac226421781a2 0x17a42c385bd04ba 0x85c6c8828b0bd6 0x224406880b701ba)) (q (w 0x305410940d1911e 0x1e9c1e4829b1b22 0x99405b828b033e 0x119406883c10586) (w 0x220c4458813111e 0x29940ec874700c2 0x56a068c00702d6 0x9c1c842139186)))) (q (q (q (w 0x9c42b981eb0c32 0x2302013c555080e 0x1f4c0fc854718b2 0x14cc0c086b1004e) (w 0x1f0406787c90d02 0x1d1c3ef87d90f86 0x9e134821303b2 0x156420a81690301)) (q (w 0x148c03281230ff6 0x1fdc08980710a8e 0x1fd40cf879d0346 0x9c0d1cdc10227) (w 0x9e00381f1138a 0x1f4c3cd81ab0081 0x1e720d5cb670f82 0x6ac6e08217833e))) (q (q (w 0x104c048808316ce 0xd141d680271b22 0xe241c68339068e 0x163c0ca40838716) (w 0x1f9c3fe87c10102 0x1fa20cac8031002 0x230c0d5c1c307e2 0x14cc0d541c38516)) (q (w 0x4b20d5c5c5039e 0x231c41585550896 0x6ac008801516ce 0x73c2f485c50386) (w 0x14cc10c81d502de 0x1bc42e780ed032a 0x7c439889c50352 0x37414581d90cda))))) (q (q (q (q (w 0x27140d18c1504d2 0x8d452b419583e2 0x1f9c3fe81a38aaa 0x68a0e1c8031002) (w 0x1ee43db879f0f66 0xa440e1853316a6 0x3740ca8d91052a 0xe341c4838b0106)) (q (w 0x5ac53285cf00c2 0xd92041c0d1000e 0x1f0c0a082ff05ba 0x19cc05c87df0fb2) (w 0xd141a383410396 0x271408941958782 0x2b5c759411383e2 0x7c44e28113031a))) (q (q (w 0xe6c0c641138516 0x44c6c8828d0386 0x7c44e285cf032a 0xf041a283410586) (w 0x6ac14d87aa8227 0x30540ea85e9004e 0xd141a38341000e 0x2d4c10c81590516)) (q (w 0xa5434340278a66 0x14cc5a980271b22 0xb0c13d83470226 0x299406880830782) (w 0x1c0d4816b0de2 0xa8c0bf402780c2 0x220c1e082c3016e 0x17041e48d588107)))) (q (q (q (w 0xeb40cf8cad0f4e 0x2dc19c8341068a 0x222c44181a90eca 0x7aa041c0831026) (w 0x1a043588889017a 0xa7415085ff0f4e 0x3dc06e8311058e 0x77c08e802b0106)) (q (w 0x223c449889108ca 0x9c030888b1026 0x2bcc4e281a90ef6 0x1c0ec874703e2) (w 0x1fd416382168107 0x39475940b780de 0x2f60f889c5031a 0x20143fa82a3042d))) (q (q (w 0x8416e80a281a3 0x6e4136824b00aa 0x6345698eb305fe 0x72c33981f1138a) (w 0xea42fd895a8147 0x14cc2de85bf0c9a 0x2e46568181038e 0x33c3ec87c30fba)) (q (w 0x7aa05cc7df0fc2 0xac3ce86b10792 0x77c0cf86811636 0x1fd43f387fd0aaa) (w 0x1d1c037893b1006 0xeb405c833903b2 0x1d941c38347068a 0xeb405c8dc10352))))))) (q (q (q (q (q (q (w 0x6a43b28347068a 0xe2c1c4838d070e 0x3960158d1e8173 0x77c2aa86810ae6) (w 0x1ff42c4896b0542 0x1bc49d88030fce 0x1eec14f808080df 0x24343f08a4d14da)) (q (w 0x29343db40819072 0x44c58384d28227 0x1bc2998081058e 0x27140d486f101da) (w 0x7643a3866d03e2 0x3741c58389071a 0x370405b406f8172 0x1be1c680b900de))) (q (q (w 0xa5c34080e51635 0x1f742aa81df0376 0x1f7c3f087d90f86 0x76c0ef89048103) (w 0x3644140807b06ca 0x6e4114807d05ba 0x3acc17f80a307a2 0x27140688141031a)) (q (w 0x19cc0ec874703e2 0xf041a283410396 0x2046e082c30516 0x9ec1a08347068a) (w 0x20c03783c10586 0x6a4378802700c2 0x5ac53281d90e8e 0x140c0c04027800e)))) (q (q (q (w 0x304169836480c3 0x226a037c225054e 0x62403e84810de6 0x16d4226844506f2) (w 0x29940f889c5114a 0x1ee4538a9102d6 0x11142d884810835 0x62403e889f025a)) (q (w 0x173c43f807b05f2 0x29940f88731138a 0x229c0038a9102d6 0x303412e407b804e) (w 0x3644114807d0b1e 0xf44180818900de 0x2714453807b05f2 0x21fc450881703e2))) (q (q (w 0x9c00388a5115a 0x2cc053806a80f7 0x14ec6c8819f095a 0x25ec162859b0802) (w 0x205c44c889b18de 0x5ac53284090e62 0x22942c485750056 0x27140c481d90e8e)) (q (w 0xbe411280e703e2 0x120c44f8a91114e 0xbe40c4807d07fa 0x2a4408a81f1138a) (w 0x1ec45481d90e8e 0x6c0038027115a 0x1ae08082d6804f 0x364201fc32f007d))))) (q (q (q (q (w 0xfc1e0407b83f2 0x20609d87ee807f 0xa2041c9d50f99 0xa62ac81991106) (w 0x9c014814f0285 0x22bc08281688053 0x9c0148143006e 0x146426c40298036)) (q (w 0xea051c407038a 0x6c01380370052 0xa6220898c804f 0x11046dc81cd19c5) (w 0x57a01dce4503f6 0x139c073804f08f2 0x34c197807d012a 0x110467181cd0b0a))) (q (q (w 0x4ba027cc5303f6 0x3f204ac3350542 0xd4c6ae40b3811e 0x2e613181d6816f) (w 0xeca068cabf0311 0x109c31640d386b6 0x32c42e3881081cb 0x37dc00f897106c6)) (q (w 0x7e2cc80eb0d6a 0x15540f081bb02c5 0x2341c583fa81fb 0x30c1928a430296) (w 0x4160d486f1012a 0x7da07ec0fd087d 0x140c02180ed06ce 0xaea076c1d90cda)))) (q (q (q (w 0x1942a586050486 0x44e2648ba507f2 0x225c44480750255 0x140c0768043014e) (w 0x7c457989c50226 0x1d6121854e8087 0x1d603a8e8b0575 0x44c02180ed1109)) (q (w 0x2dd2021c1f1138a 0x19b41a88d65065e 0x91c54940ed83b2 0x3a4c07688890f4e) (w 0x37c415d81271b22 0x10c0c081010e7a 0x482021c1f1138a 0x91407581ff195e))) (q (q (w 0x240f889c50086 0x6dc0f640438036 0x50405241138416 0x140403a40a58fda) (w 0x3b4441810e80eb 0xaec6f881ad1b22 0x271403a81810202 0x48203ac04303e2)) (q (w 0x9144348333055e 0x2403a88630012 0x1172021c01b0086 0xc7a03ac79b034a) (w 0xb646b281470226 0x27140d081fe81db 0x277c03e89d103e2 0x10c07381010302)))))) (q (q (q (q (q (w 0x4ec4ba81348227 0x15645dc89df0302 0x5741128af300fa 0x44e089804303e2) (w 0x141c03e80a900f1 0x3bc0c0800313be 0x2ee40b640038202 0xc0ae82bb00fa)) (q (w 0x7c44e280430012 0x330c11d40038226 0xc004804301d6 0x10c569848e8087) (w 0xc0f889c510c6 0x2392001c01b0012 0x6b407940438a7a 0x15640a7839c8153))) (q (q (w 0xf4c1e7828f0442 0x103c0ed818f0b02 0x7643368d65065e 0x67401b88af0202) (w 0x4d2077c0090006 0x2bcc1fe83df016a 0x4a404c40f383e2 0x154c70d88ff024a)) (q (w 0x103c0db80f301de 0x1db42f9866d0202 0x67401b88af03b2 0x17a04cc0090006) (w 0x44e444805f967a 0x674080818f0132 0xc01b88af0012 0x1da08acd910133)))) (q (q (q (w 0xc0c781151c0e 0x4ec6cb41158012 0x15640a783e516ea 0x359414780ef065e) (w 0x454080818f01e6 0xdc45781d90cda 0x44c0048003033a 0x240ce8101031e)) (q (w 0x3be0018037115e 0x26e04d82111571 0x65c0c980810f95 0x5b2040c8830f4e) (w 0xa3c2ac814f1172 0x45404d808101de 0x240ce8101031e 0x2060018037115e))) (q (q (w 0x9d44bf85570465 0x72c36281d90eda 0x9ac1d083ca8137 0xbd42fa40ef8516) (w 0x3bc4bf809b0aae 0x78c0ee83d70e82 0x19cc19780db081e 0x51c336876d0d8a)) (q (w 0x7640e5816502f2 0x63c2b782d90222 0x22bc004819d0202 0x26e0408003006e) (w 0x264088810f0ab1 0x4040c7809b1106 0xdc4578009033a 0xee2040c0810006))))) (q (q (q (q (w 0x103c076802b167a 0x764147866d0296 0xdc4578101031e 0xc2b78009033a) (w 0x300c345402b8102 0x64c3e587ef09ee 0x5a204cc18f032e 0x152c54985230ab2)) (q (w 0xcbc0e9888909da 0xac04c87a716ea 0x4040c780811b22 0xdc4578009033a) (w 0x1d04124402b8006 0x51c1eb822b0762 0x94c1da838106fe 0x19cc0ec876d05b2))) (q (q (w 0x2060f181b70396 0x204092817907a9 0x19cc362818f01de 0x4040b2832f0396) (w 0x764336840f05b2 0x240ce8037115e 0x364415982828103 0xcbc20781db0102)) (q (w 0x72c0b2866d0ce6 0x22bc080818f03b2 0x240ce82d9006e 0xae01580030ade) (w 0x674080818f00bd 0x22bc01588890012 0x36ca001c003006e 0xc741c1802b865e)))) (q (q (q (w 0xa1c14281db0452 0x4040c780d900fa 0x72c33981d90cda 0x240ce8037115e) (w 0xe001801a80bf 0x2062ac8739166d 0x26e0f281670695 0x76c180802b0639)) (q (w 0x19b414282870452 0xff41d5402b83b2 0x103411b40db82e2 0x163416d82d108c6) (w 0x7940e4831f02e2 0x218c44788131116 0x7643a3866d1122 0x1fe09f807e81df))) (q (q (w 0x90c079c9850301 0x4461128101014e 0x390c3eb84330059 0x89404f860f128e) (w 0x115c0218368813f 0x10e47088dd11ca 0x223c44481571109 0x26604c87a68227)) (q (w 0x21424b87b3088d 0x3640f9834f1666 0x41c1b584290a46 0x10c59f854d029e) (w 0x22bc080818f1b2e 0x1cc457989c5006e 0x1d1c0d4877b03e2 0xe4413c410783b2)))))))) (q (q (q (q (q (w 0x424549804309da 0x1dec0f889c50202 0x21aa08ac10f0352 0xb444b40a5814a) (w 0xb644788930f96 0x5b409d81a10151 0x29c08080608153 0x153c075801a80c3)) (q (w 0x2a42ac80090222 0x9c41068572823b 0x6c1fe86b30962 0x8407484830762) (w 0x1f242c8807f00fa 0x21dc0df87ed0f4a 0x27143a38875101e 0x7c40ec82250222))) (q (q (w 0x6c42ac80090006 0x1fe054811d0366 0x160c03881910fad 0x11fc22284690a3e) (w 0x13b4291817507fa 0x1f40c7854f1572 0x674080855901b2 0xdc0f88731115e)) (q (w 0x2d456a40718012 0x1c6054807f00e2 0x2eac276809f0059 0x4240878a930302) (w 0x2410c81ad008e 0x404079407f8006 0x2410c809f814e 0x121409340b5835a)))) (q (q (q (w 0x1fc05a818706a2 0x1fe0f889c500e2 0xb4158894700bd 0x10c2768d910722) (w 0x4240878a93022a 0x6a43bd81ad00e2 0xdc45781010006 0xb6004821900fe)) (q (w 0x300c70c848d1045 0x46c4de84f700ea 0x318404d89468087 0x72c36c8d910066) (w 0x10c0b6810680bf 0x4040168c5f00be 0x6b403f8037115e 0x1c400180090432))) (q (q (w 0x156404f8224805b 0x14ea02fc02d0087 0x21ac0f887311cfe 0x2402f887710de) (w 0x1d6016855900e2 0x2403a805f01ad 0x90c112405f80e2 0x17c0d980d700eb)) (q (w 0xb42ac80710012 0xc0c111837080bf 0x36445ba8d9f0562 0x1c4157819f0102) (w 0x1f40f889c5031e 0x1564457810101b2 0x17c0ce8037005a 0x26fc15c407f8012))))) (q (q (q (q (w 0x2b5401984f70a12 0x67408080d900fe 0x17c0c78037115e 0x24038802d0ab2) (w 0x5741a88d1a805b 0x28c09340338436 0xdc4578179128e 0xacc015809880bf)) (q (w 0x1f4015cc611b22 0xcc6cb805f01b2 0x293405481f115e6 0x8640d6813b014e) (w 0xce01680090006 0x2eca02fcea10059 0x1534091821108f6 0x10a03fc0cd0a9e))) (q (q (w 0x4841e240438066 0x10c040c86310de 0xb403f800900be 0x3a8401540438006) (w 0x67408080d900fa 0x1fc0218037115e 0x156401680090006 0x1d404040038066)) (q (w 0xc0c781b300e2 0xe00480330ab2 0x21a2015c14f1171 0x220c01580090222) (w 0x1f45dc402d8006 0xdc457810101b2 0xac0048869005a 0x602016c0031106)))) (w 0x1cf4073806109ca 0xac0f889c5044a 0x339106 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,19109863487005265641663488428377161762),(1,1589441),(2,15906488491),(3,16644890816),(4,1581239),(6,1966170),(7,136905305563302),(9,202317723639856),(11,7084207329024163233825),(12,136903090692231),(13,114),(14,118760679162013),(15,616566985868011711557111013430),(18,69823103899545707074813984),(19,2031808),(20,127558852468911),(21,13086711835),(22,1695937),(23,136904701501641),(24,100617394896953),(25,13086679072),(26,9774940824157369249809953751065154881345405730826),(27,1761313),(28,127005874454574),(29,75264155639667901020430511),(30,113811735674913),(31,6751801097942783492122),(32,132505044271264),(34,136905372663886),(35,118210520391825),(36,1441187618846343197),(37,9187564034978701901902),(38,50183022047647015859545163626417872940),(39,4685771473527022275572017230520352),(40,14362787926),(43,163354645944955315847759547251088553164832),(44,58830448975883),(45,1360118426701742121),(46,15053052125886710177871),(48,14563074071),(49,8523323604194110390416),(50,14832697538),(51,594281041407439238991895281696),(52,9187577558973267239112),(53,3210026235240592629792),(54,136903761952962),(55,2332742053813708535521707353702426),(57,83568924221463),(59,16711696544),(60,100065759412247),(61,113811735502894),(65,990897480869085208),(67,1346594981489491974),(69,2292159897099179113822144528908310),(73,69520318997284393587310651),(74,11806425149669825126432),(75,1121515617918664857),(80,8523328070404704526368),(82,62266395027590213861236768),(83,10200997911),(85,3892510736),(87,4868347812305061599175295669592096),(88,11806425149670160793647),(89,1288072927828508679),(91,1121514516997644435),(92,9187564043223226974375),(93,886434588447329560670866243631),(94,17614299346060539164625163231649071133),(95,120906233092572646318964786),(97,4243233054552609906714),(98,1040455772025577518),(99,1121528264047124661),(100,1855518784631537696),(101,105563317993505),(103,118210386133016),(104,2213875024315052933134),(105,136901480013993),(106,14430003320),(108,1745010702),(109,569517405471706877304641110054),(110,35737886392352),(111,16174653495),(112,11585037196439035723821),(113,5608458752491461664792),(114,75264635318065312367788238),(117,119309226369078),(118,51509917566327511716527197915302674438),(119,569507428439327483624784519190),(122,9187514494833246453960),(123,8855301878398635597856),(126,2268364313744760357298247659913221515751738690694235308064),(127,7158165463547197341830),(130,19109944616642772262654349288686239776),(132,106663165239441),(133,1121517816270553245),(134,1121522765482541251),(135,136902218088605),(137,103371644007129451826987030),(139,32702437332454480851705718958408879864043574444066),(140,810744151738220686),(143,52174531574135881825906638357912756270),(147,13825064987),(152,13651626560119993008178),(153,1121522765616767180),(155,247605841431574934802063908870),(156,117659958435863),(157,13020405913),(158,69822624248208382640603270),(161,12885639201),(162,421967084667289578646179748031015021772834),(164,292766415063351325),(166,1288079526508888075),(168,14942272559708702466054),(169,11142914320168420458531),(170,1035933475196633138),(173,1035934573768441880),(174,2147663886),(176,136905372541104),(177,33801217360022313011377338762068873468206637219874),(180,517964540790104090),(181,3408064),(183,96768768704647),(184,1035891140911906854),(185,247613398103517349159771635746),(187,34155844108748123940339744),(189,8855364932641843699744),(190,7933027799874127790102),(191,106662896025616),(192,1753174),(193,9187564032778806100141),(194,145657469609199644183546207444986526646295),(196,157232310468622),(197,157232310435854),(198,35738087669789),(205,4036598235580089173313597255656979784693776418),(206,12214255649),(207,13020373137),(212,413),(224,94018043199622),(227,14905419600110310195234),(228,108207347177501578609770543),(229,432),(232,136902218064017),(234,824257699667894444),(236,420),(243,416),(244,61479228956678916948735770943967002658),(247,9187564034428946186434),(248,428),(250,932350687727288353),(254,424),(255,157240632016910),(256,58035154474291976380612634),(257,4243233067197262110767),(258,1035927981128999046),(265,126450682527768),(266,1612345298024603689),(268,12215099446),(271,136903694622893),(274,2147696662),(275,1085466478055350440),(278,64473683330876377718920003313610309666),(283,264949393471234821048244518918),(287,10994736881380184383498),(288,932341891634405515),(295,60149737269758787654810196241998233606),(300,9187564043223227007144),(304,11142914320168420425742),(311,75264192600711141422186648),(312,517972787932479526),(318,63779392733266),(324,113809185431598),(332,292766414593589277),(338,2271877479334687806636249575604240),(339,32989308665882),(342,96768567328814),(346,132503030603822),(349,157240632016918),(350,481918149437308975),(352,1121528812863414350),(353,35738154827808),(354,927847086018789408),(355,62126769504273),(356,43432856993809),(357,1080969475833340048),(358,2150183024433192946639856491315210),(359,136904701567183),(367,143617366974359995321851920390),(371,3539127),(375,11437373171306787553299),(379,11806208971939372072977),(380,12885426203),(381,463901001410535438),(389,1080977167783157775),(400,616528899539132577154924429334),(401,69520318695538267999698986),(402,34155844045687832680071182),(403,86446092236734625036640282),(405,86446682532540587306393626),(406,2213875024315052933142),(417,292759817054060569),(420,116010759012502),(422,11585037213481465954351),(424,927820692035207190),(426,1035927976699158551),(428,107215269855265),(437,1612415116274950179),(438,1288077326143430681),(446,11806425149670160719904),(448,1414163272303001611),(455,1080927140004552803),(459,50029926785038),(460,247606446115881701997610811420),(463,1080969474155085871),(467,86445796845599330805432367),(477,63779392602162),(478,2398346971400554889233),(480,35738154893344),(482,50031738748942),(483,1751918947952836614),(484,3689641574558494621713),(486,156546838286492651155526655015544204419082),(492,91268995694638),(493,255045873156951779398740230154),(499,411077715827796721407849408258558233034758),(501,50029926727699),(502,1823983689890152463),(506,2398342472749400956954),(507,1751932692922064902),(511,247611886540355916106073128992),(514,19647258443765338347929626),(517,1121522765482541256),(519,11437499287489785290790),(520,517972787932028935),(521,58030837683970552075911182),(524,1035945575932559499),(528,132503030833198),(531,8597218685024632193230),(538,684626314036174864),(540,864754356548460608),(541,27586980878749665626088987342541916282733447168034),(542,846820508001962237850074931258),(544,227),(550,517973337956999210),(553,105557411618859),(556,13691871370),(557,247603725516224686323537100806),(559,34759015656392788417978390),(562,126451555524666),(571,1080943082922958880),(574,427446162770274953533887961668028731867158),(580,4868253726445072753705894751240206),(581,1121501871070216225),(609,126458401448087),(637,1035933472109625382),(642,136903627759817),(645,1288077326546059289),(650,136904768413877),(656,1558295504352788506),(661,14832697402),(662,1121515068901155010),(669,12765628834750780792858),(671,10551929466763308433433),(684,1277979),(714,136904768413849),(715,13282196226605859799080),(724,1080992019110232232),(758,3506368),(761,24832032869),(772,7600923335263932358715),(773,104576326629737570555781179),(775,16107044891),(793,1121523865061097589),(820,15089887040847405711394),(823,3481969),(825,3547451),(827,864774697379110967),(829,14315123789751604543522),(834,14794739135668052885538),(836,12886081569),(843,3383583),(848,3547423),(849,11142342363015744405542),(851,503637843795665278203456558679590902759458),(866,3547439),(872,130875075275209289555632142),(876,3547447),(877,708163969235181989925675720736),(880,111829881547431942942285874),(883,13208332681418425950255),(889,864750508660351040),(912,864770300876505137),(920,3514715),(924,1288072927291588630),(926,1288077325875019802),(931,3449191),(950,3449203),(1046,136905372786883),(1111,14362001441),(1117,100059182391339),(1119,14564319433),(1174,1080969473349263407),(1181,1035913683047817277),(1184,113813010899089),(1187,15435874331),(1193,3481959),(1203,11142297321521979711530),(1205,11806425149669892284448),(1206,105563586494497),(1209,8855301932278463569979),(1214,1288079525166710798),(1222,1044962122311065775),(1226,16711418009),(1236,3481903),(1241,508942495779250208),(1250,3514655),(1254,7932924192900087103622),(1262,1121528812863504568),(1276,1035945575462789254),(1279,1040432130981970062),(1283,15503745190),(1290,109412029908202684592807978),(1296,1695939),(1304,91282754745906969293742122),(1307,3416435),(1309,11142315338119445266446),(1312,1396163716999209010),(1313,508942496047685664),(1318,1286289),(1320,1121528812863414441),(1330,3416427),(1331,117657945194519),(1337,9187577558973267247304),(1352,1035933475129811008),(1369,869290946759630990),(1370,1288077324331466777),(1373,13651626560120932646962),(1377,136903627784342),(1401,3514711),(1410,1802273),(1415,16711909591),(1421,13208413754460270772294),(1426,1121523315976364201),(1441,136905372827879),(1442,1288072926284955665),(1444,96718234826095207838384153),(1450,13758603409),(1459,1597518),(1460,1121523315976626377),(1464,1121528812729393328),(1467,136904701403248),(1473,247605539200129040543652315146),(1482,13318999609771288756258),(1484,8486479672687170011270),(1487,10469466139),(1492,1666466566462398514),(1494,136903627743435),(1500,13893132430),(1505,13208413748962376736809),(1506,1288077325875019790),(1521,1121523315305160857),(1565,11437499272096421175334),(1574,1121528813870399654),(1580,1035947225669755014),(1584,113259361722383),(1591,927847080649941007),(1617,10551947481162623344672),(1620,1769505),(1630,13355929156955920621615),(1650,1288072928499548177),(1658,927841582420713487),(1661,13208386729564038815782),(1673,13892935819),(1687,7600851288121161212048),(1704,1085463728873414798),(1705,91277847448039477437923375),(1714,11437499272096421175318),(1736,1425454),(1740,4464621008333423632416),(1741,1288108665379086368),(1782,112443752355270242096021554),(1787,1121528813870317752),(1794,32342123274879160088264721),(1808,136905372786893),(1826,136903694672053),(1827,86445796863649464919375904),(1837,932353984181616687),(1865,1288072926284922897),(1878,1121515066753458342),(1881,1288061931168702478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2146c88ab30f55 0x2c00a81c10e72 0x22c2021c07d0022 0x40406c8043005a) (w 0xac0198037115e 0x220c43481f1138a 0x1b9a001c0090006 0x14641c240018002)) (q (w 0x72c33982d30406 0x60008cbc8013 0x3642016c1fb1b21 0x2746c8404384fe) (w 0x1c64a08d9080bf 0x364203acd511b21 0x26346c8407f93fe 0x2660b78d908103))) (q (q (w 0x364204dc1191b21 0x9046c8409d83aa 0x28e0fa8d90813f 0x3642054c2690911) (w 0x13c6c840298052 0x18e0318d90809f 0x364205ac0d31b21 0x34bc6c8403b8076)) (q (w 0x34e09e8d90819b 0x22ba00fc01f1b21 0x127c1904037806e 0x3661c382c281af) (w 0x109a079c003004d 0x41e31a86311752 0xbbc0dc810307cd 0x4460f28967063e)))) (q (q (q (w 0x154166411586ea 0x204c44782fb12ce 0x44441886a68233 0xbcc08c82d90716) (w 0xa5c52180951366 0x1b6436281a90de2 0x4460ec876d0396 0x4662b2855f0be9)) (q (w 0x93411f80c1010d 0xc7402a80210372 0xbec4b38c3b0632 0x774353405583ca) (w 0xb641c58c3b0712 0x2c402a888f1062 0x1540584087852e 0x6dc09b4055852e))) (q (q (w 0x2f14207873d0046 0x47c161838b0163 0x1b64350806b0662 0xb6408c81cb0ce6) (w 0x1ac19a81d90eda 0x32c5aa896c80d7 0x32e654851300da 0xd62083c501020d)) (q (w 0x32e0658ca90a26 0xbbc18f8021078d 0x1a9c33d81e505f6 0xe041bf81b90456) (w 0x21c1d783350662 0xb6408c8037052e 0xeec2c386328043 0x139c1fe84950aee))))) (q (q (q (q (w 0x1b6418f80e709d2 0x141c0ec87470396 0xb1a08ec0510237 0x4ec3d387cb066e) (w 0x42c582411f83a2 0xcd408a410b831e 0xb0c06e896705e6 0x4560e586d90d8a)) (q (w 0xe2410481b70289 0xf0406e8c3b0716 0x1db408c81cb0db2 0x151a090c2d903b2) (w 0xd8c12c406580ca 0x20b404b8df717c6 0x28e08580a2812f 0x541f08071002d))) (q (q (w 0x2e051800b0022 0x1a8400182f90e79 0x15546f640118396 0x52c07683310ee2) (w 0x40439e8a4107ee 0xb640e586d90d42 0x19da00ac1d90eda 0xf04539814f0a0e)) (q (w 0x17d402b85fb00de 0xb6408c860d0aaa 0x1bc404a81d90eda 0x2bc48f40178352) (w 0x20e407e891a8147 0x4640f38a650e8e 0x2be0ec876d05b2 0x39c18b807d01b5)))) (q (q (q (w 0x1cf4112818900a2 0x36e0e586a1061e 0x9c0358b0f00a1 0x29a035c30f0006) (w 0x22c40187210212 0x29e46f814907fe 0x56a07ec38f1235 0x230c09083370292)) (q (w 0x22c08381388213 0x48446e80a3065e 0xc3c0de80fd0aaa 0x7643b682d90232) (w 0x2f1420880148147 0x1a200ac1cb0d42 0x1b842fd80510a0a 0x47c2ac40698bea))) (q (q (w 0xc3c013806901b6 0x223c44181d90eda 0xc43f889108ca 0x193206dc8891126) (w 0x14ec29185d901b2 0x128c2fd803500b2 0x1cc42fc85f5095e 0x16f40ec876d03e2)) (q (w 0x112c2da85bf0b82 0x148201ac1e714ca 0x19a402c853b00ba 0x170401a82d11706) (w 0x221450a844b0b6a 0x29940f8873101b6 0x223c445881303ce 0x254444889108ca)))))) (q (q (q (q (q (w 0x21fc0d486f11126 0x1a401340358006 0x229444f88a71522 0x7643b6830f0006) (w 0x524299880280b3 0xd416c805900d6 0x144282801680bb 0x2bc306830f002a)) (q (w 0x3cc30680691052 0x164084805d0aaa 0x7643b6830f0006 0x39200ac03505b2) (w 0x10040b940178a02 0x22b458d8bc30bfe 0x16fc24a84af002e 0x4c42fc85fb0b82))) (q (q (w 0x229c54880930de6 0x205c45288a91136 0xb6408c8747061e 0x248202cc1d90eda) (w 0x22a02ec835014e 0x14455d810106d6 0xb6408c8747061e 0x5c05781d90eda)) (q (w 0x12542fd80f30c1a 0x17405185f90bea 0x1db416c81190066 0xd400a805903b2) (w 0x32c01340158006 0x5600a80178006 0xc005c00b004d 0x1a1416d80be806b)))) (q (q (q (w 0x1a8c1268411046e 0x16341be833104c2 0x224c07b81e50b12 0x11940e4889110fe) (w 0xc409888b111e 0x1b140d486f1061e 0x7643b687470396 0x175465e4059802a)) (q (w 0x229c54880bb1aa6 0x17618788a51152 0x4440f2832f0239 0x248448c80870fbe) (w 0x1b640d486f1061e 0x1743b682d90232 0x79c532801500b2 0x72c36281d90e8e))) (q (q (w 0x2d24492860d0006 0x6a437889211b32 0x299400a805900ba 0x1b140ec874703ce) (w 0x30ea034c0030396 0xaf40f28d53075a 0x544006406b85b2 0x25435181c703c6)) (q (w 0xe241c5806b1236 0x8d406182bd02a6 0xb6408c805d00d2 0x6a4378800300b2) (w 0x1d1c0e586d90d8a 0x79c53281d90eda 0x17443f4059802a 0x1d1c0e586c50006))))) (q (q (q (q (w 0x540f38a6503b2 0x17e4178827c80bb 0x3ec35184d1046e 0x794373858d0206) (w 0x724448889301de 0xc3c445888f08ca 0x1db43a381cb0d8a 0x1a602e801503b2)) (q (w 0x2464010833900a9 0x1b140d486f11242 0x1db40e586730db2 0x1a402e801503b2) (w 0x117a010c059006e 0x8411a806b06aa 0xc3c02c803700d2 0x540e586d90d8a))) (q (q (w 0xc003801580ba 0x52c01180ec8043 0x103c0808bc50e7a 0x19202ac0510047) (w 0x226402ccb690a02 0x1104187802100aa 0x1a8443f80150ade 0x17600181cb0db2)) (q (w 0x227a032c003000d 0xb6401b810101ae 0xc43f805d00ca 0x14ac587405d802a) (w 0x8400a844116d2 0x127c1f583cc8043 0x204c2b78473001a 0xb4414e845a80d3)))) (q (q (q (w 0xcdc52080dd05b6 0x22140598e930156 0x2f1439e805300d2 0x1b6435080150202) (w 0x25444588130396 0x1440d486f11126 0x174010c021061e 0x154220805880a7)) (q (w 0x1b64350830f0066 0x15bc02980650396 0x32c0034053802a 0x14c003c0150006) (w 0x1561a6800c80a7 0xc43f88a705b2 0x16602981cb0ce6 0x16202ac0551241))) (q (q (w 0x6e40a940218042 0xe2c08286a680bb 0x2544b58a430662 0x46430681a90de2) (w 0x1540ec876d05b2 0x19cc2b7802105b2 0x16402e801500ca 0x1c02981cb0d8a)) (q (w 0xa2c15640078036 0xb441cc401583b6 0x81418c82070043 0x944156809903b6) (w 0xc3c1e080dd0516 0x21fc445881301be 0x72c36c80070006 0x10bc5ca859680a7))))))) (q (q (q (q (q (q (w 0x8140b88cfb040e 0xa2c156809903b6 0xf0406e83950726 0x204c30680df0b9e) (w 0xc43f88911116 0x6c0ec8747111e 0x156187800701e6 0xc6412882910041)) (q (w 0x72c36c83c101ba 0x8bc14689668043 0x841c9811680b3 0x11940b183c101ba) (w 0x204c30680070b9e 0x1db43a381e51116 0x72c362805903b2 0xc43f888f01e6))) (q (q (w 0x3840b140219122 0x30ec00a80dc80b3 0x1c0e586d901be 0x15540cd8058802b) (w 0x29943a381cb0ce6 0x1db416c811903ce 0x202cc33503b2 0x2294548823503ca)) (q (w 0x29943a38817114e 0x1db416c811903ce 0xeb41c0400183b2 0x40c1778115078e) (w 0x1f7c116811b00a2 0x794035831f106a 0x19cc36c86c5061e 0x1db416c81190396)))) (q (q (q (w 0x19619b832f03b2 0x86010805500a5 0x4ec16183950fdd 0x58c05587cb0536) (w 0x11944478021066e 0x204c445888310fe 0x183400385cf0006 0x3cc0ec876d0e8e)) (q (w 0x125403084e68043 0x2a4400885f900a2 0x7643b6830f0006 0x1b646b280e705b2) (w 0x8400a80210396 0x1edc526893a8023 0x417b81e50782 0x1bc40018c3b0022))) (q (q (w 0x840e586d90352 0x113412b837e8003 0x8543b986850462 0x229454882f51bda) (w 0x19cc40b88a702aa 0x1db408c87470396 0x14044ee401183b2 0xe2c23e82c2802b)) (q (w 0x8c05881b700b2 0x1b64350840f0202 0xb6408c81cb0ce6 0xcd419881d90eda) (w 0x173c187801500a2 0x4008832f000e 0x3cc306802105b2 0xaf200ac0330006))))) (q (q (q (q (w 0x19448c8213071a 0x40088337002a 0x1834001802105b2 0x9ba000c01b01e6) (w 0x1664710806d012e 0xc3c001800116ee 0x3cc00380df0b9e 0x10840c14001802e)) (q (w 0x1fc68983d8800f 0x5610a806e8023 0x27200bc21500ad 0xb40084021813e) (w 0xa8417580bc8023 0xb0c15383c10496 0x8e0a0838d031a 0xff42da85d50ae5))) (q (q (w 0x1c41448483088a 0x1d1c53282a30f4a 0x15540ec81e70532 0x6c10c87ed10ea) (w 0x2194431887910ee 0x82019c0010006 0x860368459043e 0x841f78bad13f1)) (q (w 0x31c04d84830902 0x8605a8bb900f6 0x69c2998b0f14cd 0x1dc1cb815d0fde) (w 0x140429640519106 0x142029c60d01aa 0x8403e800d078a 0xc005803301e6)))) (q (q (q (w 0x804150806e8017 0x203c431800310ca 0x50400d800110e2 0x8643f6838d10f2) (w 0x21dc431800310ca 0x25f403940218002 0x6d42a740338316 0x34c1ae862b003a)) (q (w 0x44040828900be 0xb450380030882 0x3cc017802100f6 0x112005c0350016) (w 0xc013800101d6 0x4600584730036 0x273200ec07b1731 0x130c04d8455016e))) (q (q (w 0x13f424180070902 0x1ec005801d03de 0x10c31580fe800f 0x2dc420c85c50bca) (w 0x2d9c0298133000e 0x11cc001804b117e 0x3cc05a800b00f6 0x3acc3e040078022)) (q (w 0x3cc2208c4c803b 0x44003802d0016 0x2e0018452800f 0x26cc36283890875) (w 0x4614b81cb1486 0xcfc22d4021846a 0xa44046808901d2 0x34419683f5051a)))))) (q (q (q (q (q (w 0x67c3e488bb080a 0xe340a083bd0f4a 0x21a40ce82190fda 0x2194431880f10e2) (w 0xbe00380010006 0xd63d481d10fe1 0x960018025113d 0x27140e880f10575)) (q (w 0xf240f880670156 0x1c00188131116 0x3cc1678181005e 0x1dd46f64043804a) (w 0x23404483ed05be 0x128c06085f8808b 0x28dc179804507d6 0x22240b58a43064a))) (q (q (w 0x222c449846501ee 0x183400080031026 0x71a022c00701e6 0x28ec13983ed0526) (w 0x1b142e080f907b6 0x11340c082250012 0xbe444f844f05ce 0xbc19188a500a6)) (q (w 0x228440b887f01e6 0x1c0058003114e 0x7444014009804a 0x2e07980071b36) (w 0x8d42aa805b00ad 0x2a012c1cb0d8a 0x1740268025118e 0xe341c4838b0be6)))) (q (q (q (w 0x26cc51b89c50d8a 0x5ac0f881cb1486 0x40018053008a 0x2414b80f30c1a) (w 0x284006400b800e 0xc9403e8bb90086 0x1d94362801300ba 0xa5c00581a90396)) (q (w 0xe7a004c0070012 0x23fc70287bb03a2 0x232c45488931242 0x2400380f30006) (w 0x26541ac40098036 0xbc001803d0216 0x26004818f01e6 0x11046268b250171))) (q (q (w 0x396a005c5990a2a 0x2dc462c8483015a 0x11cc025804100a6 0xbc00c80091442) (w 0x2c003800301e6 0x1e00480f3005e 0xe344a985550029 0x1bc401181410092)) (q (w 0x21d40d487ed03fa 0x218c40788710432 0x26000800310ca 0x14cc48480231005) (w 0x2c3c27d817104e2 0x13a41a483fd03b6 0x2428080031586 0x14cc15d400b81e6))))) (q (q (q (q (w 0x1a8400580e7161e 0x24ea005c0f30396 0xb2401f87b7008e 0x223c00188a5021a) (w 0x2c4a3800711ba 0xb0a005c0f30012 0xa8c1638555002e 0x208446c87ad11be)) (q (w 0x299a006c1fd12a6 0x2214089848d02fe 0x7c457981811106 0x148c0414015800e) (w 0xc17c8439156a 0x2ad42ca87d0802f 0x661f4802b0b52 0xfc1c6819f0f81))) (q (q (w 0x74415d8b9f01e2 0x660e586a10032 0x60400480b5002e 0x3cc00581cb0d42) (w 0x1ec430587b8802f 0x1834003800d091a 0x5c16281f10e62 0x2c0c08003002a)) (q (w 0xcaa006c00701e6 0x229444789470032 0x6040e586a1001a 0xc00480b50016) (w 0x25ca004c0f3000e 0x183c23b803f03a2 0x232c454889311c2 0x4001800910f2)))) (q (q (q (w 0x2600d80f3000e 0x318445080a91135 0x7f44d48a310372 0x2e00380030012) (w 0x104c006c00702f5 0x7444968c610016 0x1c07980090006 0x31bc75987f08017)) (q (w 0x56003800310fe 0x290c00981770c11 0x5402e800d052e 0x26a44e2800b073e) (w 0xc0fe81f10cde 0x22c2005c009000e 0x22f444c88cb02ee 0x1c001800b1036))) (q (q (w 0xa840c240098012 0xa6411282a70782 0x1fb40118141071a 0x203c43888790432) (w 0x4001886510c6 0x3ab4027803a8017 0xe40168007001e 0xc406e400f8012)) (q (w 0x18c066828b0596 0xe401680070006 0x2c00780090016 0x744054400b81e6) (w 0x228444d8c6f002a 0xc2f689c5102e 0x3e003800b01e6 0x74403b81af0f81)))))))) (q (q (q (q (q (w 0xd0c105827718c2 0xa5c0fe89a9000e 0x8d41ba81e91366 0x441c4838d0716) (w 0x3402e8a430026 0x15bc000800f052e 0x26a4337860d0012 0x3cc0ec876d03fa)) (q (w 0x744368400d8016 0x72c001830b073e 0x2c079800d000e 0x14fc048801c8017) (w 0x3e0d78994801b 0x232c0628021118d 0x22f443488991106 0x2c1f283df1036))) (q (q (w 0x400180090ade 0xc087848a8013 0x2e00480f3031e 0xc1ac8995004d) (w 0x260058009031e 0x2194005c35d13b9 0x144c00480010006 0xbac5a282a48023)) (q (w 0xa9c350824b041e 0x72c0c683c10586 0x21ac3f68141071a 0x4431880f10e2) (w 0x4e00485cf000e 0x144c004813b0016 0x218a008c0f30022 0x4ec0038001014a)))) (q (q (q (w 0x3cc00885130016 0x744162400b8012 0x460798003000e 0x1ea415a81610815) (w 0x443f88141168a 0x1a8444d887f0012 0x3cc00180070396 0xdb474980348023)) (q (w 0x1a84008818101e2 0x226c43f80f30396 0xc003800b0f9a 0x410c80128023) (w 0xb0400440138022 0x14cc58740158a02 0x23c074824e802f 0x22240ff82bb029a))) (q (q (w 0xc067889108ca 0xad411340198016 0xe343ce80751c8a 0x7fc01f8b4500fa) (w 0x72c35080190ab2 0x24528816b14ca 0x440018015002e 0x6c07985010026)) (q (w 0x1c09383268027 0x10f200cc1cb0d42 0xd4200ec181000e 0x142f44021886a) (w 0x2140108075056a 0x6400e803300fa 0x1a840f88af3000e 0x6c00481810396))))) (q (q (q (q (w 0x1600980110016 0x218c4358ca300f1 0x7fa008c0070002 0x4400a8091002e) (w 0xc2f689c50016 0x3cc002800702fa 0x1c00186da8023 0x104c0e880e28027)) (q (w 0x2714048800d0a7e 0x7443d6400d8bda 0x208446c8e470792 0x271400983a7001a) (w 0x3cc00380030bda 0x2c00280110302 0xc014801e800b 0x2e00485990002))) (q (q (w 0x37dc34b832f0191 0x1fb4075838d1d66 0x2194431821919ea 0x2400380010006) (w 0x171c12c40018016 0x38840368a511686 0x2400085990a2a 0x600d80f3000a)) (q (w 0x148c2ac81690285 0xc344854d03a2 0x401b818f01e6 0x3c3e840018036) (w 0x1a84672850b0f56 0xac07a81cb0302 0x22641f183e9004e 0x445888830006)))) (q (w 0x20b40794003800e 0x80090006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h95 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,Z964,Z1752,(R Z2990 u62 62)⟩,⟨⟨(R u15 Z305 15),(R Z4051 u93 93),(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1176 u95 95),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3403⟩,⟨⟨(R u15 Z531 15),(R (R Z4130 u109 109) u121 121),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u82 Z1323 82),(R u112 Z2255 112),Z3637⟩,⟨(R u15 Z739 15),(R (R Z1470 u31 31) u61 61),(R Z2643 u119 119),Z3864⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3993,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),Z1791,(R Z3095 u59 59)⟩,⟨⟨(R Z347 u79 79),Z4071,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1200,Z2077,Z3467⟩,⟨⟨Z588,(R Z4158 u117 117),Z588,Z588⟩,Z1375,(R Z2302 u61 61),Z3718⟩,⟨Z791,Z1540,Z2682,Z3899⟩⟩,⟨⟨⟨Z158,Z4013,Z158,Z158⟩,Z1052,(R u98 Z1841 98),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,(R u98 Z2154 98),Z3540⟩,⟨(R u15 Z621 15),Z1407,(R u63 (R u15 Z2401 15) 63),Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1631 u31 31),Z2757,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),(R u34 Z1910 34),Z3321⟩,⟨⟨(R Z484 u2 2),Z4110,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1259,Z2211,Z3593⟩,⟨Z695,Z1433,(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨Z926,(R u98 (R u65 Z1692 65) 98),(R Z2881 u55 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),Z1764,(R u126 Z3010 126)⟩,⟨⟨(R u15 Z314 15),(R (R Z4055 u93 93) u109 109),(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1181 u95 95) u119 119),(R u40 Z2017 40),Z3417⟩,⟨⟨Z546,(R Z4143 u117 117),Z546,Z546⟩,(R u82 Z1331 82),(R u112 Z2261 112),Z3644⟩,⟨(R (R u15 Z748 15) u31 31),Z1501,Z2652,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3997 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z1799,Z3113⟩,⟨⟨Z382,Z4075,Z382,Z382⟩,Z1211,(R Z2112 u109 109),Z3493⟩,⟨⟨Z599,Z4163,Z599,Z599⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2355 u48 48) u62 62),Z3724⟩,⟨Z817,(R u126 Z1546 126),Z2696,Z3903⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4019,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1076,Z1860,(R u126 Z3222 126)⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1231,Z2170,Z3553⟩,⟨(R u15 Z631 15),Z1414,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3789⟩,⟨(R u82 Z902 82),Z1649,Z2795,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4037,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,(R u98 Z1936 98),Z3328⟩,⟨⟨(R u15 Z513 15),Z4116,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1288,(R (R Z2221 u111 111) u123 123),Z3601⟩,⟨Z717,Z1439,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z937,(R u98 Z1730 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z982 18),Z1769,Z3084⟩,⟨⟨(R u15 Z320 15),(R (R Z4060 u93 93) u117 117),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1187,(R u40 Z2030 40),Z3439⟩,⟨⟨(R Z559 u79 79),(R Z4147 u121 121),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1343,(R u112 Z2267 112),Z3683⟩,⟨(R u15 Z778 15),Z1508,Z2664,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,(R u40 (R u34 Z1810 34) 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4080,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1216,(R u34 Z2126 34),Z3500⟩,⟨Z613,Z1395,(R u112 Z2370 112),Z3739⟩,⟨(R u112 Z822 112),Z1619,Z2710,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4023,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),Z1875,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,Z2185,Z3574⟩,⟨Z637,Z1423,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3795⟩,⟨(R u82 Z909 82),(R (R Z1656 u95 95) u128 128),Z2870,Z3927⟩⟩,⟨⟨⟨Z244,Z4042,Z244,Z244⟩,Z1141,(R Z1955 u104 104),Z3337⟩,⟨⟨(R u15 Z519 15),Z4120,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u18 Z1297 18),Z2227,Z3614⟩,⟨Z721,Z1444,Z2604,Z3842⟩,⟨Z948,(R u98 Z1736 98),Z2932,Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u82 Z998 82),Z1779,Z3091⟩,⟨⟨Z333,Z4066,Z333,Z333⟩,Z1192,Z2067,Z3462⟩,⟨⟨(R Z564 u79 79),(R Z4153 u117 117),(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1363 u31 31) u59 59),Z2294,Z3694⟩,⟨(R u15 Z783 15),(R Z1525 u62 62),Z2678,Z3891⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R u98 Z1828 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R Z405 u104 104),(R Z4084 u109 109),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1223,(R u98 Z2145 98),Z3524⟩,⟨Z617,Z1401,(R u63 Z2394 63),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1627 u31 31),(R (R Z2724 u55 55) u61 61),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R (R Z1903 u109 109) u117 117),(R (R Z3290 u48 48) u62 62)⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,Z1248,(R Z2196 u59 59),Z3579⟩,⟨Z671,Z1427,(R Z2538 u121 121),Z3803⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1666 1) 34),(R u40 Z2875 40),Z3932⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4046,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z1984 u55 55),Z3363⟩,⟨⟨(R u15 Z525 15),(R Z4126 u109 109),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u18 Z1306 18),Z2243,Z3620⟩,⟨(R u15 Z726 15),Z1455,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z960,(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3956 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,Z1754,(R Z2991 u62 62)⟩,⟨⟨(R u15 Z308 15),(R Z4052 u93 93),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3405⟩,⟨⟨Z532,(R Z4131 u109 109),Z532,Z532⟩,(R u82 Z1325 82),(R u112 Z2256 112),Z3639⟩,⟨(R (R u15 Z745 15) u31 31),(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),Z1794,(R Z3096 u59 59)⟩,⟨⟨(R Z348 u79 79),Z4072,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1202,Z2083,Z3488⟩,⟨⟨Z590,(R (R Z4159 u117 117) u121 121),Z590,Z590⟩,Z1381,Z2329,Z3719⟩,⟨Z814,(R u126 Z1541 126),Z2690,Z3900⟩⟩,⟨⟨⟨Z159,Z4014,Z159,Z159⟩,(R (R Z1071 u93 93) u117 117),(R Z1850 u104 104),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R u1 Z421 1),Z4092,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,(R u98 Z2157 98),Z3542⟩,⟨(R u15 Z622 15),Z1411,(R u63 (R u15 Z2402 15) 63),Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),Z1643,(R Z2779 u62 62),Z3920⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4034 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),(R u34 Z1911 34),Z3323⟩,⟨⟨Z497,(R Z4111 u121 121),Z497,Z497⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨Z706,Z1436,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z934,(R u98 (R u65 Z1694 65) 98),Z2898,(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z972 18),Z1765,(R Z3015 u121 121)⟩,⟨⟨(R u15 Z315 15),(R Z4057 u93 93),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1182,(R u40 Z2018 40),Z3418⟩,⟨⟨Z548,(R Z4144 u117 117),Z548,Z548⟩,(R u82 Z1332 82),(R u112 Z2262 112),Z3651⟩,⟨(R (R u15 Z749 15) u31 31),Z1502,Z2653,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3998 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R u40 (R u34 Z1800 34) 40),Z3117⟩,⟨⟨Z384,(R Z4076 u121 121),Z384,Z384⟩,Z1212,(R (R Z2115 u109 109) u121 121),Z3495⟩,⟨⟨Z608,(R Z4165 u121 121),Z608,Z608⟩,(R (R Z1392 u95 95) u123 123),(R u126 (R u112 Z2367 112) 126),Z3735⟩,⟨(R u112 Z818 112),Z1606,Z2697,Z3905⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4020,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),Z1866,(R u126 Z3223 126)⟩,⟨⟨Z429,Z4096,Z429,Z429⟩,Z1234,Z2172,Z3559⟩,⟨(R u15 Z632 15),Z1416,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3791⟩,⟨(R u82 Z903 82),(R Z1653 u95 95),(R u126 Z2799 126),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1130,(R u98 Z1937 98),Z3331⟩,⟨⟨Z516,Z4117,Z516,Z516⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨Z718,Z1440,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨Z938,(R u98 Z1731 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3985 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),Z1770,Z3086⟩,⟨⟨Z323,(R Z4061 u93 93),Z323,Z323⟩,Z1189,(R (R u40 Z2032 40) u48 48),Z3452⟩,⟨⟨(R Z560 u79 79),(R Z4148 u121 121),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1344,(R u112 Z2268 112),Z3684⟩,⟨(R u15 Z779 15),Z1512,Z2665,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4006,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R u40 (R u34 Z1811 34) 40),(R Z3121 u123 123)⟩,⟨⟨(R Z402 u104 104),Z4081,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1217,(R u34 Z2132 34),Z3505⟩,⟨Z614,Z1397,(R u126 (R u112 Z2371 112) 126),Z3741⟩,⟨(R u112 Z823 112),Z1621,Z2719,Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4024 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1088 18),Z1877,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,(R Z2191 u59 59),Z3575⟩,⟨Z638,Z1424,Z2488,Z3799⟩,⟨(R u82 Z910 82),(R (R Z1657 u95 95) u128 128),(R u40 Z2871 40),Z3928⟩⟩,⟨⟨⟨Z249,Z4043,Z249,Z249⟩,(R (R Z1151 u31 31) u55 55),Z1958,Z3339⟩,⟨⟨Z521,(R Z4121 u121 121),Z521,Z521⟩,(R u18 Z1299 18),Z2231,Z3616⟩,⟨Z722,Z1446,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z950,(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3990,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),Z1780,(R Z3092 u59 59)⟩,⟨⟨Z336,Z4067,Z336,Z336⟩,Z1196,Z2070,Z3463⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3697⟩,⟨(R u15 Z785 15),(R Z1526 u62 62),Z2679,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,(R u98 Z1829 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,Z1224,(R u98 Z2148 98),Z3536⟩,⟨Z618,Z1402,(R u63 Z2396 63),Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1628 u31 31),(R (R Z2726 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4029 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R (R Z1904 u109 109) u117 117),Z3317⟩,⟨⟨Z460,Z4107,Z460,Z460⟩,Z1251,Z2198,Z3582⟩,⟨Z691,Z1429,(R (R Z2539 u117 117) u121 121),Z3806⟩,⟨Z917,(R u34 (R u1 Z1668 1) 34),(R u40 Z2876 40),Z3933⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4047 u121 121),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z1997,Z3366⟩,⟨⟨Z528,(R Z4127 u109 109),Z528,Z528⟩,(R u82 Z1316 82),(R u112 Z2250 112),Z3632⟩,⟨(R u15 Z729 15),Z1464,Z2630,Z3858⟩,⟨Z961,(R u98 (R Z1745 u66 66) 98),Z2965,(R Z3951 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,Z1755,(R u126 Z3003 126)⟩,⟨⟨(R u15 Z309 15),(R Z4053 u93 93),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),Z3408⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,(R u82 Z1328 82),Z2257,Z3641⟩,⟨(R u15 Z746 15),(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3995,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),Z1795,Z3111⟩,⟨⟨(R u40 Z366 40),Z4073,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1205,Z2086,Z3489⟩,⟨⟨Z594,(R Z4160 u117 117),Z594,Z594⟩,(R Z1388 u95 95),Z2336,Z3721⟩,⟨Z815,(R u126 Z1542 126),Z2691,Z3901⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R (R Z1074 u93 93) u117 117),Z1852,(R u126 Z3220 126)⟩,⟨⟨(R u1 Z423 1),(R Z4093 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1229,(R u98 Z2158 98),Z3543⟩,⟨Z628,Z1412,(R u112 Z2474 112),Z3786⟩,⟨(R u82 (R u65 Z866 65) 82),Z1644,(R u126 Z2793 126),Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4035,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u40 (R u34 Z1917 34) 40),Z3325⟩,⟨⟨(R Z510 u66 66),Z4112,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1264,(R Z2218 u111 111),Z3595⟩,⟨Z715,Z1437,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z935,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1766,Z3071⟩,⟨⟨(R u15 Z317 15),(R Z4058 u93 93),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1184,(R u40 Z2021 40),Z3432⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,Z1337,Z2265,Z3668⟩,⟨(R (R u15 Z750 15) u31 31),Z1503,Z2654,Z3882⟩⟩,⟨⟨⟨Z113,Z4003,Z113,Z113⟩,Z1026,(R u34 Z1801 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z387,Z4077,Z387,Z387⟩,Z1213,(R u34 Z2122 34),Z3496⟩,⟨Z611,(R (R Z1393 u95 95) u123 123),(R u112 Z2368 112),Z3737⟩,⟨(R u112 Z819 112),Z1617,Z2699,Z3906⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4021,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),Z1867,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4097 u121 121),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2174,Z3560⟩,⟨(R u15 Z633 15),Z1420,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3792⟩,⟨(R u82 Z906 82),(R (R Z1654 u95 95) u128 128),(R Z2802 u117 117),Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1132,(R u98 Z1948 98),Z3333⟩,⟨⟨(R u15 Z517 15),Z4118,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1293 18),Z2223,Z3603⟩,⟨Z719,Z1441,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z940,(R u98 Z1732 98),(R (R Z2911 u104 104) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3986 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z985 18),Z1777,Z3087⟩,⟨⟨Z329,(R (R Z4062 u93 93) u121 121),Z329,Z329⟩,Z1190,Z2064,Z3456⟩,⟨⟨(R Z561 u79 79),Z4149,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1349,Z2269,Z3686⟩,⟨(R u15 Z780 15),Z1514,Z2671,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4007 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u40 (R u34 Z1812 34) 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z403 u104 104),Z4082,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1218,(R u34 Z2134 34),Z3517⟩,⟨Z615,Z1399,(R u126 Z2374 126),Z3742⟩,⟨(R Z824 u79 79),Z1624,(R (R Z2721 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),Z1882,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1245,(R Z2193 u59 59),Z3577⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1425,Z2499,Z3800⟩,⟨(R u82 Z912 82),Z1659,Z2872,Z3929⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z1959 40),Z3341⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,(R u18 Z1303 18),Z2233,Z3618⟩,⟨Z723,Z1452,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z951,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),Z1789,(R Z3093 u59 59)⟩,⟨⟨Z342,Z4068,Z342,Z342⟩,Z1197,Z2074,Z3464⟩,⟨⟨Z586,(R Z4155 u121 121),Z586,Z586⟩,(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3703⟩,⟨Z788,Z1538,Z2680,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,(R u98 Z1839 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R u98 Z2151 98),Z3538⟩,⟨(R u15 Z619 15),Z1404,(R u63 (R u15 Z2398 15) 63),Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1629 u31 31),Z2753,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z1905,Z3318⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,Z1254,Z2200,Z3589⟩,⟨Z693,Z1430,Z2541,Z3810⟩,⟨Z922,(R u34 (R u1 Z1669 1) 34),Z2877,Z3934⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,Z1158,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3385⟩,⟨⟨(R u15 Z529 15),(R (R Z4128 u109 109) u117 117),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1319 82),Z2252,Z3633⟩,⟨(R u15 Z735 15),(R Z1468 u31 31),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨Z962,Z1746,Z2968,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1763,(R u126 Z3004 126)⟩,⟨⟨Z310,(R Z4054 u93 93),Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u40 Z2014 40),Z3412⟩,⟨⟨Z542,Z4142,Z542,Z542⟩,(R u82 Z1329 82),Z2259,Z3642⟩,⟨(R (R u15 Z747 15) u31 31),Z1500,Z2647,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),Z1796,Z3112⟩,⟨⟨Z374,(R Z4074 u117 117),Z374,Z374⟩,Z1210,(R (R Z2111 u109 109) u121 121),Z3491⟩,⟨⟨Z598,(R Z4162 u121 121),Z598,Z598⟩,(R (R Z1389 u95 95) u123 123),Z2338,Z3722⟩,⟨(R u112 Z816 112),(R u126 Z1545 126),Z2693,(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z187,(R Z4018 u93 93),Z187,Z187⟩,(R (R Z1075 u93 93) u117 117),Z1854,(R u126 Z3221 126)⟩,⟨⟨(R u1 Z424 1),(R Z4094 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1230,(R u98 Z2161 98),Z3546⟩,⟨(R u15 Z630 15),Z1413,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),Z1646,(R u126 Z2794 126),Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1120 82),(R u34 Z1922 34),Z3327⟩,⟨⟨Z512,(R Z4114 u109 109),Z512,Z512⟩,(R (R Z1286 u93 93) u121 121),(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z716,Z1438,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z936,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1768,Z3082⟩,⟨⟨(R u15 Z318 15),(R Z4059 u93 93),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1185,(R u40 Z2027 40),Z3434⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1341,(R u112 Z2266 112),Z3670⟩,⟨Z777,Z1506,Z2656,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,Z1215,(R u34 Z2125 34),Z3498⟩,⟨Z612,Z1394,(R u126 (R u112 Z2369 112) 126),Z3738⟩,⟨(R u112 Z821 112),Z1618,Z2707,Z3907⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,(R u18 Z1083 18),Z1872,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z440 65),(R Z4098 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,Z2179,Z3572⟩,⟨(R u15 Z634 15),Z1421,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3794⟩,⟨(R u82 Z907 82),(R (R Z1655 u95 95) u128 128),Z2859,Z3926⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4040 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1135,(R u98 Z1950 98),Z3335⟩,⟨⟨(R u15 Z518 15),(R Z4119 u117 117),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1296 18),Z2226,Z3613⟩,⟨Z720,Z1442,Z2594,Z3840⟩,⟨Z941,(R u98 Z1735 98),Z2922,(R Z3945 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3987,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z997 82),Z1778,Z3089⟩,⟨⟨Z330,(R Z4063 u93 93),Z330,Z330⟩,Z1191,Z2065,Z3460⟩,⟨⟨(R Z563 u79 79),Z4150,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1355,Z2273,Z3690⟩,⟨(R u15 Z782 15),(R Z1522 u62 62),Z2673,Z3890⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4008 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u98 Z1827 98),(R Z3123 u128 128)⟩,⟨⟨(R Z404 u104 104),(R Z4083 u109 109),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1222,(R u34 Z2137 34),Z3521⟩,⟨Z616,Z1400,(R u126 Z2375 126),Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),Z1625,(R (R Z2722 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),(R Z1901 u117 117),(R u63 Z3273 63)⟩,⟨⟨(R u65 Z452 65),(R Z4104 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,(R Z2195 u59 59),Z3578⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1426,Z2511,Z3801⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1663 1) 34),(R u40 Z2873 40),(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z275,(R Z4045 u117 117),Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),Z1971,Z3343⟩,⟨⟨(R u15 Z524 15),(R Z4125 u109 109),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1305 18),Z2239,Z3619⟩,⟨(R u15 Z725 15),Z1453,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z952,(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1008 82),Z1790,(R Z3094 u59 59)⟩,⟨⟨Z345,(R Z4069 u109 109),Z345,Z345⟩,Z1199,Z2076,Z3465⟩,⟨⟨Z587,Z4156,Z587,Z587⟩,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3716⟩,⟨Z789,(R u126 Z1539 126),Z2681,Z3898⟩⟩,⟨⟨⟨Z146,(R Z4012 u121 121),Z146,Z146⟩,Z1048,(R u98 Z1840 98),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,(R u98 Z2152 98),Z3539⟩,⟨(R u15 Z620 15),Z1406,(R u63 Z2399 63),Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1630 u31 31),Z2756,Z3916⟩⟩,⟨⟨⟨Z218,(R Z4031 u121 121),Z218,Z218⟩,(R u82 Z1113 82),(R u40 (R u34 Z1906 34) 40),Z3319⟩,⟨⟨Z472,(R Z4109 u117 117),Z472,Z472⟩,Z1256,Z2205,Z3591⟩,⟨Z694,Z1432,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z924,(R u98 (R u65 Z1689 65) 98),(R u40 Z2879 40),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4050 u93 93),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1161,(R (R Z2006 u104 104) u111 111),Z3395⟩,⟨⟨(R u15 Z530 15),(R Z4129 u109 109),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u82 Z1322 82),(R u112 Z2254 112),Z3635⟩,⟨(R u15 Z737 15),(R (R Z1469 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z963,Z1751,Z2969,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
