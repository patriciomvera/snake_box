import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 532539) (lf 1612345848116297766) (lf 119857237147676)) (node (lf 12013707411) (lf 113813212455051) (lf 1657386792527724592) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 102158438002440724053245970) (lf 139104060407996) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 8191345281055680184474) (lf 3359079) (lf 62125695672337))) (node (node (lf 11208417415) (lf 1630403) (lf 136904835915945) (lf 827422)) (node (lf 100615582834835) (lf 15906513101) (lf 133605898215603) (lf 138553498501216)) (node (lf 8486285992611741450374) (lf 14832836821) (lf 3473695) (lf 8486285992611741450374)) (node (lf 3825639475) (lf 123709890978005) (lf 3359091) (lf 3825639475))) (node (node (lf 13624270987) (lf 56630151028807) (lf 1941613) (lf 16644333688)) (node (lf 50031738724379) (lf 1712209) (lf 139104664576181) (lf 50031738724379)) (node (lf 1400875) (lf 122609976533143) (lf 3195205) (lf 1400875)) (node (lf 101717107859607) (lf 1843297) (lf 3391869) (lf 101717107859607))) (node (node (lf 43433863553039) (lf 99135754527527676485877768) (lf 8855504637150434525356) (lf 15704342586)) (node (lf 1288046537603203086) (lf 132505178579089) (lf 136905574121656) (lf 1288046537603203086)) (node (lf 15906349229) (lf 123709622509769) (lf 3424599) (lf 15906349229)) (node (lf 136902151184567) (lf 106994141370980030466244642) (lf 136349106503696) (lf 136902151184567)))) (node (node (node (lf 1597575) (lf 483359) (lf 1071984270166999206) (lf 286750)) (node (lf 12013756563) (lf 129207314800843) (lf 132507057660081) (lf 136353804124246)) (node (lf 1482921) (lf 133605361377491) (lf 3162371) (lf 1482921)) (node (lf 97318524526737) (lf 999919527894007962) (lf 3506535) (lf 97318524526737))) (node (node (lf 110512261243017) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 16107044894)) (node (lf 118209782145159) (lf 1695823) (lf 1099011914909499570) (lf 133057014022256)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3227941) (lf 3825541159)) (node (lf 12685058227) (lf 139103322218709) (lf 3309941) (lf 12685058227))) (node (node (lf 7453250302387237781643) (lf 56630151012359) (lf 68727060930605) (lf 15369355310)) (node (lf 119857237680274) (lf 62127843434513) (lf 9150688575524852891828) (lf 119857237680274)) (node (lf 96218878664843) (lf 999917878962077846) (lf 3375433) (lf 96218878664843)) (node (lf 828762948696850582) (lf 193520556769360) (lf 3506557) (lf 828762948696850582))) (node (node (lf 113811198713999) (lf 13490512009) (lf 16175194343) (lf 16912449594)) (node (lf 15101075613) (lf 8855378520966094717072) (lf 68727329366077) (lf 15101075613)) (node (lf 97318524510351) (lf 136904298930389) (lf 3391835) (lf 97318524510351)) (node (lf 33539064487979) (lf 8929278099347788546210) (lf 10201022488) (lf 33539064487979)))) (node (node (node (lf 1335443) (lf 106115557171377) (lf 1908841) (lf 475166)) (node (lf 29139004497941) (lf 8634004080183119200394) (lf 1085498367650955440) (lf 133055537627226)) (node (lf 1026919682631073954) (lf 8929188018558074372242) (lf 3482023) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 53332555816989) (lf 3457387) (lf 132504104607919))) (node (node (lf 5033287691) (lf 1745097) (lf 1630361895557480490) (lf 11678277678)) (node (lf 10330573028832560988180) (lf 114912858300615) (lf 68727597867123) (lf 10330573028832560988180)) (node (lf 11879653543) (lf 12617969311018801217558) (lf 3309863) (lf 11879653543)) (node (lf 16443187381) (lf 9298154428528259072156) (lf 3424633) (lf 16443187381))) (node (node (lf 42334217707533) (lf 127008023060679) (lf 139104396091627) (lf 1597498)) (node (lf 10478164998020038606868) (lf 123709085573325) (lf 1693419988130267224) (lf 10478164998020038606868)) (node (lf 1417261) (lf 53332287348761) (lf 3359055) (lf 1417261)) (node (lf 66524279119897) (lf 15101321425) (lf 10939924496) (lf 66524279119897))) (node (node (lf 1187857) (lf 14564270217) (lf 16040943823) (lf 15705071722)) (node (lf 123155772539024) (lf 1728595) (lf 1711436585662906428) (lf 123155772539024)) (node (lf 131403384971407) (lf 8265118743802991411352) (lf 3375457) (lf 131403384971407)) (node (lf 68723570810909) (lf 958565) (lf 123155503644696) (lf 68723570810909)))) (node (node (node (lf 4765048839) (lf 106115490054320) (lf 66528037642313) (lf 13825064990)) (node (lf 17044108140563) (lf 14027432139) (lf 1666395641519816754) (lf 128657893703776)) (node (lf 127005875314855) (lf 14564368595) (lf 3293461) (lf 127005875314855)) (node (lf 133602945179827) (lf 68725987057749) (lf 3441009) (lf 133602945179827))) (node (node (lf 11476770955) (lf 1876181) (lf 1071986469458690218) (lf 14631067738)) (node (lf 14563877015) (lf 8191291231262545068174) (lf 112434676543674628493180980) (lf 14563877015)) (node (lf 15637815465) (lf 122610110881943) (lf 3211577) (lf 15637815465)) (node (lf 1499191) (lf 14967070935) (lf 3539321) (lf 1499191))) (node (node (lf 1171471) (lf 8486430125394151096454) (lf 139104396091565) (lf 15033172026)) (node (lf 14832345237) (lf 132506252353743) (lf 136905641238745) (lf 14832345237)) (node (lf 15906218155) (lf 66526963769369) (lf 3490127) (lf 15906218155)) (node (lf 101717107974297) (lf 1013431976714764496) (lf 117657408552976) (lf 101717107974297))) (node (node (lf 14026940559) (lf 58829979623499) (lf 8855513644349823500462) (lf 128656685744206)) (node (lf 1368227) (lf 63228026216531) (lf 139104664395965) (lf 1368227)) (node (lf 1071953480082866318) (lf 1558296054712582170) (lf 3490145) (lf 1071953480082866318)) (node (lf 106115557073053) (lf 2007269) (lf 10940022812) (lf 106115557073053))))) (node (node (node (node (lf 1138823) (lf 532511) (lf 1612345848116068390) (lf 123155772080156)) (node (lf 10403111059) (lf 129207314784459) (lf 1657386792259289136) (lf 128657222615126)) (node (lf 1417379) (lf 120410953392339) (lf 1139544861982818492) (lf 1417379)) (node (lf 62125695639569) (lf 999920078253867162) (lf 3408231) (lf 62125695639569))) (node (node (lf 13355901063) (lf 1663171) (lf 136905372803241) (lf 1875998)) (node (lf 100615582834823) (lf 15906611405) (lf 134156727894226) (lf 16108003440)) (node (lf 8486322021408760414342) (lf 16443449557) (lf 3522847) (lf 8486322021408760414342)) (node (lf 4094074931) (lf 123709890977997) (lf 3391859) (lf 4094074931))) (node (node (lf 11476885643) (lf 56630687899719) (lf 68727060930667) (lf 16912769148)) (node (lf 120407060603027) (lf 44535523123217) (lf 139104933028053) (lf 120407060603027)) (node (lf 58827026571307) (lf 999917878962176198) (lf 3227973) (lf 58827026571307)) (node (lf 100617327796375) (lf 1585320401323098192) (lf 3416479) (lf 100617327796375))) (node (node (lf 43433863667727) (lf 14027399367) (lf 9298226494919463764140) (lf 16107044922)) (node (lf 12953297049) (lf 132506252353737) (lf 136905573990584) (lf 12953297049)) (node (lf 8707709976289488486540) (lf 136904298930391) (lf 3473751) (lf 8707709976289488486540)) (node (lf 136901614297257) (lf 133606435250403) (lf 138548129792016) (lf 136901614297257)))) (node (node (node (lf 1204363) (lf 450591) (lf 1044962122311188646) (lf 1335326)) (node (lf 14161240211) (lf 129206509461643) (lf 132506789224625) (lf 138552827412566)) (node (lf 1482925) (lf 120410953375891) (lf 3187075) (lf 1482925)) (node (lf 132503030849709) (lf 1810525) (lf 3539303) (lf 132503030849709))) (node (node (lf 900812294115631238) (lf 1679555) (lf 9150666052578913616040) (lf 16241279006)) (node (lf 963853893275631750) (lf 1504246261309063238) (lf 1099011914909499570) (lf 136355548954736)) (node (lf 2751782921) (lf 1761367) (lf 3309861) (lf 2751782921)) (node (lf 12148170901) (lf 123709890928797) (lf 3252619) (lf 12148170901))) (node (node (lf 15944059559947) (lf 56630687883271) (lf 62129722466349) (lf 12214288438)) (node (lf 119857237680266) (lf 62127843418129) (lf 9298262528114529304756) (lf 119857237680266)) (node (lf 129204361732267) (lf 999917328870719638) (lf 3162443) (lf 129204361732267)) (node (lf 101167352037526) (lf 1585320401323098192) (lf 3539325) (lf 101167352037526))) (node (node (lf 113811198697611) (lf 14564335817) (lf 16175194319) (lf 14631329882)) (node (lf 12953264273) (lf 8855446076609906966672) (lf 68727329235005) (lf 12953264273)) (node (lf 97318524477583) (lf 136903762026649) (lf 3473755) (lf 97318524477583)) (node (lf 11584825526706189451290) (lf 827491) (lf 13087473688) (lf 11584825526706189451290)))) (node (node (node (lf 1597587) (lf 12953559225) (lf 66528037642343) (lf 12885426206)) (node (lf 10182981059645553156114) (lf 7315497035) (lf 1990771) (lf 136354072559706)) (node (lf 1368103) (lf 8929206032956583854226) (lf 3514795) (lf 1368103)) (node (lf 132504104607889) (lf 51133398294557) (lf 3244397) (lf 132504104607889))) (node (node (lf 5033517067) (lf 1876169) (lf 130307900334251) (lf 475171)) (node (lf 10330573028832560988168) (lf 114912858267791) (lf 66528306159701) (lf 10330573028832560988168)) (node (lf 11342766217) (lf 1540279456911376406) (lf 3162411) (lf 11342766217)) (node (lf 16443220149) (lf 15101321435) (lf 3449251) (lf 16443220149))) (node (node (lf 95117487743115) (lf 127008023109831) (lf 132507057873101) (lf 13825065018)) (node (lf 10478164998020038606860) (lf 132505178595533) (lf 1693419988130267192) (lf 10478164998020038606860)) (node (lf 11879686315) (lf 48934106505241) (lf 3408207) (lf 11879686315)) (node (lf 66524279021593) (lf 15101305049) (lf 9664151568) (lf 66524279021593))) (node (node (lf 26939175854093) (lf 15638012041) (lf 16040943791) (lf 16107724912)) (node (lf 319523) (lf 50033618231379) (lf 1711436585126035516) (lf 319523)) (node (lf 131403384938639) (lf 1794139) (lf 3408225) (lf 131403384938639)) (node (lf 68723570745373) (lf 1876195) (lf 15369175064) (lf 68723570745373)))) (node (node (node (lf 10134610055) (lf 614467) (lf 66528037642281) (lf 14362001438)) (node (lf 47830433718291) (lf 14832738507) (lf 1666395641519685682) (lf 131956428636256)) (node (lf 100617059360903) (lf 14832804051) (lf 3522841) (lf 100617059360903)) (node (lf 133602945163411) (lf 68725987057741) (lf 3457393) (lf 133602945163411))) (node (node (lf 13624254603) (lf 1026937276964864194) (lf 8781713157805590528170) (lf 15033720928)) (node (lf 7969822186296669536392) (lf 8781587041621250719886) (lf 139104933028083) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 119311441649815) (lf 3522875) (lf 15637881001)) (node (lf 30239992635415) (lf 14967070927) (lf 3187075) (lf 30239992635415))) (node (node (lf 43431850270727) (lf 5973286983) (lf 132507057627309) (lf 827450)) (node (lf 14832607389) (lf 132505178595473) (lf 136905641238713) (lf 14832607389)) (node (lf 12685025453) (lf 66526426767385) (lf 3162451) (lf 12685025453)) (node (lf 136901614297269) (lf 1859683) (lf 15369109520) (lf 136901614297269))) (node (node (lf 7674638247921714299016) (lf 58829979639883) (lf 1974385) (lf 131955220676686)) (node (lf 1400995) (lf 50033618214931) (lf 139104597410012) (lf 1400995)) (node (lf 1071953480082833550) (lf 1558295504352788506) (lf 3514795) (lf 1071953480082833550)) (node (lf 139101174472877) (lf 1892455) (lf 10469457948) (lf 139101174472877))))) (node (node (node (node (lf 1204359) (lf 483383) (lf 1612345298024710182) (lf 136349911810076)) (node (lf 12013723795) (lf 120410282221707) (lf 132507192074449) (lf 131955757547606)) (node (lf 1482915) (lf 133605092925651) (lf 1958111) (lf 1482915)) (node (lf 91880723694654925561987088) (lf 999920078253801626) (lf 3424615) (lf 91880723694654925561987088))) (node (node (lf 22541666230281) (lf 1728707) (lf 9150666052579048063144) (lf 15435874334)) (node (lf 118209782161559) (lf 15906480269) (lf 134156727894194) (lf 16644874360)) (node (lf 1384489) (lf 16443482325) (lf 3178789) (lf 1384489)) (node (lf 7852204085) (lf 139103322218715) (lf 3424627) (lf 7852204085))) (node (node (lf 13624369291) (lf 56630687948871) (lf 62129722712109) (lf 11677417518)) (node (lf 120407060603019) (lf 62128917192783) (lf 139104933028021) (lf 120407060603019)) (node (lf 58827026554891) (lf 999917878962176150) (lf 3293509) (lf 58827026554891)) (node (lf 101167352135846) (lf 193520556802136) (lf 3441021) (lf 101167352135846))) (node (node (lf 96216999387275) (lf 14564270279) (lf 9298240007367613317292) (lf 16241279034)) (node (lf 12953297041) (lf 123709085524113) (lf 136904768684216) (lf 12953297041)) (node (lf 1433647) (lf 136903762043081) (lf 3490135) (lf 1433647)) (node (lf 136901614297241) (lf 8634112179769926238370) (lf 10200793112) (lf 136901614297241)))) (node (node (node (lf 1335435) (lf 385055) (lf 1071984270166769830) (lf 11677319198)) (node (lf 14161436819) (lf 129207314768011) (lf 1085498367919587504) (lf 123159932829786)) (node (lf 1876141) (lf 133605361344659) (lf 3293443) (lf 1876141)) (node (lf 106114751783081) (lf 53332555817037) (lf 3359083) (lf 106114751783081))) (node (node (lf 900812294652502150) (lf 1745091) (lf 1630362445917470794) (lf 16643981342)) (node (lf 1253401) (lf 1504246261309063182) (lf 133605831098546) (lf 138554572243056)) (node (lf 3825606697) (lf 1540279456911474758) (lf 3326245) (lf 3825606697)) (node (lf 16443154611) (lf 139103322218701) (lf 3375481) (lf 16443154611))) (node (node (lf 24740957921293) (lf 118211393167559) (lf 110016382146554406048989228) (lf 12885426234)) (node (lf 1286173) (lf 62127843385361) (lf 9298276040562678857908) (lf 1286173)) (node (lf 129204361715851) (lf 1777753) (lf 3244363) (lf 129204361715851)) (node (lf 100617260679318) (lf 15101321437) (lf 3383707) (lf 100617260679318))) (node (node (lf 113811198697607) (lf 15638077641) (lf 16175194287) (lf 15033983072)) (node (lf 15101075609) (lf 8855446076609906933904) (lf 1711436585663037532) (lf 15101075609)) (node (lf 131403519221927) (lf 136904298930377) (lf 3539291) (lf 131403519221927)) (node (lf 1548349) (lf 860261) (lf 117657945423896) (lf 1548349)))) (node (node (node (lf 873787397950750854) (lf 12953559217) (lf 66527500755017) (lf 548894)) (node (lf 954862087519248530) (lf 7315628109) (lf 64329148555347) (lf 138553095848026)) (node (lf 88858040197222780681601030) (lf 5973385299) (lf 3547567) (lf 88858040197222780681601030)) (node (lf 1466419) (lf 51133398229021) (lf 3375473) (lf 1466419))) (node (node (lf 9597722763) (lf 1745101) (lf 129207851638955) (lf 1335354)) (node (lf 10268893333) (lf 122609573945487) (lf 68727597867093) (lf 10268893333)) (node (lf 15637749927) (lf 1540278906820018198) (lf 3309867) (lf 15637749927)) (node (lf 16443154581) (lf 15101321431) (lf 3473785) (lf 16443154581))) (node (node (lf 112711552835723) (lf 127008023044231) (lf 132507057873069) (lf 14362001466)) (node (lf 10478164998020038557708) (lf 123709085573321) (lf 1693419988130136120) (lf 10478164998020038557708)) (node (lf 12684992683) (lf 66526426882073) (lf 3440975) (lf 12684992683)) (node (lf 94298575369917379513745432) (lf 15101305041) (lf 13087408144) (lf 94298575369917379513745432))) (node (node (lf 44533509398541) (lf 1663051) (lf 16040911023) (lf 16644595832)) (node (lf 352291) (lf 63227757764691) (lf 139104664527069) (lf 352291)) (node (lf 792729753094504590) (lf 1558296054712647754) (lf 3440993) (lf 792729753094504590)) (node (lf 106115557138589) (lf 1908965) (lf 136349643374616) (lf 106115557138589)))) (node (node (node (lf 11208351879) (lf 680003) (lf 136905372803303) (lf 14630469662)) (node (lf 47830836387863) (lf 15906480331) (lf 1666395090623021106) (lf 133055940280416)) (node (lf 127005875364007) (lf 16443416787) (lf 3522845) (lf 127005875364007)) (node (lf 1089970077883973778) (lf 68725987057693) (lf 3482023) (lf 1089970077883973778))) (node (node (lf 10403045515) (lf 1630279) (lf 1071986469458493610) (lf 15704809578)) (node (lf 1269787) (lf 8781650092566125265038) (lf 136905641320661) (lf 1269787)) (node (lf 15637749897) (lf 122609976631447) (lf 3547567) (lf 15637749897)) (node (lf 101717107957927) (lf 14967038159) (lf 3219847) (lf 101717107957927))) (node (node (lf 25840603766799) (lf 4899528713) (lf 139104127393965) (lf 1876026)) (node (lf 8117414155484147122316) (lf 132506252353741) (lf 136904835801273) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 123709622509781) (lf 3359063) (lf 15906250925)) (node (lf 106115288719529) (lf 63229100089443) (lf 131951059927056) (lf 106115288719529))) (node (node (lf 1204243) (lf 50033081278475) (lf 1657386792527921232) (lf 138552290541646)) (node (lf 1466531) (lf 63227757748243) (lf 139104597409980) (lf 1466531)) (node (lf 1071952929991475342) (lf 121510733439131) (lf 3539297) (lf 1071952929991475342)) (node (lf 139101174472861) (lf 57731273482311) (lf 13087506460) (lf 139101174472861))))) (node (node (node (node (lf 1335431) (lf 483375) (lf 128108608413863) (lf 138548935098396)) (node (lf 14161207443) (lf 129206375243915) (lf 132507057856721) (lf 133055269191766)) (node (lf 1417385) (lf 133604958691475) (lf 1949918) (lf 1417385)) (node (lf 106114751783085) (lf 990912328639266970) (lf 3457383) (lf 106114751783085))) (node (node (lf 40133852274697) (lf 1859779) (lf 8855486620552901755048) (lf 15704342558)) (node (lf 118209782145171) (lf 8707854109071898132620) (lf 134156727763122) (lf 136355146301546)) (node (lf 3288670247) (lf 16443416725) (lf 3195173) (lf 3288670247)) (node (lf 12416622771) (lf 139103053766861) (lf 3473779) (lf 12416622771))) (node (node (lf 13624500363) (lf 47834057990151) (lf 68727060930637) (lf 13087653934)) (node (lf 85772310036618) (lf 53331750412305) (lf 136905641074869) (lf 85772310036618)) (node (lf 90067113590792198824411146) (lf 972895731106496662) (lf 3342661) (lf 90067113590792198824411146)) (node (lf 101167352135830) (lf 193520556802128) (lf 3473789) (lf 101167352135830))) (node (node (lf 96216999387271) (lf 15638012103) (lf 16175194347) (lf 16643981370)) (node (lf 15100780689) (lf 132506252353681) (lf 2072701) (lf 15100780689)) (node (lf 97318524510375) (lf 136903762043033) (lf 3359067) (lf 97318524510375)) (node (lf 136902151184565) (lf 8929260084949279064226) (lf 10939990040) (lf 136902151184565)))) (node (node (node (lf 1597579) (lf 1581121) (lf 1071983720075411622) (lf 12214255646)) (node (lf 15944596496403) (lf 8043708269824413548682) (lf 1085498367919390896) (lf 15369715802)) (node (lf 1876149) (lf 8043744303020015894674) (lf 3350935) (lf 1876149)) (node (lf 106114751783057) (lf 68725987057755) (lf 3391851) (lf 106114751783057))) (node (node (lf 1138699) (lf 1679561) (lf 1630362445917470762) (lf 16912449566)) (node (lf 31337759301653) (lf 1504246261309030414) (lf 2007157) (lf 138555109113976)) (node (lf 7046897705) (lf 1540279456911474710) (lf 3211559) (lf 7046897705)) (node (lf 12685090997) (lf 9298167940976811344076) (lf 3408249) (lf 12685090997))) (node (node (lf 42333143965709) (lf 113812943986823) (lf 110016824868412175078228012) (lf 548922)) (node (lf 10478020865789331144716) (lf 62128917192721) (lf 2039929) (lf 10478020865789331144716)) (node (lf 1053936882281627786) (lf 66526963769431) (lf 3490125) (lf 1053936882281627786)) (node (lf 1515577) (lf 15101321433) (lf 9663922192) (lf 1515577))) (node (node (lf 927820697673220230) (lf 15638143177) (lf 16040943847) (lf 1876163)) (node (lf 15101075601) (lf 8855446076609772716176) (lf 1711436585663037500) (lf 15101075601)) (node (lf 131403384971431) (lf 136904298930329) (lf 3318163) (lf 131403384971431)) (node (lf 68723570860061) (lf 893029) (lf 119856968712216) (lf 68723570860061)))) (node (node (node (lf 4764852231) (lf 12953526449) (lf 66527500754985) (lf 1597470)) (node (lf 1237015) (lf 100344827939109294114947084) (lf 1666395641519816786) (lf 126458870415456)) (node (lf 100617059377319) (lf 5704933397) (lf 3383707) (lf 100617059377319)) (node (lf 100617462112403) (lf 68725718605853) (lf 3408241) (lf 100617462112403))) (node (node (lf 10403029131) (lf 1876173) (lf 1071986469458690250) (lf 1597603)) (node (lf 10268893321) (lf 8781650092566125297862) (lf 68727597867061) (lf 10268893321)) (node (lf 12416589993) (lf 119311441748119) (lf 3211569) (lf 12416589993)) (node (lf 9002857885867424759956) (lf 15101321423) (lf 3506553) (lf 9002857885867424759956))) (node (node (lf 918828891648401546) (lf 7896134315035445444742) (lf 139104127639757) (lf 14630469690)) (node (lf 12684861595) (lf 132505178595529) (lf 1693419987324829752) (lf 12684861595)) (node (lf 11611234445) (lf 66526426865689) (lf 3457359) (lf 11611234445)) (node (lf 106115288719541) (lf 15101272273) (lf 113259361976336) (lf 106115288719541))) (node (node (lf 44533509398537) (lf 50033081294923) (lf 16040714415) (lf 16913031292)) (node (lf 811043) (lf 63228026200147) (lf 139104664527037) (lf 811043)) (node (lf 1071953480082866342) (lf 1558296054712647706) (lf 3473761) (lf 1071953480082866342)) (node (lf 139101174472885) (lf 1941733) (lf 10469228572) (lf 139101174472885)))) (node (node (node (lf 13355835527) (lf 811075) (lf 136904835915977) (lf 15033171998)) (node (lf 47830433718279) (lf 14832771277) (lf 134706483585203) (lf 136354475212896)) (node (lf 127005338427527) (lf 14295916693) (lf 3408159) (lf 127005338427527)) (node (lf 1482805) (lf 68725718556701) (lf 3506545) (lf 1482805))) (node (node (lf 11476787339) (lf 47834058006599) (lf 1071985919098699946) (lf 16107462768)) (node (lf 50029859676187) (lf 8781650092016033906830) (lf 136905641320629) (lf 50029859676187)) (node (lf 8560118009301034123400) (lf 118211661586583) (lf 3178821) (lf 8560118009301034123400)) (node (lf 101717107957911) (lf 1008928926708973774) (lf 3375485) (lf 101717107957911))) (node (node (lf 43432789811215) (lf 5973352521) (lf 9298240007368016167084) (lf 15435874362)) (node (lf 2080563215) (lf 123709085556881) (lf 136905574121688) (lf 2080563215)) (node (lf 12684992653) (lf 136903762043093) (lf 3408215) (lf 12684992653)) (node (lf 106115288719513) (lf 106993846205060452603936802) (lf 133050571571216) (lf 106115288719513))) (node (node (lf 10134659219) (lf 99740291179273090748661770) (lf 1657386792527921200) (lf 123159664394326)) (node (lf 1859747) (lf 63228026183699) (lf 139104597278908) (lf 1859747)) (node (lf 1450033) (lf 999920078253867210) (lf 3162467) (lf 1450033)) (node (lf 1135011022027194524) (lf 1612345848116297798) (lf 117658213859356) (lf 1135011022027194524))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea358c3090685 0x17342c046b384d6 0x1ade2d985b08d6b 0x1ae62d885b30b31) (w 0x16cc2ba46bb8906 0xf242d8c5b10d7b 0x1342360c4d50d7f 0x1ad42d646c38826)) (q (w 0x1b1e16785ce8d8b 0x4042a2856f0a55 0x14442c346c98452 0x1b2e144837e8b0f) (w 0x1b361118227086d 0x1aca367c30906fd 0x17342ca42998532 0x1b4e153823a8da3))) (q (q (w 0x164a291c5150a45 0x8a422785430b56 0x150e35d86c2889f 0x1aee051811b0395) (w 0x10a236ac2cf0791 0x1332203c267080e 0x1b442c046d78362 0x100c368c47d0b03)) (q (w 0x11fa36cc4430826 0x110c20984d70d72 0x5e4020843c8db7 0x119e23385068dbb) (w 0x1b7e2e085c30ae5 0x11dc28346e1878e 0x16fa372c3b70dc7 0x7f431746e78a2e)))) (q (q (q (w 0x15ec2bc41fd8c26 0x155e2ce85568dd3 0x18422acc57b0ab1 0x31400a46eb840a) (w 0x17342b346ed8186 0x195a377c5710acf 0x1bb632886350dda 0x18e633586390029)) (q (w 0x52335c5670b7d 0x52321c6430cee 0x5231dc63b0cda 0x8ea31ac6510c6a) (w 0x5da1d6c3ad0752 0x1b8c30c466d823a 0x32c00580c88cef 0x32e168823a8193))) (q (q (w 0xb46111822506fd 0x1572378c5b30ac1 0xccc2d6855d8b9a 0x82430946f389aa) (w 0x1bc42aa46f58402 0x1be615783330def 0x15c237dc14902f1 0xf1c19986fd8aba)) (q (w 0x1c062e185c08dff 0x144e2898579078d 0x8a2381c1870221 0xedc28347058a7e) (w 0x404287852c8e0f 0x14b61d985068a1f 0x138a384c551055d 0xed4283470b8976))))) (q (q (q (q (w 0x1c0e0c687028e1b 0x1c3e11082250695 0x15c4384c5170e11 0x1c4e0c882188e23) (w 0x154238ac4bb0949 0x17342a847178dce 0x15a238cc5710aa3 0x11d428345698b86)) (q (w 0x1c762ab85208e37 0xccc20185870ac5 0x3e407e81c48e3f 0x1c8e0d481c48e43) (w 0x1912024c0c90091 0x1842322c60d0412 0x1914106c20d040e 0x1c9e2d985548e4b))) (q (q (w 0x1c8408e87230e05 0x47423a840c8e07 0x1ca608e817c8e43 0x1cae1108227081d) (w 0x62c247815902ed 0x104c201472d85b2 0x1cc631286290e5f 0x104c39885810905)) (q (w 0x52398c6250c52 0x189a318c6310c8e 0x252323c62b07ba 0x1cc431640958356) (w 0xfcc1fc84a28e63 0x48607c81208e67 0x123c246826d0851 0x45c0c6817a8e6b)))) (q (q (q (w 0xfd41fc84e08e6f 0x1446288859a8e73 0x180c35083970d19 0x5540b0843c8c07) (w 0xfdc15084648d1b 0x8c411a82ee8e77 0x1cf62e6858c85df 0x16cc2d2473f8b5a)) (q (w 0x17362e685a08b4b 0x1b9c2d047418b2a 0x1d0e2d684d68dcf 0x16ba231c3f708c5) (w 0x16ec28445af8e02 0x40400085250e8b 0x50e0a181450e8f 0x168a0a2c4b10c59))) (q (q (w 0x17342d645a38b86 0x168424c47498932 0x51431745a18a2e 0x142c2848000828b) (w 0x145c2c6842e8a13 0x145e38085968a17 0x8ea0a9c153029d 0x145429d42d785ae)) (q (w 0x14ee25884f08a2b 0xf9e07f83f307cd 0x16360218045087d 0x1d2e01f8041087d) (w 0xf2e1e585b109ad 0x1d3627e84af0931 0x13223a7c4af09f5 0x64431447518646)))))) (q (q (q (q (q (w 0x1d560d684fe8ea7 0x1d3e24b84410e9d 0x5e22c8c59d0b21 0x13220adc15502b6) (w 0x1d5e28084fb0366 0x13f22c7c5c30b1d 0x11823acc441095e 0x16ec2ad44898912)) (q (w 0x16ec2a5455b8a7e 0x9a4133813e8a97 0x1d6e22184f2827f 0x12023aec3090711) (w 0x16cc2c2475f8886 0x1d861d183848b67 0xdfa3b1c3a106fd 0xa6c1c1476587a6))) (q (q (w 0xd741b0823a8537 0xd861b6823a86bb 0x132a1b6c1950399 0x1d9e26f84e50362) (w 0x5d23b4c35509a9 0x1d3c216476b82aa 0x138c09d84268e9f 0x5340be413b89be)) (q (w 0x32e16a80ca8edb 0xb562f585e70029 0x8a400087450a7d 0x11d423983e48a7f) (w 0x17ae171823a8bcf 0xf923a2c39709e5 0x99412b43e587e6 0x1dc62bd859e8edf)))) (q (q (q (w 0x1dce2388289056d 0xe223bac3a509fd 0x65c0e3429b8536 0x940e980b28eef) (w 0x9dc13e853e804b 0x9b4131840c8ef3 0xdfc02282908ef7 0x39c174477d8706)) (q (w 0x39e11a823107b2 0xcfe19f833b0651 0xf223bfc4430859 0x14fa3c0c3330dfa) (w 0xd82179c2fb05e6 0xb742f5436186d2 0x9ec05f83788a7f 0xd6435f84d68bd7))) (q (q (w 0x15e23c1c4130d7f 0x1af41e247718ee2 0xf122b0c3330ac2 0x17062e085c30ae6) (w 0x170e1e2877108f9 0x141a2a3c5470451 0x1b1426b46bd88e2 0xffa3c2c41307fe)) (q (w 0x16041ff47878da2 0x15962bd85648b03 0x11f23c4c0970665 0x8c1a2478b8582) (w 0x1724279478d8686 0x15e61e285790af6 0x1e3e3c682590685 0xf623c8c2c5078d))))) (q (q (q (q (w 0x84090479386c6 0xf1a3cac1c5038e 0x1bbc1e34797859e 0x1e6637084f28ddf) (w 0x166c2ce8577078d 0x16742bb83c88f37 0xf622cdc47d0b36 0xffa2cec2a30542)) (q (w 0x21c0e3479d8826 0x1e8623785068f3f 0x1e8e23e851709d9 0x13ea3d2c1e10395) (w 0x4d421347a78976 0x129a3d5c4e50f53 0x13b23d6c4bf0332 0x151411447af895e))) (q (q (w 0x12b40d684cc8a8b 0x16c426847b18946 0x1ed61b1878e8f67 0x17c1568719078d) (w 0xf3c27147b7858e 0x156e2ad82288f73 0xa3a388c7110791 0xa3e21c8437008e)) (q (w 0x13ea2c2c7270b09 0x9141554727875a 0x1ef608984008f77 0xf9a3dfc1e109c5) (w 0x20404a43e7844e 0x25607f83e48103 0xc3a0cec0fd0339 0xfe4264430f844a)))) (q (q (q (w 0x13261fc84ca87cb 0x95a1f4c0ff07d1 0x89418942578442 0x53e07d814e8627) (w 0x48a188c2250621 0xfd4203412381f2 0x9661108258880f 0x1332265c3f90dad)) (q (w 0xfdc23044cd87f2 0xa46111829088c3 0x109214cc2230531 0xfd4213442587ea) (w 0x10ae1fa842a884f 0x117a232c3f708c9 0xfd4214445f87ee 0x1b5e1dc875c8853))) (q (q (w 0x54a3a8c3f90ea1 0x3fc2f3415381f6 0x886110876e81ff 0x12e22f3c3b50f25) (w 0x86c13f44b987e2 0x3ce079811484ff 0xc0208ac3ef0899 0x3d40a34301843a)) (q (w 0xf7e07b83de828f 0x122207bc0f707c1 0xeec36543e187ee 0x12261da8762889b) (w 0x1c0a235c46b0e59 0xeac07346cb8422 0x50e07a814281cf 0xbca10dc21b0ef1))))))) (q (q (q (q (q (q (w 0x143400042f3843a 0xeae29281008003 0x402286c5270201 0x14ac08045258a52) (w 0x8a62a082288203 0xa5a130c54904c1 0x146a14bc57b0a9e 0x14f428e451b8a7a)) (q (w 0x149e2dd857e8a3b 0x1432294c5bb0a65 0x16f4114450d8b7a 0x14962d585248453) (w 0x228cc56f0a31 0x15bc2a240018ade 0x3e607c80148a57 0x52082c1050029))) (q (q (w 0x3f400a40fb81f6 0x40e081801481fb 0x52299c60b0029 0x17e400a453d8c7e) (w 0x151632080148a83 0x522a4c63d0029 0x1c08840158ba2 0x360068110800f)) (q (w 0x442008c0110221 0x87c1ef41118c6e 0x3de10f80f687bf 0x3da10fc3eb07bd) (w 0x89c04a40f787d6 0xf7e1f983e8812b 0x3fa1f4c135080d 0x19bc08840ff87e6)))) (q (q (q (w 0xf8615083e08223 0x14f21f5c6170a65 0x17f42a044078ce6 0x14f633a85448a67) (w 0x522a0c6710a91 0xc0c24440158baa 0x151613d87ba8913 0x3f22a4c5690aa5)) (q (w 0x12aa2a7c00d000e 0xc7425644ab85e2 0x11a4283456f894a 0x15ee335837888d3) (w 0x7bc1cb80c109e6 0x16ae1cb85ea8aff 0x13ba187c087061d 0xf3c28345178a2e))) (q (q (w 0x4400386308b77 0xbc425345bd801a 0x175611f82f28ba3 0xaba2d2c5a50aa9) (w 0x86a2fcc05b0492 0x1c042c142ff85fe 0x13c433583768bfb 0x1192305c1ef0182)) (q (w 0x10dc21f863182b2 0x18f60e782188c6f 0x11f231fc56906f5 0x7407c46418882) (w 0x1b0c39f877e8cd7 0x182a337c4b107ba 0x111c364460b872e 0x110c23e44478892))))) (q (q (q (q (w 0x19ce1db86bc8ce3 0xdda31bc2890c6d 0xf9233ac0bf072e 0x1b2627d85010366) (w 0xc022dec6490b79 0x9ec1ba43018ab6 0xbc41a1437585e2 0x21c189455b847a)) (q (w 0x452324c3490686 0x87c24c41158b26 0x64e0c98490843f 0x12e22c9c6e90789) (w 0x12e626884d7034a 0xd22381c4c10949 0x1704278472d847a 0x1cfe04080ba8b83))) (q (q (w 0x1d7620782670811 0xc4212ac2550691 0x19223b1c3850116 0xab23b7c23104c6) (w 0xa8c318471d8e3a 0x862318c437087e 0x7bc3cc477983c2 0x9d43a7477f873a)) (q (w 0x1d3e1c1838505e2 0x7340e581a70339 0xd941af823a8f27 0x95605482548f33) (w 0xa7e190829f0d65 0xe0a359c76306fd 0x76c27040c38186 0x42984763898a)))) (q (q (q (w 0xeac29481468a63 0x1f060ed84e28f77 0x13923e1c1b30991 0x42426441e383c6) (w 0xb0428947c5884e 0xbdc17f47c78b92 0x1f0625f87c085ff 0x170e16284430b85)) (q (w 0x1f26151829d06fd 0x1e621d3c3a70f4d 0x1e9e18483b90f92 0xe9a338c2c50ce1) (w 0x19021d3c7990f4e 0x149c1d546418a22 0x8d435940f781ee 0x109a318c6370c62))) (q (q (w 0x152c13f46378272 0xc74226454b8e0a 0xa243184325864a 0x11363b884808513) (w 0x115c3644481878e 0x16c41e246318476 0xb4e16982d68b63 0x1eba0dfc1bf0951)) (q (w 0x9d415f42d78e02 0x16a629585a8857f 0x141a061c30d0185 0x1ecc1e446b3877a) (w 0x1e9e3b884828d93 0xcba3d7c2cf0daa 0x6540e247b385f2 0x1f2e26284e28f93)))))) (q (q (q (q (q (w 0x1b522bcc39d0af1 0x1702226c2cf089a 0x1e9c1e445c1873a 0x150e20985428f9b) (w 0x129408983db0801 0x12dc25a84468f9f 0x149c0d0821e8fa3 0x10642218705088e)) (q (w 0x1b0c27783990736 0x12c427884d509a2 0x15cc38085710b9a 0x135a0d0c5750d6e) (w 0xdda10fc41b03a6 0x7c427843998182 0x8404380f88737 0x1c162b886d48a4f))) (q (q (w 0x106620c841b088d 0x106e19183190945 0x5f23e9c06702f5 0xc3a0a9c17b02a6) (w 0x15743a1430f8632 0x1c6638c82ac8e87 0x100a25cc5a90971 0x48a2d4c4d70d8a)) (q (w 0x168c3a74123826a 0x1f1409d41358b1e 0x14942a6413b8ece 0xd0c29383488a9b) (w 0x21400d80fc8b1f 0x41c0c587348d8b 0x1d9e04280fc8e9f 0xd2c1a2826504b1)))) (q (q (q (w 0x1f1618484ac84cb 0xc2425181ad0959 0x1f5e0c081008fab 0x5e23ecc46d0a0d) (w 0x4740e547db88da 0x3ec07c817c8fbb 0x72c0eb819c8fbf 0x145c23f47e1839a)) (q (w 0x13942718411095e 0x1f8e39c86a48a2f 0xd22294c5290755 0x1f0a3f2c26f04ce) (w 0x7c20744f989f2 0x57423047c3803a 0x13ba3f3c21909fa 0x44c1b645af8b5e))) (q (q (w 0x1fa622184ee86db 0x1d1e025804d0e8d 0x1fae21c829d087d 0x18603080630b9d) (w 0x18430c805d0bad 0x18612282ae80bb 0x120a031c2c50bad 0xb142cd47ed8592)) (q (w 0xb1438c83c88b37 0xecc14187608e33 0x1d8616282ac8507 0xde23b6c4730ed9) (w 0x1962377c3910dde 0x1fbe2f4864d01da 0x14d60a380010a69 0x1fc60c68187000d))))) (q (q (q (q (w 0x1fce0c681870a9d 0x18d23fac155029d 0x1fde32e800d000e 0xab2375c6eb0c1d) (w 0xb242a4c3790a92 0x11b4330866304f6 0x3e40bb47f988e6 0x444006800701f6)) (q (w 0x1ff6311800c8ff7 0xfaa3ffc623000d 0x19aa3fec7ff0ffa 0x19ae0bc8177007a) (w 0x82e10582090c95 0x1baa325c0110fed 0x1fde0ef820b8416 0xc4a3fdc0110ff5))) (q (q (w 0x1ff218dc37d0636 0x1d6a3fec6230022 0x134a2bdc27b0af6 0x16bc26947498e92) (w 0x514252862a8eb7 0x1bd430847ff895e 0x19aa401c7f71003 0x1d6a0c5c46d0316)) (q (w 0x1d3a335c4430826 0x15bc265474f88da 0x80c326456f894a 0x1d6e3fb86f51006) (w 0x118a3fbc46d02ed 0x200e24684910542 0x30413d82c70ddd 0x16c62d884d4900b)))) (q (q (q (w 0x102212bc75d04ad 0xbe430543e387c6 0x202635a8400900f 0x1c42405c4590e9d) (w 0x11cc283480d858e 0xb1c167867a901f 0xe3c1c886069023 0x204e3cd84828c0f)) (q (w 0x18e36a80630791 0x205628380ff0949 0x17be34983590bdd 0x1e0a349c7e50851) (w 0xbb436947e5859e 0x142e28585708da7 0x1f5a40bc47504c9 0x11bc20647d78a56))) (q (q (w 0x7740eb800c88df 0x18041ce86949033 0x12c42ef46018c0e 0x154413045df8bc6) (w 0xb0c0138415055e 0x9861518460804f 0xab2161c18d0221 0x12bc2e844158e2e)) (q (w 0x8bc11883b08ba3 0x178e30086028763 0x13fa301c4430c4d 0x187a130c4fd04c2) (w 0xd642264607876a 0xb7c172823a8e2f 0x6c010817a85bf 0x7143b3850505cb)))))))) (q (q (q (q (q (q (q (w 0x9bc3d4481b8396 0x1eaa40ec4e109c6 0x207426483230462 0x1874403862a8647) (w 0xbb2264c3b3094e 0x1b02175c2eb045e 0x5da176c61b069e 0x1eae282815902ba)) (q (w 0x1a32403c41308fd 0x114063468d84ea 0x208629f83d8903f 0x78e21181e30dd5) (w 0x131427181e70de9 0x78e30881e30ffa 0x1c9437a81f70e25 0x108c26e87fd1047))) (q (q (w 0x208a0f1c1e30c22 0x137630886eb03ae 0x4ea412c27b06f1 0xed43da48278a7e) (w 0xbe430586108f6b 0x18ac25787b50c36 0x188c26c8827063a 0x19cc273826d0c2e)) (q (w 0xe5c3d184430c4e 0x18a420884af0582 0x7cc0a185348c17 0xcc17e81a303d2) (w 0x125c24c84ef0496 0x1c0430d842d085e 0x165c1a1873d0b9a 0x1e1c23e823d0b2a)))) (q (q (q (w 0xc9431386470886 0x1854304860b0c3a 0x104425782c10c42 0x49418e83b709b2) (w 0xb64314826d084e 0x12f431584c30c5e 0x189431186170196 0x17dc07488008197)) (q (w 0x110c3c340cb8196 0x141414786270c8e 0x41c2fb873b01ce 0xb0431484270c16) (w 0x18bc1b4823506e6 0x104425e83e70986 0x185c3da861b048a 0x32c30c8231063a))) (q (q (w 0x16141ff40e78c4a 0x91431386470a8a 0x10ec0a5860c824b 0x121c242805d0ffa) (w 0x131c07382e70846 0x11cc21b40e78196 0x8ec02e82a10c1a 0xabc13a80e705be)) (q (w 0xb0431186170556 0xf9c065861904da 0x6ec0e4860e80bb 0x126c19a8195012e) (w 0x962073c11305f2 0xc741898649000a 0x100a0a1c7b5076a 0x168c37885b301ce))))) (q (q (q (q (w 0x492073c5530aaa 0x186c12280e700ba 0xb0430b862b0286 0x136c2088373095e) (w 0x186431284d904da 0x71c091405d8196 0x5e2065c005010e 0x39e08d83eb0e96)) (q (w 0x72c0e280670ecd 0x141415d412382f6 0x139431641258572 0x13c20a1c34d069e) (w 0x17a20ddc39d0dc2 0x10aa0e4c66706aa 0x78427241e984da 0xd3c1aa85f0851f))) (q (q (w 0x17d41a8869e8543 0xd642f642a18542 0x2340ce42b98cfe 0x1ea215dc1ad093e) (w 0xb7e1ec882104da 0x9b4213848b0fb5 0x8c411a82e885cf 0xa8415c868885d3)) (q (w 0xd640f0862c8573 0x3a406b861f0432 0x1e6a06bc5e50192 0x10443178483071e) (w 0x18b43df828f098a 0x3a430f8359059e 0x179406487fd0c52 0x6440c6817f069a)))) (q (q (q (w 0x82410580d7030e 0x63c2e740c98dea 0x82406b80c905fb 0xaaa064c6f50416) (w 0x6b40e240d78592 0xd1415d81c6864b 0x824064861c86d3 0xb9c139807a8193)) (q (w 0x11b423a81170f52 0x3c40c7817902ea 0x3140218037007a 0xda405480a707d6) (w 0xa3c3df83b907f2 0xd44316861b03c2 0x179430f834d06b2 0x31622187a2806f))) (q (q (w 0x1864313838b0592 0x11cc1bf86290c5e 0x1140c584bb08ee 0x153c0ce85070086) (w 0x2240d682bb07d6 0x72c0e381170236 0x22625786230c2e 0x20c0558003018d)) (q (w 0x1efc14784110112 0x186c1aa862d03c2 0x8ea044c5e5069a 0xdf41d1834304ce) (w 0x62e1d983d90912 0x5d21bec4750e51 0xb9c21bc117031a 0x11401e818b06fa)))))) (q (q (q (q (q (w 0x2a405383eb0086 0x7843df828f06d2 0x62e31186170766 0x1dd42ca81450b41) (w 0x6b4241862b0c8e 0xb2420981950faa 0x186431481c50ffa 0x5fc10b8215030e)) (q (w 0x5d404a847708da 0x3bc2e7876d02fa 0x10dc1be86250c5a 0x12160b68506886f) (w 0x191c20044878766 0x8f42ca86b10d6a 0x189c22186d908fa 0x110436844898826))) (q (q (w 0xc0c32387570802 0x18bc1d2837f0612 0x18a416484130912 0x11dc239846d0c32) (w 0x10dc089848702f2 0x11401e837d0c4a 0x173c31183b30086 0xd12022c62d01de)) (q (w 0x11406380a70116 0xecc2e780890316 0x32401b80ef01d2 0x1bd41058209069a) (w 0x1e3405383ea806f 0x2a43f04045868a 0xc2418583eb0236 0xe943174045808a)))) (q (q (q (w 0xb24131848907b2 0x11b430c82590c52 0x18941da847708e6 0x226089811d0a0e) (w 0x18bc2c183a50269 0xb2420984890802 0x186431386470c52 0x1c3423b847308da)) (q (w 0xed4089811d0c4a 0x5d2064c3090c56 0x11840238041030e 0xe943ab8385053a) (w 0x13ba09ac46d08e6 0x110c24b818b8dce 0x4d4317814503de 0x11b431386470c52))) (q (q (w 0x824315862308e6 0x189209ac2f10a0e 0xc0c06481350e36 0xed4022862d0612) (w 0xa141c040c98412 0x10421b41358746 0x2241da8389008e 0x11400180c90686)) (q (w 0x3bc07485cf0bee 0xd6430d861f076a 0x82c1a6862d06aa 0x8242f280370dea) (w 0x1041be87b48113 0xf641c082b1008e 0x4d4133823b0742 0x3261d9828f0686))))) (q (q (q (q (w 0x4d6283816d0431 0x71408e82df09f2 0x32418483030576 0x7843118617008a) (w 0x1161d9828f0f7e 0x326043811b0155 0x98e15d81c7038a 0xa1620182450ced)) (q (w 0x18a413a824501ad 0x11dc23683890c32 0xa142c485590a0e 0x824089811d0c4a) (w 0x11dc239829081af 0x141c1c4829b0006 0x72c0e280850156 0x11430d826301ae))) (q (q (w 0x82407783b30b9e 0xa3c20887bf03c2 0xd0c133878e81af 0x169c2c384008537) (w 0x71424b8113053b 0xc2415d862b0c8e 0x11d4312829b05e2 0x12bc30b847708e6)) (q (w 0xee428383b90822 0x35c30f83510c36 0x2240f087bf051e 0x82c104834d0bca) (w 0x100201bc0370dea 0x1dac0ff40898bfa 0x4443f940d7842a 0x35c10c818d030e)))) (q (q (q (w 0x70c0d6819d0976 0x61c0fd82188563 0x12ec0ce801105bf 0xb3c4094303835a) (w 0x18a40bf818f0b9e 0x18621bec7130432 0x1fea1d0c7910d66 0x18a4211848f02c2)) (q (w 0x1ba41e382c10742 0x8540d984f10b92 0x188c1c7837d03da 0x5da1d0c411095e) (w 0x1cdc091803f807e 0x7ec07887fd022e 0x18bc30b821503fa 0x6340c387fc8247))) (q (q (w 0x18bc26281230432 0x48e0f0861f0742 0x1c54317838f0189 0xaec18e82c50626) (w 0xa6c3138629014e 0x11d407f83690c32 0x141423b847308da 0xa3c25784110246)) (q (w 0x18b430d81e10f7e 0xd3430f835906a2 0x31630e85e50c2e 0x1864313857b0c51) (w 0x48e23b847308da 0x1cc223825b055d 0xb243f687a30306 0x60c2a6827e80e7))))))) (q (q (q (q (q (q (w 0x96e3d184830886 0x1d42a584430a2d 0xd34039825b04be 0x171c28885bf0aa2) (w 0x12f402e407389e2 0x7fc0b0848f0a7e 0x644389841d0366 0xc5c09180730c52)) (q (w 0x13c025804d0122 0x34c068839906f2 0x172c2df851d0ace 0x139c1cb81ef09e2) (w 0x185430486230c2e 0x8242fb80c10c42 0x1c4a025c411095e 0x672026c1e303f6))) (q (q (w 0x13e0e581c5010a 0x13c08b82df0ff9 0x12c31784bb098a 0x17941a687bf051e) (w 0x3bc2e780e90c3a 0x8041058037018a 0x1ff2025c2090dea 0x71202ec04f022e)) (q (w 0x6b410c8073890a 0xed4104805d0366 0x4fc3c7407585be 0x6340e282bb0686) (w 0x1ff423b8475022e 0x185c03a84c10a0e 0x1d616f83b50412 0xab40a0805902e9)))) (q (q (q (w 0x15ac28a855703d6 0x9ec178837b0ada 0x189c31484a30592 0x3fc0ca81ed0c32) (w 0x86423b847308da 0x45c0c68507038a 0x82430b87fd00ba 0x66440a409185be)) (q (w 0xea4230850281a3 0xf8428140d3846a 0x16043f6413f87b2 0x189430c84130c8e) (w 0x4fc1d68251049a 0x185c0698649047a 0x5fc31483b50c46 0x7dc10c80d1101e))) (q (q (w 0xb7c03a80911046 0x824316861d0c2e 0x48c2834075876a 0x346317839703de) (w 0xd5430d83b500ea 0x17941a6804b0c5a 0x17dc06080ef0b9e 0x80410580c501d2)) (q (w 0xdc104861d0dea 0x11ac0a4806e8097 0x95408e817b02ee 0x1ac30c40d3876a) (w 0x17dc06080d08247 0x186c1da861d01d2 0x12c0f0862d06aa 0x1bd401b80c50bca))))) (q (q (q (q (w 0x34610082090416 0x34e23680d31015 0x159c155855b06f5 0x1d64269413f8aa2) (w 0x4fc2ca85ad08fa 0x1894164827b0826 0x11cc23a86190c4e 0x34c314870d08ee)) (q (w 0xd5430d83b501a2 0x75c0ee862d0ffa 0x73c0f082170426 0x173c2fb80c10096) (w 0x187406280ef01d2 0x1bd401b86230bca 0x82c1048201069a 0x52c07340378e4a))) (q (q (w 0x128431387fd0fe6 0x187418988050332 0xef41dc808d0c32 0xd1c0e381cb0a0a) (w 0x18b41a7861b0692 0x9cc0148269051e 0x188c30b875b0462 0x173c1a680ed0c3e)) (q (w 0x2dc07185f701d6 0x1bac10086130e4a 0xaa014c0370412 0xa40e581170236) (w 0x1c94075875b016e 0x1bac01b82010c26 0xef412c40298412 0xd3c30d8347068a)))) (q (q (q (w 0xc7c19387bf0c5a 0x47408d80810462 0xd340e581c70176 0x13c43e3848e8057) (w 0x18bc0ff839d02c2 0x1c4c02681ed0366 0x12bc2fb819108da 0xb7c0dd862e8097)) (q (w 0x12bc0f681b30ffa 0x1ff4262862e8103 0x8641be8187073a 0x12ec0ff40b78102) (w 0x41c0c6805d0432 0x18a416780b70212 0x18b420887bf0096 0x29430d834f0286))) (q (q (w 0x173c2fb80290056 0x3b430f80eb01c6 0x1bac01b875b069a 0x1c9410082090c26) (w 0x7e40fa87fc8053 0xde0a686dc8057 0x15a01fc03f02f5 0x99c2724057854a)) (q (w 0x9143c040b78686 0xfd41b884de8177 0x31611983f90472 0x3fa068c22707bd) (w 0x5741f040d3844e 0x4fe112852681ff 0xc6a0a1c337061d 0xfd43d4408b8116)))))) (q (q (q (q (q (w 0x6ee008854e82bb 0x1dba0f1c10d1015 0x141440b41eb84d6 0xde23980368467) (w 0x1df205bc365016d 0x1ccc3d8423985a2 0x87610e8300849b 0x111a128c7391039)) (q (w 0xfb420c425587de 0x97e238828884b7 0x9a134c3ef0fa1 0x11cc07340278482) (w 0x12e26d804a81cf 0x6ea13fc3bb0ee5 0x11dc11941bb8222 0xa26086874e8467))) (q (q (w 0x9a12fc3bb04bd 0x1974325402786b6 0x82c08d8792854b 0xc00280c685a3) (w 0xc063fa8174818f 0x16e02d8247055d 0xfd40b087fb0b79 0x164a123c491091e)) (q (w 0x862189c5b7073a 0x15e218bc1d703ee 0x5640a7431b83de 0xc6e014831a863f) (w 0xc7e0bb803f063d 0x1ad420084a50c8d 0x8c426b84cd0b5a 0x75c0de84290c5a)))) (q (q (q (w 0xac10c81cf03c2 0x47408b8625012a 0x82c014831f0226 0xc6c2fb84110e4a) (w 0xc9e10484410c5e 0x1fec1a1c1d70431 0x141a1a3c6230056 0xd961f580131036)) (q (w 0x77408b806d00d6 0x115430c83470e6e 0x3942e78327058e 0x1244105831b0bee) (w 0x1c94236848f0882 0xda6104862f0582 0xdf610c872303fd 0xe860ee81d70ff5))) (q (q (w 0x20821b0c3610f7d 0x8c41db827f0762 0x18ac0a284c884ff 0xed425280cb0c36) (w 0x1bc0bc843308ce 0xfa4214826f04fe 0x17dc1f5801306c2 0x6a40d984530c5e)) (q (w 0x46c10c81ff0212 0x188c1d0837d023a 0x11b4248848f08aa 0x32e10487250416) (w 0x9fe1da80ab038d 0x32c00583a38a0e 0x7fc0d4837d0236 0x82c22a83a10432))))) (q (q (q (q (w 0x11b424782090c46 0x8bc23140cb8e4a 0xeb63ec87248753 0x18641d8c27b0afd) (w 0x8241d983b70c3a 0x17dc0658627075a 0x187c07680ef01d2 0x1104104862f06d2)) (q (w 0xb04392846d091e 0xc7c08b87fa86d3 0xda422c845109ba 0x1c94311846d091e) (w 0x1bd4160820b0412 0xf7e01483c886d3 0x1fec10c81a9038d 0x1de439a43e18742))) (q (q (w 0x5e4086815902b6 0x11b40bd811d0e6e 0x674002812087d3 0xfd41fb848c8243) (w 0x191c25784aa8833 0x16cc20284d5065a 0x44c0de86b70de2 0x115418f8555012a)) (q (w 0xfec1228735055e 0x73c31683690052 0xe841f4805903ba 0x1c94104862308da) (w 0x123a21bc20b0dea 0xfc0ac806f00f2 0x1894223c11d02ee 0xe841f48619086e)))) (q (q (q (w 0x1c94104862308da 0x103a21bc20b0dea 0x66c24780d10566 0x5dc0e6814b02b2) (w 0x12a2229c46d023a 0x12bc0a2862b060e 0xb64169861f05da 0xbb6009862d0c46)) (q (w 0xc9c30f83b70759 0xc7c0de82ed0922 0x1cd40f18455012a 0x10dc03583eb08a6) (w 0x7740e783690c36 0x188c23683a107d2 0x82c37a87250412 0xd2c18c858e85db))) (q (q (w 0x124418f82b305a6 0x114c39a869308aa 0x1ac1de83eb0e1e 0x187a159c46d0c46) (w 0x1e40c980ef064e 0x1c9423686f50412 0x1a4c19386068327 0x11b410486230e6a)) (q (w 0xd22183c6f50e4a 0xed41ae82e304b2 0x187c3ff86c085c7 0x3c183849105c6) (w 0xc7c0de819300de 0x78c22a845b012a 0x18b41b480290e6a 0xfa417682b3039e))))))))) (q (q (q (q (q (q (q (q (w 0x774311846d0742 0x82410586f50e4a 0x77417682b3088e 0x188c23683a107d2) (w 0x82c37a87250412 0xace1e4861e8327 0x16dc28386e907a2 0x1234247841109ae)) (q (w 0x64c08d817702b2 0x73c31683690052 0x824311846d0742 0x64e10586f50e4a) (w 0x16dc23586e90565 0x104403c84d700de 0xfc0ac848d091e 0x64c00d81c102ee))) (q (q (w 0xa40e783a107d2 0x188c37a83690416 0x824316872508da 0x55433682888327) (w 0x1cd2159c46d02c2 0xbb6236811d022e 0x5ec03782b50a0d 0x6c0e542b5807e)) (q (w 0x5ec03c82b5060f 0x11b4311848f05da 0xfc1838364856b 0x64c236831982f6) (w 0xc9e104820b0e4a 0x10a21a5c3d10a0d 0x47424880cb0752 0x1dfc30f80ef01da)))) (q (q (q (w 0x188c3fd84dd0c5e 0xd1c2fb82b50882 0x8641598327022e 0xda4105872508da) (w 0xd2c37a81930412 0x1374317877f0c3e 0x45c1a387fb0bee 0xacc15a8441064e)) (q (w 0xda410581930432 0x11b410486230dea 0x11b41a540cb8e4a 0x10ea15ac7250327) (w 0x10041b586470532 0xf9c04084110f7e 0x17dc078848d0c4a 0x554089811d00f2))) (q (q (w 0x41c1f481f902c2 0x11b4311805d009e 0x15c435a82190e4a 0x82415a861f0792) (w 0x32c0f083690052 0x186a02ec6f50416 0x53412283eb014e 0x10040bc86190c8e)) (q (w 0x189403c82db0806 0x104420e811301e2 0x13840e280210172 0x6a40fa83e10f7e) (w 0x174084810b0366 0x187c1e485710d6a 0x188c1b48029056a 0x864392846d0412))))) (q (q (q (q (w 0x1bd410580cb03c2 0x1efc2dd861e8043 0x18bc2fb81b30636 0x11040b08347048e) (w 0x12442478423009a 0x1c9423682070412 0x82c06581e10432 0x48c1f5404d8dea)) (q (w 0x71c30d819b048a 0x46c05c83670806 0x1e40bb80f10226 0x12c1f481550f7e) (w 0x107401587fd0c4a 0x1ad423684110846 0x64c30f83c90ae2 0x1c9410c804d0042))) (q (q (w 0x7841b480290412 0x12e37a820b0196 0x12bc25d84ef0c5d 0x17624684e10882) (w 0x6a4040c7cf0389 0x107402586250366 0x1ad4380805d0822 0x187c1e485710ae6)) (q (w 0x7b402680210326 0x11b406581e10432 0x8241b486f50e4a 0x189a010c20b0052) (w 0xdc06083970af6 0xecc30c806f0c3a 0x1bd439280ef076e 0x141c10480210c52)))) (q (q (q (w 0x17dc2e0861f0236 0x94425781170056 0x843928319023a 0x82c0f0821903da) (w 0x58410480290dea 0x18bc0d981ff02b6 0x45c128802b0976 0x78410c8319023a)) (q (w 0x8410487250dea 0x474128404b8416 0xbc41ed84a8809b 0xa404b878080bb) (w 0xc8c0fd87fc8197 0x13408e81170366 0x1de43f187250632 0x82402586f503c2))) (q (q (w 0x12e10584cf0042 0x1874277827b0829 0xaec31783890886 0x48e10484af0976) (w 0x2e40c9c3370155 0xb2409187bf0946 0x19401e80410b9e 0x189c30c819d07d6)) (q (w 0xc1c04281a90c52 0x34c0b981cb038a 0x1414104847308ee 0x1640f6820b03c2) (w 0x20442ee41238e4a 0x128a0b9c3c900c6 0x53c0ce80030326 0x5d404281a902aa)))))) (q (q (q (q (q (w 0x1efc02680b9038a 0x1b4a0c9c1e10ef2 0x39406d80b708be 0x11c25d84bd01d2) (w 0xac415d81550072 0x1f8c0e28175009e 0x1de40d984cf03c2 0x187206dc00f014e)) (q (w 0xc8c22187c50762 0x1ff42fb82df0c5e 0x36c08b81c30056 0x141405380a907d6) (w 0x11d431484cf0fc6 0x82423b86190c4e 0x11cc06981930366 0x12c0f081230e4a))) (q (q (w 0x36e10587790042 0xa3c25680b904c5 0x100c20284110c8e 0x82c0f081130386) (w 0xccc2b185870e4a 0xa4104861b012e 0xac43f481fc84c7 0x1c0413181c5010a)) (q (w 0x186c12283330abe 0x25c0c984af01b6 0x133c3f182010052 0x34c314812303da) (w 0x11cc31384750c4a 0x82439284770c32 0x12c105877903c2 0x9d43b240d38042)))) (q (q (q (w 0x1514155828f0c3a 0x173c20182c90822 0x16fc07785510d6a 0x170412284ef0c3e) (w 0x17dc317861b0886 0x12bc01583030466 0x13408b811b0576 0x34c0e581c70226)) (q (w 0x11dc31286270c32 0x1c94314847508e6 0x7843bc87e303da 0x133c01080290412) (w 0x12e02585050416 0x1bd2069c04d0395 0x1d74215404b8096 0x14b430e40db8812))) (q (q (w 0xab436a827b0c3e 0x16b42db85510dd2 0x186420882c909ae 0x173c314862d0c4e) (w 0x7c033806d0e42 0x52c068819b01f6 0x77406d83f30742 0x8240e581cd039e)) (q (w 0x1bd402580210052 0xfc0bb820b0e56 0x48e23a817b00b2 0xe2c1e685b10c3d) (w 0x110c31785010a0e 0x13542d6873d085e 0x18a401484a7095e 0x12c104862d0042))))) (q (q (q (q (w 0x5641ed80d10c4e 0x1ff406d814b02aa 0x21c0e781dd03ae 0x6c3b380fb038a) (w 0x5dc01f81410246 0x82423a872b02f6 0x1bd402580210416 0x72c36281c481f7)) (q (w 0xfcc04a814b0742 0xfc0bb817b044e 0x6c04283ea8247 0x1ff20c9c1cb038a) (w 0x1872119c1d703ba 0x9d413d861b0dae 0xabc15680c7048a 0x135c2d6855101d2))) (q (q (w 0x1f9420982c90c3e 0x179431286270c32 0x1b42e786290c5a 0x84014820900ce) (w 0xfac02c86f50096 0x82c10482330296 0x8ce3ad81cf0dea 0x66c0e680870959)) (q (w 0x5ec10483190466 0x3ec091803f02ee 0x8a2091c20b0dea 0x186c297832f05ea) (w 0x4ac12e80a701e6 0x25c00d80b307d6 0x82c1028029040e 0x6410486210c2a)))) (q (q (q (w 0x7340ca874c8257 0xa4c221862f0256 0x17342008431085e 0x146c2ae86b50e7a) (w 0x1e1426b85b90b5a 0x18ac32386270826 0x18a431685e50c4a 0x8410580290412)) (q (w 0x5643ad81cf0096 0xfc07d814b02aa 0x48c0bb814102f6 0x8240ee81d70ffa) (w 0x8240c986f50416 0x48e01f817b0416 0x91420987430665 0x64e16280ba8257))) (q (q (w 0x3ac07680630c3d 0x5540a780030156 0x71410c8571010a 0x4ac19981cf0aba) (w 0x82c014861b048a 0x18b401086290dea 0x25c10486190096 0x166c22181fc80c7)) (q (w 0xa9a0fec61f01e2 0xf4c1eb835d09ee 0x35c06080750122 0x173c0fe80e90bee) (w 0x188c28282010052 0x11dc30c84730c4e 0x18a4025862d0826 0x6a407d86250042))))))) (q (q (q (q (q (q (w 0x1bd410c820b038a 0x1d6104861d0246 0x17dc16280c10ddd 0x1d407780e50c3e) (w 0x67436b861d04f6 0x82c0e282190352 0x189c01086290dea 0x11dc104861908e6)) (q (w 0xe402388190246 0xfac00780430292 0x18c05280a70152 0x11cc37a820b02ea) (w 0x1894311812308ee 0x16d2021c20901f6 0x135c3fe81630c82 0x73c0ee81d70426))) (q (q (w 0x18a437a820b0052 0x12c104862d0042 0xe5c35b84b8808f 0x15242aa83950726) (w 0x17dc13d80c1055a 0x124c36b80e90c3a 0x8640d4819d03fa 0xb240138047038a)) (q (w 0x10401a80650b9e 0x29c2f283eb007a 0x82c1008029014a 0x189c31086150dea) (w 0x104c23b861908e6 0x84314804b0c5a 0x16410480fb0c4a 0x10c00d812302e2)))) (q (q (q (w 0x187c07785ce808f 0x120a031c2c50592 0x14342888537030a 0x74c0e884450aee) (w 0x17943c1859b0792 0x173c07780eb0c3e 0x18241008029040e 0x82403184130c42)) (q (w 0x143429c81d480eb 0x7f40c181a5015a 0x18bc27e87ed09ae 0x110c25785110d6e) (w 0x15dc2ba8441088a 0x187c0b9859b0d92 0x182410282010052 0x82430c86290c42))) (q (q (w 0x6c055407180e2 0x7140218047010a 0x1c4076820b0396 0x104c30c806300ea) (w 0x189c07d86250c52 0x12c104862d08e6 0x1bd4010812308ee 0x9ec06083788087)) (q (w 0x14041c583a50c3a 0x11f422084430c5e 0x16b42da85670a22 0x10c0e7821309ae) (w 0x1d403880e90bee 0x189c37a802900c6 0x48c23b861908e6 0x18a4025862d0826))))) (q (q (q (q (w 0x82407d86250042 0x6840d280f68087 0x11e2ba86b70d86 0x187c2f2863d0f05) (w 0x45c01580e901c6 0x474312804b0c5a 0x18a4031820b0086 0xae10486f50042)) (q (w 0x864038c1f70ff9 0x9a4317807585be 0x135c120812d039e 0x144435b872f0906) (w 0x15c42bb85750d6a 0xa41e486c90b36 0x182430a81170226 0x1894025862d0826))) (q (q (w 0x18c1058043023a 0x82437a80210c52 0x18bc07386028123 0x6a43fe82df0292) (w 0x2c08b81c70432 0x52402a816281af 0x1560eb82130ffa 0x71c06b84a107cd)) (q (w 0xd7439640d7823a 0x35c0e780550b52 0x45c08980290882 0x12c31684130c46) (w 0x18a4021811d0c4a 0x82c37a82090042 0x187202ac00f076a 0xb7c184862f0e8a)))) (q (q (q (w 0x7b40d487fd033a 0x135c0e781c70432 0x165c2cc87010d6e 0xa4132805508fa) (w 0x18b4209811b022e 0x10c08e86250096 0x17dc010862900c6 0xed410586f50056)) (q (w 0x82430c80910c3e 0x203c32340558016 0xf6c25784a501af 0x1ad435b84010d86) (w 0x44c01485950b32 0x1894025862d0826 0xed40108629023a 0x70c10480910c3e))) (q (q (w 0x1c2073c0430416 0xdc313407185be 0x1104038862f0886 0x70410c80e708fa) (w 0x18b4209811700aa 0x10c08e86250096 0x8431480630416 0x15637a82090c32)) (q (w 0xdec1cc83930435 0x16b412082490ace 0x73c06084d70b52 0x23418581c70c3a) (w 0x1f4053826505e2 0xa41da805507d6 0x1884304811b0226 0x1894025862d0826)))))) (q (q (q (q (q (w 0x18a41058043023a 0x187c01585f70042 0xae10486190122 0xaac15780310001) (w 0x27c0e885590202 0x6040c185890136 0x1cc4397871f0b52 0x173c015861b048a)) (q (w 0x187c07680ef0bca 0xa430c80630122 0x182430a81130dea 0x12c31684130c42) (w 0x82c021811d0c4a 0x610480210c52 0xe5c05e83830c39 0x35406782f10716))) (q (q (w 0x14742b28747065a 0x162404d809f015e 0xa4397871f0b16 0x104c31086090c2a) (w 0x18bc31681d103a6 0xb2c3eb402b8412 0x12d4134847d08fe 0x104c2ca85ad0d86)) (q (w 0x18b4209828480ab 0x15435a80638412 0x1c4317802b0486 0x74c0e8821903da) (w 0x45c0898029039e 0x18a431086090c2a 0x1894025862d0042 0xedc1058043023a)))) (q (q (q (w 0x173c07685e50002 0x1bd407485f701de 0xedc031402b8412 0xa426b85ad0d6a) (w 0xac104862d0826 0x474312804b0226 0x84314820b0086 0x1872015c0010412)) (q (w 0x17dc15e83910776 0xb042e780e500d2 0x1ba41e486d5078a 0x135c2d485b7047a) (w 0x11dc20980290412 0x18741dd82bc80ab 0xb042e7839100d2 0xf2436a83c5047a))) (q (q (w 0x16dc35a86e90e5e 0x11dc01482090b5a 0x15c4023880880c7 0xc6c1e284430892) (w 0x104c01481ef073a 0x3ac363848280e3 0x4b42bb85e50a22 0xe7403883c5043e)) (q (w 0x182430a802900c6 0x15420982090c42 0x11f4121826880c7 0x15dc35a85110e5e) (w 0x1b540e986c90ae2 0x38c2e785e5059e 0x18bc03185f701ca 0x187c02a81cf00ea))))) (q (q (q (q (w 0x44c37a80290056 0x104c3048615022e 0x474312804b0c5a 0x84314820b0086) (w 0x11a010c0010412 0x11f40c0844309d2 0x1ad428884010906 0x74c36485710aee)) (q (w 0x173c2f282cf0daa 0x18c2fb80e501c6 0x188430486150052 0x1b8a015c4130412) (w 0x824010861b077a 0x1bd2000c7250002 0x410482cf05fa 0x1ac1f540218e4a))) (q (q (w 0x1b9430c404380da 0x187c0c785cf0592 0x410480210dea 0x1b8c39240218e4a) (w 0x12e0cb81c4808f 0x1ff40eb816b0086 0x4392818d030e 0x10e37a820b0412)) (q (w 0x44c0d682510e61 0x11ec0bf81cb038e 0x1ff40eb87dd0042 0x824000818d030e) (w 0x18e10587250dea 0x1543f3802b0c5d 0x494316828b0502 0x65c11e825107d6)))) (q (q (q (w 0x5ac08d81a9035a 0x71c03186250226 0x75c23d87dd0396 0x1c940c681870ffa) (w 0x187c37a820b0002 0xae1048047076e 0xcbc1e1838d05e5 0x16542cf855d0dd2)) (q (w 0x18bc3b1862c80ab 0x120c3af84110826 0x494145862700aa 0xa411e824b0486) (w 0x1824010817f0416 0x6340c387fd0c42 0x187400087250dea 0x25c1de861b0776))) (q (q (w 0xedc30f802b0086 0x1560178209008e 0xe3c20887630c5d 0xa437f871f0e62) (w 0x1ff4010847b02fe 0x437a818d030e 0x82c08e86250226 0x18b2038c2090e4a)) (q (w 0x120c31584130f5a 0x15dc2ae85110f66 0x15409f86d50ae2 0xa408e862500e2) (w 0x173c010817f0416 0x6340c387fd031e 0x187c00087250dea 0x186c1dd861d076e)))))))) (q (q (q (q (q (q (w 0x25c1048047077a 0x157438240558056 0x7140cc862b0f66 0x186c015809700aa) (w 0xeec1de861f0c3a 0x173c0148047076e 0x61c3fe81d7031e 0x8240008725031a)) (q (w 0x1892015c6f50416 0x11e11e82450e42 0x1f74312824500c5 0x6340c387fd03ae) (w 0x82c10480010e4a 0x10443e640558dea 0xa402a80cb008e 0x4392802102fe))) (q (q (w 0x10ea02ac20b0412 0x189c0b3816d050e 0x1e6422183e7038a 0xa3c31784bf035a) (w 0x104c316876309c2 0x120c20887210c4a 0x15dc22685110882 0x29c1f5800f0daa)) (q (w 0x840bf80290152 0x75c0c785cf0c46 0x1c940c681870ffa 0x82c37a82090002) (w 0x104c270862c80e3 0x6b43e680758822 0xa43ee81c70c4a 0x1ff40eb802102fe)))) (q (q (q (w 0x4392818d030e 0x1f610586f50412 0x7143b6819901a1 0x189423a811d0812) (w 0x1044147862d0826 0x203428880590906 0x8f419d86d50aee 0x2a4053807107d6)) (q (w 0xa402a861b00fa 0x63c2e7802102fe 0x6340c387fd03ae 0x82c10480010e4a) (w 0x1c3405540558dea 0x714011819701da 0x11d408e87dd0e42 0x6340c387fd03ae))) (q (q (w 0x82c10480010e4a 0xf3c242407d8dea 0x18b40d6828f038a 0x1f4312841300ea) (w 0x6340c387fd03ae 0x187c10580010e4a 0x824015861900aa 0x18a03ac4110dea)) (q (w 0xa402380638f12 0xac30c87250416 0x120c2ca855d0412 0x84000817f00ea) (w 0x35c0cc81c4808f 0x75c20183ff0226 0x1c940c681870ffa 0x1bd410582090002))))) (q (q (q (q (w 0x1ce0cc807280fb 0x82c0c387fd03ae 0x1094023861b076a 0x1c9437a818d08f6) (w 0x15430f800107f6 0x236104802b0c32 0x1441ca844b052d 0x1274286822905fe)) (q (w 0x3a40ca852f0bee 0x4a430e81c501e6 0x10040fb87750226 0x18ac06b84b3028a) (w 0xed403e8241011a 0x135c25780470c36 0x81c31684250d86 0x185423d82050052))) (q (q (w 0x75c0cf86210c12 0x82c0c681870ffa 0x1ad42cf80550c3e 0xfec2cc86b70b9a) (w 0x120c2ca85510bf2 0x63c2e7817f00ea 0x186439280010dea 0x11e01082090056)) (q (w 0x99c324808b0089 0x1f0421384c7016e 0x179c1b1828f0f7e 0x18a022c1d7076a) (w 0x11c022861b048a 0x11ec105802907f6 0x1bd40c681870ffa 0x186402a861f0e4a)))) (q (q (q (w 0x16542ae82090056 0x40bf80750906 0xa0c0a940458042 0xc00d80c70c3a) (w 0xd8c30d80ab0f66 0x25c31183610f7e 0x141c1e684fe808f 0x11c31684d1028a)) (q (w 0x65c07680e90c56 0x1f740e28199035a 0x11d408e86cb0e56 0x157435b80450c4a) (w 0x1d424185950b32 0xac30c80550c3e 0x188c010817f0052 0x6340c387fd03ae))) (q (q (w 0x82c10480010e4a 0x1694157402b8dea 0x51430c80590932 0xcfc31882530eda) (w 0x2ac3b3862b01a2 0x65c0d580ed07aa 0x8c0ca8199035a 0x1dec0e283db047a)) (q (w 0x1cac3ee80db0e42 0x188c0108475023a 0x8240c387fd03ae 0xac23d81e90416) (w 0x1bd40008725031a 0x7dc1ea84fe808b 0x18ac0cc8080808f 0x13442578047028a)))))) (q (q (q (q (q (w 0x16542cc86b50d6e 0x11431284130906 0x75c010817f0052 0x1c940c681870ffa) (w 0xac37a820b0002 0x1002022c2090c5a 0x157435a832f00ba 0x1c4241861b0b2a)) (q (w 0x1cc4312823d0826 0x71404b8113023a 0x5fc0148199038e 0x1ff40eb802108f6) (w 0x4392818d030e 0x187c31686f50416 0x1342023c209008a 0x1adc1978401092a))) (q (q (w 0x16542cc855d0d6a 0x104c03884830c36 0x4743988625047a 0x5fc10580290226) (w 0x8423d87250002 0x14604b82090c5a 0x82430f802107bd 0x8c3b683ea80ab)) (q (w 0x189406d872101a2 0x15dc28884830826 0x1440e2819700aa 0x75c010817f0086) (w 0x18b410581870ffa 0x11dc30f818d03d2 0x1bd40c7804505d6 0x1c94015847b0002)))) (q (q (q (w 0xf7a021c2090c56 0x104c241859f0dd2 0x5fc02187dd0c4a 0x61c3fe81d70042) (w 0x187c316820b031a 0x437a80450412 0x150c31240438e4a 0x11c0e284af023a)) (q (w 0xa431680430332 0x1ff40eb802102fe 0x4392818d030e 0xa637a820b0412) (w 0x187c1b8833b00e1 0xa3c1eb826b0172 0x59c02682e7098e 0x71c0e2816b023a))) (q (q (w 0x75c23d80290056 0x1c940c681870ffa 0x1bd410582090002 0x120c3b880548087) (w 0x13843df841107ae 0x5fc0148043035a 0x61c3fe81d70042 0x8240008725031a)) (q (w 0x8601586f50416 0xa621c87eb08c9 0x1fc400680110fbd 0xae0c3818d0222) (w 0x1c00680110a79 0x95c20740438d4a 0x1a1c258868a808b 0x843a986f4808f))))) (q (q (w 0x610480010e4a 0x1842010c4410af1 0x45c15240518002 0x1560fa81f9038a) (w 0xf2a02ec0010426 0x37420882c10716 0xc7c0ab848d091e 0x73c1d081c10fee)) (q (w 0x1743bc87130cce 0x20c23681910832 0x19541a8807f010a 0x405085e9014e) (w 0xbb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,59),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,8744319694223968796701),(18,84629271881429188815798289),(19,36573806428446221117038606),(20,76171182144862937689718954),(21,71939498851661743459262606),(27,1062978716488294539),(31,1071953480082833547),(33,1116991675178483832),(34,71939609680763667063554182),(35,9298249001915302977622),(36,65893910419300776770896011),(37,828762948898177171),(38,75264635363083714307678375),(39,1089972277175812262),(40,30),(42,477901983698359653064770822202),(43,1067447679351627914),(45,12322816898391328563207),(46,4888640128755861223093032312791137),(48,12322888959833724805134),(57,73450434724720398302585007),(68,1715928639545819174),(74,15705358563),(93,31133418919791602235465750),(97,8966117539901095518355),(98,1121522216330772632),(100,64685316699636716562219159),(104,16242262243),(105,75264635363083714307678358),(109,74962256325246109491724454),(121,10846928735012546469894),(124,873790146729820294),(126,873796743799586950),(127,130307833077937),(128,14905419600110310195234),(129,873793445264703622),(130,873797843311214726),(136,107214464712872),(138,14610325769466728251436),(144,73148498399705322359160999),(146,936862535504150670),(149,299615645461891783585207615510),(154,8191223666821565898919),(157,5111783787408652626005325860470984),(161,119861331779735),(163,10994520702001000833034),(167,128654404575370),(169,8781704117616959930506),(173,1071960626908471438),(174,1080992019110232231),(197,1670904189016703036),(201,34155954870290006558760982),(221,1026919683100868776),(223,73753441132041179422449815),(228,1116976276444995642),(241,9335169526511208620205),(244,1117024664621293736),(245,8929224050653896777929),(261,182),(262,47),(270,282280555275775397087943393298),(271,13872496541112807530521),(272,977398780709625990),(284,70730351792736862400528588),(291,596759037696517176897878425646),(294,9298276039463033012434),(296,9187577558973266985127),(298,2535581007851665260734022372622370),(300,1035941177416278150),(301,2535600816102142132265419658395682),(303,623994928667413969166757707983),(304,9335151511563211866284),(319,557140422082090715004756181126),(324,9150670557827942441133),(327,1121523865061171383),(328,1053955576194228362),(332,1026940026280878283),(333,576949579732942313738684973250),(334,1670892643272114214),(335,1026942225639678146),(336,1117015863091470423),(338,98967590600762),(345,74962292998031483535220909),(348,1117015867252736089),(351,8781650092015765012555),(353,7195099482442733838508),(360,1089967327158616199),(361,8892357580805304344770),(362,684627416971264024),(363,1878135743177392220),(367,1139516820946280621),(369,328070421641610022747772854963700692598918),(370,1071953480082710663),(371,70428415436174596618125454),(372,1080981022584717456),(374,614091105974070521880817033383),(375,1080987070167130256),(377,2028466291749516060052333485178886),(384,70729134109445421756694666),(387,828762947891355783),(391,981904030141407383),(392,1089988771796639890),(393,1697925785505693725),(395,1139516820879220912),(399,8781717660852106420390),(401,5111783787408652626005323712725159),(402,1103483076057931942),(417,869298094457921712),(421,15973753041),(430,8412728726839155589314),(432,616567892451844588970341572791),(438,100615380688935),(442,12766097217358431739983),(446,623980117259854139032329306268),(461,14020088509750529400861),(464,589328374592835523715018383532),(465,589327467566420409466720764038),(467,626472924476817990714052501698),(469,14315123789751604543522),(470,1974494),(496,4827778044664434791771388410921110),(497,8966189605742343676070),(498,1117027414004367540),(499,16242229475),(500,72844901899249360240484494),(515,1080944184179867760),(524,132507124932784),(525,133605831155925),(531,1080992019110232232),(532,1117020816129196200),(533,1117024664621220008),(550,4169450602750334599185),(551,2515288693821595292415957181939756),(553,40047679122201525321532061597348028559),(560,1080994218401956012),(562,1135039063399170220),(564,16175128798),(567,1058473471284658342),(576,4169450602750603296816),(604,511805285337479959051515661745160391819330),(613,1135043461982617785),(644,14351864145614343323654),(645,1589830049271136298),(647,15089887040847405711394),(648,3481969),(649,235851754471504),(652,3318037),(653,3547417),(657,3547423),(658,14647165183078376472610),(660,11031603344631304355874),(661,14942313105852063088706),(664,10883876259756947619846),(665,702641815480746012),(669,14020088512500852293692),(671,8892357587952331268290),(672,1053922586415644778),(675,15052993570294320398402),(676,27808651518889292021841934),(680,3383631),(683,3481935),(686,3383639),(688,3579082729849721765910),(691,3383643),(692,3416411),(695,9298276039463032791218),(700,4612172460519363936285),(710,1071985919098314891),(712,3481963),(717,4169450606599229603919),(718,1067476821644869837),(725,104576695564619044209549341),(727,1697925786780926012),(728,4464634536726975152184),(736,4612208489316382900253),(737,309519165923820841466545766479),(742,3383667),(744,133602609111123),(746,16617195862012035674647215093927985158),(751,9298248963432396005392),(753,1135030266030686301),(755,1121520017039089872),(757,104576031414278396255133725),(759,9150566928848098377817),(768,1135026963334570077),(794,80273610948666),(795,1080992019110232241),(796,981864992377716826),(797,1008886590141939808),(799,1878051077896093722),(801,1134987379708313724),(802,1425454),(821,309521584107542001946609549368),(823,309521584070648513799190675530),(824,111225787599529900205940815),(826,12765709898993713274909),(838,1071985916615434315),(841,74961998034795331998515350),(858,3383655),(859,3449209),(860,3088753),(861,828762948495417479),(862,15772401871),(863,4464580493530641137689),(864,4464634536726706651192),(865,13872496542763753201752),(868,4464634540575601393744),(869,69823878667341090608521391),(870,130857723322563),(871,8966117539901095993546),(877,309521583996834513706558095408),(879,3121505),(881,14899863727),(882,15101190319),(884,3514721),(886,707150362641645626),(888,3449175),(889,36574286084332233813327894),(891,2810191),(892,26599578125322072902254606),(893,8781442908839042203787),(894,2892119),(896,3416445),(897,1139544311555596466),(899,15973753039),(900,1860030631871299598),(901,1139547611231617208),(904,3579064711052628901902),(905,1085473625686343855),(907,36574175493945280184918033),(908,4169401058206027431950),(909,15503966383),(910,1292577078822649870),(911,31435871735624143372337174),(912,1044962120432017583),(914,174),(915,76473561164708137047490754),(917,130857387450534),(922,614091106047893552814687125672),(923,8781519474430888452238),(924,16711983288),(926,3383659),(927,534854176828931903333271257224),(928,3039601),(932,36574286205938771480215602),(936,1117027414004408500),(938,1139531664621740211),(939,76473708765686722736128212),(941,1515673),(943,13577366650333239574576),(944,12322934001327489499150),(945,1139547610493149365),(947,873796744135131270),(948,13872496542762007986201),(950,1058442130840731787),(952,3023201),(955,828762948898046099),(956,1121502422705299632),(959,4612172460518827057181),(961,36574175471427284195803161),(965,1657439569421631592),(968,1585329197751697487),(970,8486331036855090659496),(971,1585329197751697425),(974,13208413754460270772294),(975,950360688727310483),(976,15772475614),(977,37783212016548400826384464),(978,1121502422369616022),(979,1589832797848731696),(981,1067475718978773158),(982,1121529911972389045),(983,4169432588351825117201),(985,12618090910408166268950),(987,3579082724901046706193),(988,1121530462735163576),(989,2028384577127457100133599765872650),(990,1612380482799722594),(991,1121530462130938039),(992,1121529912375042229),(993,1071983720074961031),(996,101167352037427),(997,1139547609419415733),(1001,8781442908838572466311),(1002,1094498968963571893),(1006,1040432681274695830),(1009,15369437304),(1010,36574175471427282584936465),(1014,13577312602188029493265),(1015,52780853575704),(1016,8412584591307564245127),(1019,1085464278964977830),(1020,4847929202095150628793752051916814),(1021,71939498793112749145948328),(1025,76171219038350535755694252),(1027,13577348635934797389872),(1030,3579064710502268674062),(1031,15772401839),(1032,1080977166776803345),(1037,552179897212756986745675104394),(1039,111610900471954),(1042,12765628834750780792858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe840e0814b0fed 0x18e23681910832 0x17403180550e25 0x19a202ac001010a) (w 0x422084510af2 0x47405d865e80bb 0x1e416d817b0ca6 0x1c623680010582)) (q (w 0x91c2bc81f70cd1 0x45c0e0871303da 0x123c22081650002 0x1c4a03ac46d0322) (w 0xc7c031805d03da 0x3c4038848f00ea 0x19641a880550bf6 0x17a432a846d0322))) (q (q (w 0x40508097014e 0x18c228837c80ab 0x123c3fb831f0296 0x194a02ec46d0322) (w 0x197c38f82450e0e 0x104402e8113023a 0x64423680970922 0x1c4a031c0010caa)) (q (w 0x1cdc1d082a50366 0x14fc037832907d2 0x416c83d507ae 0x3bc23681910832) (w 0x138c0d9824680e3 0x7041a681c90e26 0x1c402e8063022e 0x28432a805501d2)))) (q (q (q (w 0xb940b28001014e 0x2c009819108da 0x1c7202ac07f010e 0x82a02ec0e104f6) (w 0xfc31a405580aa 0x11b417280010382 0x91438440638322 0x2941e386550ae2)) (q (w 0x17ec32c80f1073a 0xc7414d40718002 0xf5c29f80ab06c2 0x1c4076827f05ba) (w 0x4740e186530cbe 0xb0403c800f00d6 0x16433487f7091a 0x5840fc82470c6a))) (q (q (w 0xfa416f82b302aa 0x594000810b020e 0x64423682e50832 0x1c602a80630e26) (w 0xfc0e180ed0745 0x64423682e50c6a 0x1d6000805500c6 0x1efa03ec2730059)) (q (w 0xb84214823b06be 0x200c03e807b04da 0x1940bc814d0072 0xb9420c80ab01e2) (w 0xfc08e8117001e 0x8201cc19108da 0x138c33382ed069e 0xe405280b90caa))))) (q (q (q (q (w 0x17ec33480750cb2 0xa940d981f503ee 0x431a803f022e 0x64423682e50832) (w 0x154031871303da 0x1afa010c20b00e2 0xff42854039858e 0x156163880d0792)) (q (w 0x3c2031c06900f5 0x1c623680690e0e 0x11b40c8841907c1 0x1d610581170042) (w 0x1ac16980130c69 0xd9c32a82450ca6 0x13c425787bf06d6 0x15cc35a87010806))) (q (q (w 0x1fbc1ce83c70ae2 0x64420c820f015a 0x197c08d811308da 0x2061608001023a) (w 0x1044040834b01e1 0x19a424685fb00f2 0xacc0b081f9048e 0x1d408583e905be)) (q (w 0x594000871303da 0x82c08b846d0322 0x72404e871e80eb 0x20600085e9048a) (w 0x20432a83b90d25 0x206000865f0822 0x27415786f70661 0x195417882450392)))) (q (q (q (w 0xf402082e30702 0x1bc1e883d5001e 0x1244160807901e2 0x17a432f84190102) (w 0x206000865300b2 0x10b41ee856f0cc9 0x9ec2d5856b0b22 0x1c432980810cae)) (q (w 0x197c089846d0bf6 0x433086690eb6 0x12dc2944071812a 0x105c02a86c1028e) (w 0x1bc01c82c7005e 0x16432d86330ca6 0x1561ac80010ba6 0x12bc25884a50cc9))) (q (q (w 0xf7433240818cd2 0x10441dd84010186 0x16b424886570d6a 0x1354160838b071e) (w 0x18d404086c10b62 0x19641ac805500d6 0x25403880e501d2 0x110422a845b0cc2)) (q (w 0x78c14486670cd2 0x6f42f4815107d2 0x73c3ad83a103c2 0x46c08e865f00ea) (w 0x5940008113022e 0x14423681910832 0xa2202ac20b0042 0x10641d0845302b2)))))) (q (q (q (q (q (w 0x18d40e5846d0322 0x5ec3fb800100da 0x1b60c8846d007e 0x8410580550395) (w 0x19641e8846880e3 0x104403c85d30072 0x564246848f0e6a 0x1d6c1d081dd0bd2)) (q (w 0x1b43298071039e 0x8420c80010cce 0x1540bd87f70416 0x1543d2819108da) (w 0x71a010c0210416 0xe742d84039814a 0x84392405586b2 0xf7404484ee8043))) (q (q (w 0x4407c406d8886 0x1ab425886a880e3 0x12643a0847e80eb 0x86203cc3dd0826) (w 0x104c2694081831a 0x22618484a2810f 0x1182045c7710ebd 0x74183408d887e)) (q (w 0x9b413584e4803b 0x26e12781248123 0x10fa04fc11b02f9 0x104c03640ad88e6) (w 0x4740e2406d8962 0xddc2e884f0815f 0xf1436f853a816f 0x3060c58498817b)))) (q (q (q (w 0x17cc006801105a9 0xa92061c5f3000e 0x12ec27040c78002 0x184404e86548197) (w 0x3400a40cf8bd2 0x3560f081c4802b 0x14206bc0010cb1 0xfd426f40e78406)) (q (w 0x432940f787f2 0x894116824c81f7 0x4743d54123844e 0x4b6146843e8253) (w 0x12b209fc295089d 0xf1a0a2c19b0f3e 0x1f0c0224147871e 0x55e1ce85fe82ab))) (q (q (w 0x138a0b1c0010ca9 0x149408a417186de 0x1c042b480b6822b 0x12fc0f384e2816f) (w 0x51e167814682e7 0x5f60d481a70e25 0x102a0c2c1a90ea9 0x1d9a0c5c46f01a2)) (q (w 0x1f740e2803f05ca 0x6bc27e419d823a 0xfc40d41a18362 0x32c1378636834b) (w 0x9bc27141a78e16 0x6c63b184c5084e 0x7120e0c1990e05 0x13a0d7c1a9035e))))) (q (q (q (q (w 0x15c06e41c3822e 0x2408d81a480af 0x75618883868013 0x20442eb82c50bb9) (w 0xb3c1a786aa83c7 0xdc20f7c3c7078a 0x138c270832104de 0x3e607c81c483fb)) (q (w 0x1e42100c007001a 0x13a101c2c50f4e 0xfb426841198232 0x4400a420587e2) (w 0x6ec1004015800e 0x3e607e80f88403 0x7660ec81990071 0x19ea0aac50502a9))) (q (q (w 0x101a103c6790886 0x86e00680070022 0x17aa114c4bf09c1 0x66c07e422d8722) (w 0x198c043866681fb 0x7dc13040878cbe 0x82431742338216 0x44100423b8cd2)) (q (w 0x1cfc01c42018222 0x1fb43314241814a 0x7f60fe84fe8487 0x4400680070c71) (w 0x86e351821a8023 0x199a008c68f0021 0x76c3e5424786b2 0x562ed80148493)))) (q (q (q (w 0x92e32a83bd0ca5 0x17ba123c2470bd1 0x9361e082b90772 0x178c1dc81570d15) (w 0xe7430241578782 0x1f8c0dd424f8d5e 0x94e00086668377 0x1c208cc1090231)) (q (w 0x1e0068111000e 0x12ec38581430945 0x198c3f285d280e3 0x8e2088c6670cbe) (w 0x14041f2845d063a 0xcec110414389fe 0x2843bb42218046 0x4e40ff87788143))) (q (q (w 0xc8c0274139820e 0x4cc12042398e72 0x2941a281cb060a 0x1e54090804e8267) (w 0x90607585e08243 0x95e258834f0b81 0x9762f483510ca9 0x17a2131c4430af1)) (q (w 0x12c402a41118222 0x19a433286670bf6 0x1f202ac0010bd2 0xedc07d407d827a) (w 0x26282800881f7 0x69209ec4750339 0x106439a419d8a0a 0x1600282d0834b))))))) (q (q (q (q (q (q (w 0x45207ac0f50f75 0xfbc09f411587de 0x99639c8322827f 0x12e2133c0010ff1) (w 0x143924205840a 0x198c22685d2800b 0x9fe20987ae84d3 0xe0c1bf819b103d)) (q (w 0x8942514281895a 0xa0e0e48654844b 0xa1632b83970bf5 0x10e0fa81f90085) (w 0x1c92030c2c900c1 0xa1e0ee81090386 0xf7408987c90181 0x1b603684b10886))) (q (q (w 0x30640386b90d85 0x22a146c5af0d85 0x1a9c2f081ef059e 0x1a7c34486af0d56) (w 0x110c25880c08117 0x1a6c34c86970183 0x198a0f7c6a10d3a 0x9a433086690886)) (q (w 0x5fc0f7800104d3 0x9a20f7c18f0572 0x9a610c818f02fe 0x104c1ce82cf0f45) (w 0x1a042ff85d90886 0x11c34586850d06 0x8640c78269069e 0x4392865901c6)))) (q (q (q (w 0x11e392821903de 0x93c22680e30541 0x1a9c2f0808b0886 0x1a7c34486af0d56) (w 0x8640bf818f008e 0x408840478e4a 0x73c02a408b839e 0x77c04580e503be)) (q (w 0x36a023c04701ae 0x11c02ac11d08ea 0x11e392828701a2 0x197c2e9827f0cb1) (w 0x1962045c0010cc6 0x11a0f7c655069e 0x302023c725101e 0x1994331865f06aa))) (q (q (w 0x19842f486550cd2 0x1e2c15b40c18002 0x16d411e84770a22 0x1b0c379865304ea) (w 0x12c4209812b0cde 0x197c06781c90886 0x195433486650cc6 0x8640e780010cc2)) (q (w 0x191412980c102fe 0x11e02380ed041a 0x195c122825f0ca5 0x16b42ae87b30666) (w 0x33c1aa84b10d86 0x19a433286630cbe 0xf9c33385e90caa 0x83440786448183))))) (q (q (q (q (w 0x1912023c04704bf 0x11c3d080d100aa 0x98a023c287041a 0x198c32c85fb069e) (w 0x433086550cd2 0x7d40fc80c684c7 0xa82134c1ed04c6 0x1ba42bc87970482)) (q (w 0x93c30284f30b92 0x110c02186af0d3e 0x1a2435786ab0d4e 0x17ea021c1ed04d2) (w 0x19a4332865904ae 0x9060f680010caa 0x38c060c0010181 0x1c6c02182530482))) (q (q (w 0x10e02382870e4a 0x110c0e484b10519 0x19a433286630cbe 0x18a2120c6610caa) (w 0x4120424f8412 0x306060825303da 0x47423a872b0279 0x10c07680c10c8a)) (q (w 0x8340238213042a 0x19642bc85fa8087 0x10a023c0010cd2 0x63c04540438042) (w 0x403982a48117 0x19140c3818d042e 0x17ea039c20d0086 0x104c07284d70626)))) (q (q (q (w 0x198c32c865f0222 0x4060c6670cd2 0x1dc23e41118572 0x198405986db0886) (w 0x16d435e851b0a22 0x4ac26b86530b72 0x33c2e981c90826 0x19a4331865f0bd2)) (q (w 0x1de00086670caa 0x2ce32f82090c49 0x1da095c24f0cc5 0x73c0ef811101de) (w 0x194a039c0730432 0x19642cd81118dc6 0x198433186690886 0x91408841c98002))) (q (q (w 0x151a104c55d0666 0x1b0c16682cb096a 0x8242ca85ad08fa 0x193c32d81510a1e) (w 0x203c33084430c66 0x32425442098826 0x6cc0cc81af038e 0x7440e9820903fe)) (q (w 0x3bc06780770ba6 0xa0c20981c901d2 0x19a4331865f0bd2 0x25400086670caa) (w 0x10c1068645101e 0x14aa021c0730426 0x98c3334077859a 0x10c07180ed0002)))))) (q (q (q (q (q (w 0x1914407807303da 0x834322871b041a 0x1ef40e24043875a 0x1e42ca81950d6a) (w 0x12c41ee844308fe 0x2fc02e40738826 0x61c0c680c680bb 0x1984039865e80f3)) (q (w 0x433486650cc6 0x197a039c25302fe 0x1994331866100da 0x8ec12981ed0002) (w 0x3d2036c0730432 0x10bc40381270066 0x1cf42888401085a 0x16b42da81a30d6a))) (q (q (w 0x19ac0a880870e92 0x12c4209844307ba 0x196c330865f054a 0x433486650cc6) (w 0x75c0e7872502ca 0xce129806d03ba 0x91c23b859b0ca5 0x2a43b38659007e)) (q (w 0x7fc0e281cb01d2 0x1b63288107022e 0x17a402383590cb1 0x17432b40478002) (w 0x12bc044828480e7 0x442043c4ef09e6 0x171c288847d0592 0x11c07785d3010e)))) (q (q (q (w 0x7b403682a503f2 0xcc04a80790432 0x19a433084430826 0x11e02187250002) (w 0x16ac1bc82bf0ca5 0x195c2fd8285017e 0x1964201823d01d2 0x165438b85670d6a)) (q (w 0x5b40b588070ba6 0x110c209817f031e 0x159c33a406d8226 0x21c25485bf05e2) (w 0x7b40fa81b30bf6 0x195c028806d0432 0x11c0cc87d5038a 0x110c01980950bd2))) (q (q (w 0x1c9400086690cc2 0xb3c28940478086 0x174c32c85c9073a 0x3b40f685fb010e) (w 0x1e410c80e301d6 0x110c392804703b2 0x10c00086690cc2 0x4ac0598033012a)) (q (w 0x196412380c0808f 0xbc40df834480db 0x12bc04486570cea 0x16642b386b709a6) (w 0x1b6c403834d0b2a 0x1e62218413039e 0x30625a839f09d9 0xde203bc2cb00ed))))) (q (q (q (q (w 0x151c32b80bf04f2 0x12bc275835b0112 0x159c35b84d309ae 0x1dc23e85950b32) (w 0x110c0f881010a1e 0x60c319864f0cb6 0x304043861100f2 0x3bc07485d30bf6)) (q (w 0x110c20981cf00da 0xa940a881df0bd2 0x25402181dd03ae 0x402019c0470066) (w 0x3bc2e9818300ee 0x12d425b83590cb2 0x11fc23e84d309ae 0x171c2e285110d6e))) (q (q (w 0xa942f481510066 0x73c32d864f0c66 0x11c0ee81df03ae 0xce00084430826) (w 0x8ec01980010cc1 0x97c129812b0166 0x10e08481c28067 0x11e0fc81870431)) (q (w 0x1c92036c1dd0231 0xce01980778e36 0x17ec33080730ca5 0xce010803280e7) (w 0x166a03cc1dd0085 0xe9414040878826 0xc9413040c18612 0x20342e940c982da)))) (q (q (q (w 0x64c06780df01d6 0x197c32c8653048a 0x4ac00080510caa 0x3d60f7866681bf) (w 0x1be206fc0df0002 0x174c12282c900be 0x14432f8653019e 0x3b409581630002)) (q (w 0x141c23b80df01de 0x414141078e4a 0x11dc06f80ed020e 0x22a06fc7250a0e) (w 0xb14088408b82fe 0xa9416f81cf0f06 0x17a4333865f0cb2 0x41c0ef82de820f))) (q (q (w 0x199c0458317054a 0x1c9403c80330002 0xc5c0648506820f 0x75c08580c983ee) (w 0x41e083812a8223 0x128c32b838b06e9 0x12bc2b3808909f6 0xf2436484410ae2)) (q (w 0x194c20982c50b36 0x199c32f86610cb2 0x141c23b80950002 0x37c392880f020e) (w 0x1272044c12b0066 0x6541788113053a 0x77c01c83450396 0x17a41ee8413014a)))))))) (q (q (q (q (q (q (q (w 0x4332865f0cc2 0x203c044834d06b2 0x41e06b872501be 0x8f424e836d0809) (w 0x44e1a2834905e2 0xa92083c10704a5 0x77c071813305be 0xd341ac80010bd2)) (q (w 0x70412980d70066 0x37c4078095020e 0x4ac04480330e4a 0x23c01785308113) (w 0x94058863501e6 0x6404b80a9014e 0x17343ce84010226 0x16e42d6851b0d6a))) (q (q (w 0x193c20981b909ae 0x32415240198c66 0x59400c81cf05be 0x198433283dd00f2) (w 0x11742814019901e 0x444152875103f6 0x174c00c83d306ba 0x197432885e90bf6)) (q (w 0x1e407780ed01d2 0x2cc0008033101e 0x94c39280df0112 0x155435b82048033) (w 0x99c15683950726 0xb2402f827b004e 0x174c32b8653017e 0x19842f486110bf6)))) (q (q (q (w 0x420984770c9e 0x2cc129849309ce 0x25400c85070182 0xcc39280df101e) (w 0x22407780ed01d2 0x9640f583d88033 0x99c00283490716 0x195c03980bf012e)) (q (w 0x1844329805f0bf6 0x11840fd8142800b 0x1d5c07f859d062e 0x141d283d905d2) (w 0x141c2e9865d101e 0x1b8c32982c901d2 0x1c9406f8019069a 0x22407785d30066))) (q (q (w 0x87431f40058002 0x1cc1ca85530132 0x17c1648267055a 0xd5c1ad80bf04f6) (w 0x17ec2e986570ca6 0x196c33085e90c22 0x203c195800108ee 0x124c28380c104a6)) (q (w 0x3b40778019000a 0x37c407809501d2 0x4ac04480330e4a 0x1982002c077075a) (w 0x5340964019806e 0xbe0008656804f 0x1c9a019c4550511 0x3201bc22f08ae))))) (q (q (q (q (w 0xeba006c02b0df6 0x1eda039c22f0462 0x47c3e9407784f6 0x19e4103842e8113) (w 0x104c101408f8cfa 0x29e09b81a68133 0x89200dc01b013d 0xc94271409f844e)) (q (w 0x52c06840c183b6 0x6240448177008a 0x344207404588ea 0x32601c80f08113) (w 0x494207843501a1 0xc00580aa81bf 0xb6138802c8017 0x37a079c2c50e21))) (q (q (w 0x2aa06fc16902ce 0x432640ff8036 0x1c41d3870a820f 0xd3420885c280e3) (w 0x41a088c4e309c2 0x27419740e781ce 0xac0bd410786aa 0x6a4253402b8a0a)) (q (w 0x16c2ea41138366 0x15a42ab8675055e 0x9dc13e851f0a42 0xa1405f854901c2) (w 0x195c32d86330bf6 0x33c164805f0002 0x19a407680ef0ba6 0x198c07d80510766)))) (q (q (q (w 0x3a41da86550042 0x60409f41198002 0xddc3f6847d0726 0x9f439082f30822) (w 0x197c11e823f04ee 0x184157805b055a 0x14842b485110aae 0x193c02e80e10a3e)) (q (w 0x2fc000865b0c66 0x33a02dc05f0592 0x174a02ec3b501da 0x139c02e805b01de) (w 0x195c07485fb0232 0x1c9410586630caa 0x14400083b50766 0x20202dc02101f6))) (q (q (w 0xfc037405d83ba 0x8a2040c737022e 0x1bf43d940ed83ce 0xeaa07dc3510792) (w 0x109a08cc1f103e6 0x534056411f84de 0xb9c03d41258516 0x5c4055407d80fa)) (q (w 0x312093c4e306c6 0x16c2062c73903ca 0xb7c0e781df048e 0xe407a412d8002) (w 0x4057808b048e 0xc5c38981ad0267 0x409682a50342 0xe2c27e84af00ba)))))) (q (q (q (q (q (w 0x7740ce412d8a02 0x53a09bc18d022e 0xfc0bb819d0d9a 0x14140c6811703ba) (w 0x1fec1088200827f 0x7dc06341438a0a 0x4b40fd813f03f6 0x10c04f819c825b)) (q (w 0x50c0c6811703ba 0xfdc0fd84f703ee 0x5438b80c28287 0x6440c781df0436) (w 0x14143fd820102fe 0x10cc06d808a802b 0x28c054801b0572 0x72c18b805d0a0a))) (q (q (w 0x50c38981ad0466 0x6e0eb81c5025a 0x1ac051c1e30901 0x110400d80f90eda) (w 0x12c18b818f02fe 0x50c38981ad0466 0x7140c2838b025a 0x50c389812b03ae)) (q (w 0x194200dc1d7025a 0x23200dc01b0002 0x141411382230456 0x6dc27a8056811b) (w 0x71c078808300fe 0x15e07c81970142 0xc5c15181850265 0x17400a81d70e26)))) (q (q (q (w 0x4b40a183f70882 0xec06e80c880ff 0x2b42c68125077e 0x13040da83e7004e) (w 0x3c2013c50509fe 0x13d40db80d9016a 0x28a013c1c7004e 0x6141f3838b024a)) (q (w 0x1fc23080270332 0x23402b811d02fe 0x6c08d871302ce 0x540eb8317031e) (w 0x50c1fb844100ba 0x75c389812b025a 0x17422083f7002a 0x17a200ac12d0286))) (q (q (w 0x432f85d30fca 0xb7c0e784590256 0x91c04386528037 0x4013c65f0cc6) (w 0x77c0bc801b00d2 0x61c22c812902b2 0x4b4220801505be 0x67200ac2530a0a)) (q (w 0x45c0ee80430246 0xee063801b831a 0x8f408e83e30315 0x104420980f30cbe) (w 0x15e28287ed00be 0xbe433281990265 0x198402b824b020e 0x5fc33182cf0ebe))))) (q (q (q (q (w 0x86438985e90ba6 0x75c0fa80e301ca 0x14442b8855d0076 0x19a41c783c50aee) (w 0x191400a82530002 0x864389808a80af 0x75c0cc8113015e 0x96c412811480d3)) (q (w 0x7cc125812f0526 0xbdc2d884d109da 0x199425880bd05f2 0x2fc178837900d2) (w 0x67c02b85fb0cea 0x159c319864f0076 0x1adc2b987010ae2 0x19a41c783c50aea))) (q (q (w 0x191400a82530002 0x26202bc0010c22 0x198c10c865f02fe 0x29401081a90fba) (w 0x91c07a824b0072 0x19a41c78057069e 0x94c01d81d70002 0x6201cc645002a)) (q (w 0x56c2e9806f00ee 0x86430880eb02c2 0x92c0ef86bb077a 0x14141a7824701ea) (w 0x19a41c7818704a6 0x640374057802a 0x3ac0b0815b045a 0x1aec02382190bf6)))) (q (q (q (w 0x92c0c3850503be 0x6632a8611077a 0x8b41bc868d0cc1 0x11c10c85fb017e) (w 0x184412581870a0a 0x4a422a802680d3 0x9d40a5843d0882 0x2fc11683790cc2)) (q (w 0x1e0c33140278a0a 0x5dc08e865f0066 0xb1c03b86610296 0x9c2fd80e50ba6) (w 0x642f48069039e 0x195412583bd0c22 0x24a00cc1870a0a 0x12dc17d81010a32))) (q (q (w 0x41c01280b1096a 0x174c2f480cf0ed2 0x11c07280e3039e 0x18cc32d8151019a) (w 0x1adc2ae857d0a36 0x159c00c832b0aea 0x19a41c783c50ae2 0x46405b40258c8a)) (q (w 0x142410f8219037a 0xc4331815b0056 0x3840108059002e 0x14142f480cf0666) (w 0x196c0c3810d0216 0x2fc19586330c9e 0x2dc03580fc802f 0x1aec10c81ed02b6))))))) (q (q (q (q (q (q (w 0xbec332801703be 0x2fc33a837905f2 0x14141df80250bf6 0x148c2b98651030e) (w 0x15d435b855d0afa 0x15c42b380190656 0x19a41c78057078a 0x5412983730072)) (q (w 0x5e00086110c8a 0x3d4331824501e5 0x432f86550ca6 0x5840ad81a500b2) (w 0x5400d85050432 0x661dc83bb030e 0x194c06782450ac1 0x62012c65f0caa))) (q (q (w 0x407a802503be 0x6601783b90776 0x8f404780f30255 0x135c208840d091a) (w 0x15c42ba873d0d6e 0x77c1ed824d078a 0x5540a0814b039e 0xac0bb819d00b2)) (q (w 0x64094811d0e56 0x141401783bb0772 0x61c086810b04a6 0x8d41484019802a) (w 0x129c04184cb070e 0x9e186819b039a 0xf24160848f03c5 0x104426b86b70aea)))) (q (q (q (w 0x73c033801f0e42 0x474282872b033a 0xee40138044803f 0x40c03780e50c02) (w 0xfc094838b003e 0x5dc0a5872b033a 0x47401581870a0a 0xba00fc10b021a)) (q (w 0x77c126801f0776 0x14143958187033a 0x1e0c2f4401f823a 0x198c0e781df03c6) (w 0x197c010804701ca 0xe7400f83bb0bf6 0x5c33480190cae 0x40b2801504a6))) (q (q (w 0x174c03186528033 0x1e5c3c8809104e6 0x172414786e902ba 0x12bc2e084f1069a) (w 0x841ce804d0cc6 0x7b40af86690bf6 0xb7c023813d033a 0x194400c81e10ef2)) (q (w 0x6606b81870002 0x1db40cc80d100a9 0x75c08e80af0182 0x195c1dc80f4803f) (w 0x5c013c0010116 0x6a4069834304a6 0x71c3ee817d035a 0xae0eb80d702ca))))) (q (q (q (q (w 0x94c00b8191004d 0x1952013c0d702ca 0x433186530326 0xc6000825c805f) (w 0x194c2fd839d0405 0x104400086630cd2 0xd34018828f01c6 0x35c1dd83b9005e)) (q (w 0x25c013819102fe 0x19d42fd402f8056 0x15c42f4856701c6 0xbe4167814701f6) (w 0x195c2e986110caa 0x433186650cd2 0x1eb418787c08063 0x64404b80d70062))) (q (q (w 0x1da018c02b031e 0x18443298661071e 0x433486570ba6 0x3041f381670052) (w 0xef419e83390f5a 0x64282802f0062 0x9c0c7819101ae 0x2e40fe40298056)) (q (w 0xbe12484c50672 0x9c01780290165 0x9e01581d7042a 0x2ec075802103c5) (w 0xeec1ce8653004a 0x195c32a80f50bf6 0x59400b80010cd2 0x8640fa80b301ae)))) (q (q (q (w 0xac04b8027062e 0x84128402583ae 0x8640d981af004a 0x2f2012c1d7004e) (w 0x5c34a8691049a 0x55c08987bf04a6 0xee419e8339014a 0x7d40d980250656)) (q (w 0x9c18b821903da 0xac0eb80d702ca 0x8d415181d4804b 0x3441df843d08ca) (w 0x1540b4806b0082 0x30400f803d002a 0x1aec05280b9020a 0xac08480d70032))) (q (q (w 0x1cac09e81910096 0x2bc0cc811d0a0a 0x1d2013c1d7004a 0x78c36485df0f5e) (w 0xae421581e90136 0xa620880d704a6 0x432982430ba5 0x78c1e485770a22)) (q (w 0xd341b882ef01be 0x13f401487bf083e 0x103c2088433086a 0x7401181530e42) (w 0x35c055800b01fe 0x12c08786cb0212 0x6640d6819102fe 0x63c0158027015e)))))) (q (q (q (q (q (w 0x474282872b027a 0x372005c1d7004a 0x7c01e8073006a 0x30408280150856) (w 0xd0419c80a90e42 0x9c078800b0772 0x12c0c8818f0356 0x1cac09e80af0d96)) (q (w 0x14140158025023a 0x75c087810901ae 0x78406282008017 0x20200fc00b0032) (w 0x50c0ff800901ca 0x80402e818d027e 0x141426781e10fc6 0x6c0084023877a))) (q (q (w 0xee40118015002e 0x2c06b801902ca 0x6400a803a8023 0x2aa00ac00b01ae) (w 0x240e5801301c6 0x4fc09b814303fe 0x7c02e818d022e 0x2c008801503c2)) (q (w 0x2e39280098032 0x4609880a7009d 0x11dc37280090a0d 0x39c10587250ca6) (w 0x9bc0ae40138002 0x6640b980ed01aa 0x5e1dc86ce802b 0x4ea00cc237006d)))) (q (q (q (w 0x8ac00c401b81ee 0x7e0ed81b08033 0x12011c00b0009 0x42002c02300b6) (w 0x46084800503c2 0x78421080cb00d9 0x1c0e24023800a 0x78426787e30376)) (q (w 0x8c0084007800a 0x53c0ba84788023 0xc00e85070032 0x27c09387b906c2) (w 0x72c02780850976 0x1f8c00982a901aa 0x1c01181e1099e 0x143bc81fb062e))) (q (q (w 0x9bc03883708033 0x32c20d81cb0172 0x1e408b80950e16 0xb7c40780070046) (w 0x140f084cf0fc6 0x88423a80888047 0x4243e5801f0332 0x72c06a80130552)) (q (w 0x27a012c00503c2 0x4e2011c0230976 0x9b400d8427002a 0x139400982a905d2) (w 0x95200dc00503c2 0x11f41c581830736 0x12bc20883d90fda 0xc543df84e50036))))) (q (q (q (q (w 0xcd4199834d06a6 0x154438086f10b2a 0x91403085530aaa 0x19a402d81e1013a) (w 0xf043f780e90bf6 0x193c3198005041e 0x174c02f82c90cbe 0x14400980ef0002)) (q (w 0xa64078660804f 0x179c1c587a30886 0x139400d84af0822 0x9c32a83630f7e) (w 0x16c33485d30592 0x140f080010e4a 0x4ac00980e901de 0x1c9402d871a8037))) (q (q (w 0x1c9200dc01b004f 0x1de40fd8007022e 0x1400d8019062e 0x1c16f81208033) (w 0x7840d38011003e 0x6c00c801f800a 0x8c0214019804e 0x7ec00580070e4a)) (q (w 0x140f08779062e 0x94003401b8032 0xb7c08e8009101e 0x4400c800503c2) (w 0x46392801b003e 0x1c9400c8009101d 0x30408f84e08037 0x78411c8079035a)))) (q (q (q (w 0x64004871b0022 0x7e00280d50e4a 0x1fc4011c3010ef1 0x133c3f1801d0036) (w 0x1c6c00f801503c2 0x1439280190012 0x7601180048037 0x14ca011c1870585)) (q (w 0x743bf806f01ca 0x150416284430046 0x18ec3218635080e 0x5400d880f01f2) (w 0x3540e58085003e 0x140f080130552 0x64004871b0022 0x7840a2401b8e4a))) (q (q (w 0x110c3bf401d800a 0x150431a8533058a 0x7431d8643080e 0x4c00a8007008e) (w 0x45c008800503c2 0x1c6c04a801b0236 0x5639280190012 0x99412881b30269)) (q (w 0x64004871b002a 0x784008801b0e4a 0x1c94004880f000a 0x6406b40158032) (w 0xe3c03b80288037 0x4433487250cae 0x19c200ec6110026 0x154427285950822))))))))) (q (q (q (w 0x4c38c8761069a 0x17ea00fc00503c2 0xe2c1ce83850dda 0xb5c2b9402386e6) (w 0x9d401183c70222 0x203c3308443003e 0x174c308805f003a 0x1c9400086630cd2)) (q (w 0x4c154801b03c6 0xc008800503c2 0x600c800b002a 0xa641b880170091) (w 0xb403d826b053e 0x5bc029807d051e 0x8e40068007097a 0x1f8c12881170366))) (q (q (w 0xc0088019099e 0x1de400a8065001e 0x7840c780eb01ca 0x7fa001c001000a) (w 0xc0d781750292 0x63c032877901ca 0x400a8011000a 0x2438d40018e4a)) (w 0x8400080190e4a 0xe70416 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h79 h80 h93 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 (R u31 Z1557 31) 63),(R (R Z2616 u55 55) u59 59),Z3951⟩,⟨(R u65 Z440 65),Z1882,(R (R Z2883 u55 55) u64 64),Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),Z2088,(R (R Z3227 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,Z2324,Z3784,Z1198⟩⟩,⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1689 65) 98),Z2682,(R Z3973 u79 79)⟩,⟨Z541,(R u98 Z1943 98),Z2958,Z4140⟩,⟨Z966,(R u98 Z2154 98),Z3464,Z966⟩,⟨(R u18 Z1290 18),Z2356,Z3833,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1752,Z2753,Z4014⟩,⟨Z628,Z2011,Z2998,Z628⟩,⟨Z1023,Z2214,Z3633,Z1023⟩,⟨Z1375,Z2435,Z3874,Z1375⟩⟩,⟨⟨Z310,Z1824,Z2802,(R Z4060 u93 93)⟩,⟨(R (R Z746 u16 16) u47 47),Z2053,(R (R Z3119 u123 123) u128 128),(R (R Z746 u16 16) u47 47)⟩,⟨(R u82 Z1120 82),Z2254,Z3719,(R u82 Z1120 82)⟩,⟨Z1427,Z2513,Z3916,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 (R u31 Z1569 31) 63),(R Z2642 u123 123),(R Z3961 u79 79)⟩,⟨(R u65 Z449 65),Z1892,Z2901,Z4122⟩,⟨(R u82 Z907 82),Z2102,Z3317,(R u82 Z907 82)⟩,⟨Z1211,(R Z2328 u125 125),Z3791,Z1211⟩⟩,⟨⟨Z187,(R u34 (R Z1729 u2 2) 34),Z2697,(R Z3977 u79 79)⟩,⟨Z558,Z1958,(R Z2962 u123 123),Z4162⟩,⟨(R u18 Z972 18),Z2166,Z3491,(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),Z2367,Z3848,(R u82 Z1319 82)⟩⟩,⟨⟨Z244,Z1765,Z2768,Z4027⟩,⟨(R (R Z667 u79 79) u93 93),Z2021,Z3015,(R (R Z667 u79 79) u93 93)⟩,⟨Z1052,(R Z2221 u123 123),Z3652,Z1052⟩,⟨(R Z1391 u123 123),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3878,(R Z1391 u123 123)⟩⟩,⟨⟨Z336,(R u98 Z1829 98),(R u127 Z2837 127),(R Z4064 u93 93)⟩,⟨(R u80 Z819 80),Z2060,Z3195,(R u80 Z819 80)⟩,⟨Z1158,Z2261,Z3735,Z1158⟩,⟨Z1452,Z2539,(R Z3924 u93 93),Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1643,Z2647,(R (R Z3965 u79 79) u93 93)⟩,⟨Z471,Z1901,(R Z2910 u128 128),Z4130⟩,⟨(R u82 (R Z916 u66 66) 82),Z2114,Z3335,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2333,Z3806,Z1217⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3982⟩,⟨(R Z588 u16 16),Z1985,Z2966,(R Z588 u16 16)⟩,⟨(R u82 Z997 82),(R Z2194 u59 59),Z3505,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z2380,Z3860,(R u82 Z1329 82)⟩⟩,⟨⟨Z263,Z1780,Z2781,(R Z4052 u93 93)⟩,⟨(R Z694 u16 16),Z2039,(R (R Z3092 u59 59) u64 64),(R Z694 u16 16)⟩,⟨Z1076,Z2230,Z3680,Z1076⟩,⟨Z1410,(R u80 Z2470 80),Z3899,Z1410⟩⟩,⟨⟨Z353,(R u98 Z1840 98),(R u127 Z2846 127),Z4094⟩,⟨(R u80 (R Z825 u79 79) 80),Z2064,(R (R Z3200 u61 61) u64 64),(R u80 (R Z825 u79 79) 80)⟩,⟨Z1171,Z2271,Z3758,Z1171⟩,⟨Z1519,(R u34 (R u18 Z2561 18) 34),Z3931,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1654 u95 95) u128 128),Z2664,(R Z3969 u79 79)⟩,⟨Z513,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z4136⟩,⟨Z952,(R u98 Z2145 98),Z3418,Z952⟩,⟨Z1265,Z2341,Z3828,Z1265⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1742 98),(R Z2748 u125 125),Z3998⟩,⟨(R u80 Z598 80),Z2006,Z2990,(R u80 Z598 80)⟩,⟨(R u82 Z1009 82),Z2203,Z3582,(R u82 Z1009 82)⟩,⟨Z1341,(R u127 Z2420 127),Z3864,Z1341⟩⟩,⟨⟨Z300,Z1795,Z2794,(R Z4056 u93 93)⟩,⟨(R u80 Z710 80),Z2045,Z3111,(R u80 Z710 80)⟩,⟨(R u82 Z1109 82),Z2242,Z3686,(R u82 Z1109 82)⟩,⟨Z1423,(R Z2482 u128 128),Z3907,Z1423⟩⟩,⟨⟨(R u80 Z388 80),Z1860,Z2855,Z4109⟩,⟨(R u82 (R u65 Z859 65) 82),Z2076,Z3222,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1179 u95 95),(R (R Z2300 u47 47) u61 61),Z3762,(R Z1179 u95 95)⟩,⟨Z1540,(R u98 (R u82 Z2587 82) 98),Z3942,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u31 Z1563 31) 63),(R (R Z2619 u55 55) u59 59),Z3952⟩,⟨(R u65 Z443 65),Z1886,(R (R Z2884 u55 55) u64 64),Z4119⟩,⟨(R u82 Z902 82),Z2091,(R Z3229 u128 128),(R u82 Z902 82)⟩,⟨Z1201,(R Z2325 u125 125),Z3786,Z1201⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1692 65) 98),Z2691,(R Z3974 u79 79)⟩,⟨Z546,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z4146⟩,⟨Z967,(R u98 Z2157 98),Z3467,Z967⟩,⟨(R u18 Z1293 18),Z2357,Z3835,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1754,Z2755,Z4016⟩,⟨Z651,Z2018,Z3003,Z651⟩,⟨Z1027,(R Z2217 u123 123),Z3635,Z1027⟩,⟨Z1381,(R (R Z2456 u47 47) u64 64),Z3875,Z1381⟩⟩,⟨⟨Z320,(R u98 Z1826 98),Z2804,(R Z4061 u93 93)⟩,⟨(R u80 Z815 80),Z2054,(R (R Z3120 u123 123) u128 128),(R u80 Z815 80)⟩,⟨Z1126,Z2255,Z3721,Z1126⟩,⟨Z1429,Z2525,Z3917,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 (R u31 Z1572 31) 63),(R Z2644 u123 123),(R Z3962 u79 79)⟩,⟨(R u65 Z450 65),Z1894,Z2904,Z4123⟩,⟨(R u82 Z910 82),Z2103,Z3318,(R u82 Z910 82)⟩,⟨Z1212,Z2329,Z3792,Z1212⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1731 98),Z2699,(R Z3978 u79 79)⟩,⟨(R Z560 u79 79),(R (R Z1979 u47 47) u55 55),(R Z2963 u125 125),Z4163⟩,⟨(R u18 Z973 18),Z2170,Z3495,(R u18 Z973 18)⟩,⟨(R u82 Z1322 82),Z2368,Z3854,(R u82 Z1322 82)⟩⟩,⟨⟨Z249,Z1766,Z2769,(R Z4034 u93 93)⟩,⟨(R (R Z668 u79 79) u93 93),Z2027,Z3016,(R (R Z668 u79 79) u93 93)⟩,⟨Z1053,(R Z2222 u123 123),Z3661,Z1053⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2461 u16 16) u64 64),Z3879,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z342,(R u98 Z1836 98),(R u127 Z2840 127),Z4084⟩,⟨(R u80 Z820 80),Z2061,Z3196,(R u80 Z820 80)⟩,⟨Z1161,Z2265,Z3738,Z1161⟩,⟨(R Z1472 u61 61),(R u34 (R u18 Z2551 18) 34),Z3927,(R Z1472 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u80 Z1644 80),Z2652,(R Z3966 u79 79)⟩,⟨(R Z484 u2 2),(R u34 Z1911 34),Z2912,Z4131⟩,⟨Z917,Z2115,Z3337,Z917⟩,⟨Z1228,Z2336,Z3813,Z1228⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1737 98),Z2733,(R Z3985 u93 93)⟩,⟨(R Z590 u16 16),Z1991,Z2968,(R Z590 u16 16)⟩,⟨(R u82 Z999 82),(R (R Z2195 u47 47) u59 59),Z3517,(R u82 Z999 82)⟩,⟨(R u82 Z1332 82),(R u127 Z2411 127),Z3861,(R u82 Z1332 82)⟩⟩,⟨⟨Z276,Z1789,Z2782,(R Z4053 u93 93)⟩,⟨(R Z695 u16 16),Z2040,(R (R Z3093 u59 59) u64 64),(R Z695 u16 16)⟩,⟨(R u82 Z1103 82),Z2232,Z3682,(R u82 Z1103 82)⟩,⟨Z1414,(R u80 Z2474 80),(R Z3902 u93 93),Z1414⟩⟩,⟨⟨Z356,(R u98 Z1841 98),(R u127 Z2847 127),Z4096⟩,⟨(R u18 (R u1 Z833 1) 18),Z2065,(R (R Z3201 u61 61) u64 64),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1174,Z2276,Z3759,Z1174⟩,⟨Z1520,(R u98 (R u82 Z2577 82) 98),Z3933,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1666 1) 34),Z2665,(R Z3970 u79 79)⟩,⟨Z516,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z4137⟩,⟨Z960,(R u98 Z2148 98),Z3439,Z960⟩,⟨Z1277,Z2343,Z3829,Z1277⟩⟩,⟨⟨(R u65 Z227 65),(R u98 (R Z1745 u66 66) 98),Z2749,Z4000⟩,⟨Z615,Z2007,Z2992,Z615⟩,⟨(R u82 Z1011 82),Z2205,Z3596,(R u82 Z1011 82)⟩,⟨Z1355,(R u127 Z2422 127),Z3866,Z1355⟩⟩,⟨⟨Z307,(R u34 Z1801 34),Z2795,(R Z4057 u93 93)⟩,⟨(R u80 Z713 80),Z2047,Z3112,(R u80 Z713 80)⟩,⟨(R u82 Z1113 82),Z2243,Z3697,(R u82 Z1113 82)⟩,⟨Z1424,Z2488,Z3911,Z1424⟩⟩,⟨⟨Z402,Z1866,Z2859,Z4110⟩,⟨(R u82 (R u65 Z862 65) 82),Z2077,(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1180 u95 95),(R (R Z2302 u47 47) u61 61),Z3763,(R Z1180 u95 95)⟩,⟨Z1541,Z2594,(R Z3945 u93 93),Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u31 Z1566 31) 63),(R (R Z2620 u55 55) u59 59),Z3959⟩,⟨(R u65 Z446 65),Z1887,Z2891,Z4120⟩,⟨(R u82 Z903 82),Z2093,(R u127 Z3260 127),(R u82 Z903 82)⟩,⟨Z1203,(R Z2326 u125 125),Z3787,Z1203⟩⟩,⟨⟨Z158,(R u98 (R u65 Z1694 65) 98),Z2695,(R Z3975 u79 79)⟩,⟨Z548,(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z4150⟩,⟨Z970,(R u98 Z2160 98),Z3488,Z970⟩,⟨(R u18 Z1303 18),Z2358,Z3837,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1763,Z2757,(R Z4018 u93 93)⟩,⟨Z653,Z2019,Z3004,Z653⟩,⟨Z1039,(R Z2219 u123 123),Z3639,Z1039⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3876,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u98 Z1827 98),Z2805,(R Z4062 u93 93)⟩,⟨(R u80 Z817 80),Z2055,(R (R Z3122 u123 123) u128 128),(R u80 Z817 80)⟩,⟨Z1129,Z2257,Z3722,Z1129⟩,⟨Z1430,Z2537,(R Z3919 u79 79),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R u31 Z1573 31) 63),(R Z2645 u123 123),(R Z3963 u79 79)⟩,⟨(R u65 Z452 65),Z1898,(R Z2907 u128 128),Z4124⟩,⟨(R u82 Z912 82),Z2109,Z3325,(R u82 Z912 82)⟩,⟨Z1213,Z2331,Z3801,Z1213⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1732 98),(R (R Z2721 u55 55) u61 61),(R Z3979 u79 79)⟩,⟨Z565,(R (R Z1982 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4164⟩,⟨(R u18 Z981 18),(R (R Z2191 u47 47) u59 59),Z3496,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),Z2369,Z3858,(R u82 Z1323 82)⟩⟩,⟨⟨Z261,Z1777,Z2776,(R Z4050 u93 93)⟩,⟨Z671,Z2030,Z3017,Z671⟩,⟨Z1065,Z2223,Z3665,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R u80 Z2465 80),Z3881,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z345,(R u98 Z1837 98),(R u127 Z2841 127),Z4086⟩,⟨(R u80 Z822 80),Z2062,(R (R Z3198 u61 61) u64 64),(R u80 Z822 80)⟩,⟨Z1162,Z2266,Z3741,Z1162⟩,⟨Z1500,(R u34 (R u18 Z2557 18) 34),Z3929,Z1500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u80 Z1646 80),Z2655,(R Z3967 u79 79)⟩,⟨(R Z510 u66 66),(R u34 Z1922 34),Z2920,Z4132⟩,⟨Z938,(R u34 Z2119 34),Z3339,Z938⟩,⟨Z1235,Z2338,Z3826,Z1235⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1739 98),Z2745,(R Z3986 u93 93)⟩,⟨(R u80 Z592 80),Z1993,Z2977,(R u80 Z592 80)⟩,⟨(R u82 Z1000 82),(R (R Z2196 u47 47) u59 59),Z3524,(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),(R u127 Z2414 127),Z3862,(R u82 Z1334 82)⟩⟩,⟨⟨Z283,Z1792,Z2783,(R Z4054 u93 93)⟩,⟨(R Z697 u16 16),Z2042,(R (R Z3094 u59 59) u64 64),(R Z697 u16 16)⟩,⟨(R u82 Z1107 82),Z2233,Z3683,(R u82 Z1107 82)⟩,⟨Z1415,(R u80 Z2476 80),Z3905,Z1415⟩⟩,⟨⟨Z369,Z1852,(R u127 Z2850 127),Z4100⟩,⟨(R u18 (R u1 Z836 1) 18),Z2067,Z3220,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R (R Z2297 u47 47) u61 61),Z3760,(R Z1176 u95 95)⟩,⟨Z1538,(R u98 (R u82 Z2583 82) 98),Z3938,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1668 1) 34),Z2678,(R Z3971 u79 79)⟩,⟨Z519,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z4138⟩,⟨Z961,(R u98 Z2151 98),Z3458,Z961⟩,⟨(R Z1286 u93 93),Z2345,Z3830,(R Z1286 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1746,(R Z2750 u125 125),Z4008⟩,⟨Z618,Z2009,Z2994,Z618⟩,⟨(R u82 Z1012 82),Z2209,Z3620,(R u82 Z1012 82)⟩,⟨Z1369,(R u127 Z2425 127),Z3868,Z1369⟩⟩,⟨⟨Z308,(R u34 Z1803 34),Z2799,(R Z4058 u93 93)⟩,⟨Z722,Z2051,Z3117,Z722⟩,⟨(R u82 Z1115 82),Z2250,Z3716,(R u82 Z1115 82)⟩,⟨Z1425,Z2499,Z3914,Z1425⟩⟩,⟨⟨Z406,Z1867,(R (R Z2880 u55 55) u64 64),Z4113⟩,⟨(R u82 (R u65 Z864 65) 82),Z2080,(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1181 u95 95),Z2309,Z3764,(R Z1181 u95 95)⟩,⟨Z1542,Z2597,Z3948,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u31 Z1568 31) 63),Z2630,Z3960⟩,⟨(R u65 Z447 65),Z1888,Z2897,Z4121⟩,⟨(R u82 Z906 82),Z2100,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z906 82)⟩,⟨Z1210,(R Z2327 u125 125),Z3789,Z1210⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1695 65) 98),Z2696,(R Z3976 u79 79)⟩,⟨Z554,Z1955,(R (R Z2961 u123 123) u125 125),Z4160⟩,⟨(R u18 Z971 18),(R u98 Z2163 98),Z3489,(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),Z2363,Z3839,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1764,Z2767,Z4021⟩,⟨(R (R Z665 u79 79) u93 93),Z2020,Z3007,(R (R Z665 u79 79) u93 93)⟩,⟨Z1044,(R Z2220 u123 123),Z3641,Z1044⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3877,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z332,(R u98 Z1828 98),(R u127 Z2834 127),(R Z4063 u93 93)⟩,⟨(R u80 Z818 80),Z2057,Z3177,(R u80 Z818 80)⟩,⟨Z1156,Z2259,Z3733,Z1156⟩,⟨Z1433,Z2538,Z3921,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1606,(R Z2646 u123 123),(R Z3964 u79 79)⟩,⟨Z460,Z1900,(R Z2909 u128 128),Z4126⟩,⟨(R u82 Z914 82),Z2112,Z3328,(R u82 Z914 82)⟩,⟨Z1216,Z2332,Z3803,Z1216⟩⟩,⟨⟨Z194,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),(R Z3980 u79 79)⟩,⟨Z568,(R (R Z1983 u47 47) u55 55),Z2965,Z4167⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),Z3500,(R u18 Z985 18)⟩,⟨(R u82 Z1325 82),Z2376,Z3859,(R u82 Z1325 82)⟩⟩,⟨⟨Z262,Z1779,Z2778,(R Z4051 u93 93)⟩,⟨(R Z692 u16 16),Z2031,Z3071,(R Z692 u16 16)⟩,⟨(R Z1074 u93 93),Z2229,Z3677,(R Z1074 u93 93)⟩,⟨Z1394,(R u80 Z2468 80),(R Z3897 u79 79),Z1394⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1839 98),(R u127 Z2843 127),Z4090⟩,⟨(R u80 Z823 80),Z2063,(R (R Z3199 u61 61) u64 64),(R u80 Z823 80)⟩,⟨Z1168,Z2268,Z3756,Z1168⟩,⟨Z1510,(R u34 (R u18 Z2560 18) 34),Z3930,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u80 Z1649 80),Z2656,(R Z3968 u79 79)⟩,⟨Z512,Z1929,(R (R Z2933 u59 59) u61 61),Z4135⟩,⟨Z948,(R u34 Z2126 34),Z3341,Z948⟩,⟨Z1264,Z2339,Z3827,Z1264⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1740 98),(R Z2747 u125 125),Z3992⟩,⟨(R u80 Z596 80),Z2005,Z2978,(R u80 Z596 80)⟩,⟨(R u82 Z1007 82),Z2200,Z3546,(R u82 Z1007 82)⟩,⟨Z1337,(R u127 Z2416 127),Z3863,Z1337⟩⟩,⟨⟨(R Z296 u66 66),Z1794,Z2787,(R Z4055 u93 93)⟩,⟨(R u80 Z700 80),Z2043,(R (R Z3096 u59 59) u64 64),(R u80 Z700 80)⟩,⟨(R u82 Z1108 82),Z2239,Z3684,(R u82 Z1108 82)⟩,⟨Z1421,(R u80 Z2479 80),Z3906,Z1421⟩⟩,⟨⟨Z372,Z1854,(R u127 Z2852 127),Z4102⟩,⟨(R u18 (R u1 Z840 1) 18),Z2070,Z3221,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1177 u95 95),(R (R Z2299 u47 47) u61 61),Z3761,(R Z1177 u95 95)⟩,⟨Z1539,(R u98 (R u82 Z2586 82) 98),(R Z3940 u79 79),Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1669 1) 34),Z2681,(R Z3972 u79 79)⟩,⟨Z521,(R u98 Z1942 98),Z2948,Z4139⟩,⟨Z962,(R u98 Z2152 98),Z3462,Z962⟩,⟨Z1288,Z2348,Z3831,Z1288⟩⟩,⟨⟨(R u65 Z232 65),Z1751,(R Z2752 u125 125),Z4010⟩,⟨Z622,Z2010,Z2995,Z622⟩,⟨Z1021,Z2211,Z3632,Z1021⟩,⟨Z1370,(R Z2430 u79 79),Z3873,Z1370⟩⟩,⟨⟨Z309,(R u34 Z1810 34),Z2801,(R Z4059 u93 93)⟩,⟨(R u31 Z741 31),Z2052,(R (R Z3118 u123 123) u128 128),(R u31 Z741 31)⟩,⟨(R u82 Z1119 82),Z2252,Z3718,(R u82 Z1119 82)⟩,⟨Z1426,Z2511,Z3915,Z1426⟩⟩,⟨⟨(R u65 Z434 65),Z1875,(R (R Z2881 u55 55) u64 64),Z4115⟩,⟨(R u82 (R u65 Z866 65) 82),Z2083,(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R Z2323 u125 125),Z3765,Z1182⟩,⟨(R Z1551 u93 93),(R (R Z2615 u55 55) u59 59),Z3950,(R Z1551 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
