import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 13825671192) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 15906513101) (lf 1695919)) (node (node (lf 927837190414786698) (lf 15033811040) (lf 927837190414786698) (lf 927837190414786698)) (lf 12685058227) (lf 16443482325) (lf 68727329366109)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 33539064487963) (lf 121510733439179) (lf 3326259)) (node (lf 1335331) (lf 1745097) (lf 827491) (lf 3539307))) (node (node (node (lf 13355786375) (lf 12885426206) (lf 13355786375) (lf 13355786375)) (lf 11745452199) (lf 6510223377) (lf 1666395641519685682)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 1396146124410372118) (lf 118761685926086) (lf 1056893)) (node (node (lf 14698111123) (lf 128657893703776) (lf 14698111123) (lf 14698111123)) (lf 1548349) (lf 12839492372788973043788) (lf 3440961)) (node (lf 1482925) (lf 118211393151111) (lf 128108608643271) (lf 3309941))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (lf 106114751733905) (lf 63228026216531) (lf 112434528969722038816768052)) (node (node (lf 30238650343447) (lf 13825998912) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 66526963769417) (lf 3350935)) (node (node (lf 990895282853200020) (lf 136354877866086) (lf 990895282853200020) (lf 990895282853200020)) (lf 12685107373) (lf 16980353237) (lf 3244369)) (node (lf 6715398561535624495238) (lf 14564335817) (lf 1925227) (lf 3383707))) (node (node (node (lf 11610988683) (lf 15436374118) (lf 11610988683) (lf 11610988683)) (lf 133603213615283) (lf 1089990970954121427) (lf 66528306077753)) (node (node (lf 118209782145159) (lf 16643981379) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184567) (lf 123709622395033) (lf 3178789)) (node (lf 53328528793617) (lf 11806492703664571351072) (lf 106390194929471083827036192) (lf 3318163)) (node (lf 15637881001) (lf 120410416439435) (lf 68726792478765) (lf 123154966773776)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 15906480269) (lf 7315529777)) (node (node (lf 79724190736521) (lf 15704899690) (lf 79724190736521) (lf 79724190736521)) (lf 12416622741) (lf 1761367) (lf 14020102025498287898684)) (node (node (lf 7969822190145161576596) (lf 138552827412566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414163272303001626) (lf 120960977617098) (lf 3506487)) (node (lf 811043) (lf 1876181) (lf 1876195) (lf 3408241))) (node (node (node (lf 11208417415) (lf 14630469662) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 123709085573321) (lf 134156727894194)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 118761685827734) (lf 8658034785)) (node (node (lf 120409073868947) (lf 15435874405) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 139103322218715) (lf 3178821)) (node (lf 1368103) (lf 1035945575462789254) (lf 8121032807) (lf 3408249))) (node (node (node (lf 2885902347) (lf 12886237248) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 102157552558725185994768402) (lf 136905641320661)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023605) (lf 136903762043093) (lf 3547567)) (node (node (lf 18144022454295) (lf 138554169589866) (lf 18144022454295) (lf 18144022454295)) (lf 139101174472885) (lf 6510338079) (lf 3342675)) (node (lf 3288670247) (lf 14564270217) (lf 1630362445917274154) (lf 3506559))) (node (node (node (lf 918828891648401546) (lf 16241680498) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213598867) (lf 5973385299) (lf 13872528070710125199416)) (node (node (lf 963870386017198214) (lf 15034073184) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115288703129) (lf 8265118743802991411352) (lf 3309861)) (node (lf 53330676293657) (lf 106115288670369) (lf 1013430876934635680) (lf 3514795)) (node (lf 58827831877675) (lf 1679437) (lf 110016824868412175078228012) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 133051108442136) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14027448519) (lf 1657395038864932912)) (node (node (lf 7674638256168252850316) (lf 102266795671606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857885867424759956) (lf 52232775721031) (lf 139104597409980)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 1810525) (lf 3359035)) (node (lf 1859747) (lf 56629748359175) (lf 1892455) (lf 3506545))) (node (node (node (lf 9740061028098951421958) (lf 15435874334) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 4362477609) (lf 123709085524113) (lf 2007157)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (lf 101167352037526) (lf 66526426882133) (lf 8657838145)) (node (node (lf 12684894363) (lf 16241279077) (lf 12684894363) (lf 12684894363)) (lf 11658900734477227950124) (lf 139103053766861) (lf 3293509)) (node (lf 10847144904496058220550) (lf 7047028807) (lf 66527500754985) (lf 3187075))) (node (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (lf 63225610002451) (lf 133605092925651) (lf 139104933028053)) (node (node (lf 47832447049751) (lf 133053792796736) (lf 47832447049751) (lf 47832447049751)) (lf 94298575369917379513745432) (lf 123709622509721) (lf 3244303)) (node (lf 10551960966121102983182) (lf 16980091061) (lf 1843297) (lf 3539287)) (node (lf 11879653543) (lf 58829979623499) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 1215980696489771014) (lf 16912769148) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1482805) (lf 7852466261) (lf 136905641238713)) (node (node (lf 84122774184073) (lf 15705161834) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184553) (lf 51133398278219) (lf 3309863)) (node (lf 15100813465) (lf 106115489988768) (lf 1013430876934635680) (lf 3359079)) (node (lf 102816082665643) (lf 6241787981) (lf 1135037413930598604) (lf 10200793112)))) (node (node (node (node (lf 2617434119) (lf 1335326) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 6510223437) (lf 64329148424243)) (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (lf 30239992635415) (lf 12617996333166656798742) (lf 1139544861982818492)) (node (node (lf 50029859659787) (lf 138553095848026) (lf 50029859659787) (lf 50029859659787)) (lf 103366643826858) (lf 68725718605909) (lf 3277117)) (node (lf 1482915) (lf 113812943986823) (lf 1612345848116297798) (lf 3539315))) (node (node (node (lf 110511187370119) (lf 16912449566) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783081) (lf 1728595) (lf 68727329415253)) (node (node (lf 954862087250813074) (lf 128655343566906) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772813337) (lf 66526426882121) (lf 3260675)) (node (node (lf 14832607393) (lf 16912449637) (lf 14832607393) (lf 14832607393)) (lf 12953559227) (lf 15101305045) (lf 3342663)) (node (lf 127005875314855) (lf 14027399367) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 133605361377491) (lf 9298262528114529304756)) (node (node (lf 100615582834823) (lf 14630469699) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974297) (lf 136904298930389) (lf 3408159)) (node (lf 18144022437905) (lf 35738222010401) (lf 53332287299617) (lf 3178845)) (node (lf 12416589993) (lf 120410416455883) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 113809185431687) (lf 1425475) (lf 113809185431687) (lf 113809185431687)) (lf 4094107701) (lf 16443416787) (lf 136905574121656)) (node (node (lf 101715094462601) (lf 119861129461846) (lf 101715094462601) (lf 101715094462601)) (lf 9150418326558640242840) (lf 12765570287955625001034) (lf 3326251)) (node (lf 106113677861009) (lf 680003) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 6862972516324592599178) (lf 14832738507) (lf 1925327) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 14027432077) (lf 128658297176238)) (node (node (lf 927837190414786694) (lf 1425509) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170901) (lf 14832803989) (lf 14020102025498824900700)) (node (node (lf 119309428007061) (lf 128657222615126) (lf 119309428007061) (lf 119309428007061)) (lf 33539064422427) (lf 121510733439131) (lf 3359031)) (node (lf 319523) (lf 1876169) (lf 860261) (lf 3244397))) (node (node (node (lf 10134610055) (lf 548894) (lf 10134610055) (lf 10134610055)) (lf 11745452175) (lf 12396644407632368042000) (lf 1666395090623021106)) (node (node (lf 10403094675) (lf 128655075131446) (lf 10403094675) (lf 10403094675)) (lf 101717107957927) (lf 972895731106496662) (lf 8658067553)) (node (node (lf 12550627467) (lf 133055940280416) (lf 12550627467) (lf 12550627467)) (lf 35738222026805) (lf 12839492374438441812044) (lf 3473729)) (node (lf 1876141) (lf 127008023044231) (lf 15504007335) (lf 3342709))) (node (node (node (lf 1812062219) (lf 12482723875) (lf 1812062219) (lf 1812062219)) (lf 797232803100295312) (lf 50033618214931) (lf 112434676543674628493180980)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 66526963769369) (lf 3449251)) (node (node (lf 990895282853200012) (lf 138553901154406) (lf 990895282853200012) (lf 990895282853200012)) (lf 139100906021037) (lf 16980353229) (lf 3162451)) (node (lf 8486285992611741450374) (lf 15638077641) (lf 59930565173323) (lf 3408255))) (node (node (node (lf 13758472331) (lf 15704342563) (lf 13758472331) (lf 13758472331)) (lf 102816619585683) (lf 981902380739747986) (lf 66528305946681)) (node (node (lf 819738705199775878) (lf 16912449603) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107875993) (lf 136904298930329) (lf 3195173)) (node (lf 53330676293663) (lf 11806492703664571285536) (lf 123709890896033) (lf 3375457)) (node (lf 15637749897) (lf 129207314768011) (lf 8389501005) (lf 9664503824)))) (node (node (node (node (lf 1335435) (lf 15369175064) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 8707854109071898132620) (lf 7047094321)) (node (node (lf 97316511015049) (lf 16241770610) (lf 97316511015049) (lf 97316511015049)) (lf 16443187381) (lf 52232775721043) (lf 139104664395965)) (node (node (lf 7969822186296669536392) (lf 123159932829786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272302936090) (lf 120960977617050) (lf 3522871)) (node (lf 1368227) (lf 125358554317000) (lf 1908965) (lf 3441009))) (node (node (node (lf 13355901063) (lf 15033171998) (lf 13355901063) (lf 13355901063)) (lf 4362477613) (lf 114912858284177) (lf 134156727763122)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 118211594469526) (lf 8658034753)) (node (node (lf 120409073868939) (lf 15436914790) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860077) (lf 15101305051) (lf 3195205)) (node (lf 56628540153895) (lf 1646665) (lf 7047274569) (lf 3424633))) (node (node (node (lf 5033385995) (lf 1335363) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 102158438002440724053245970) (lf 136905641320629)) (node (node (lf 47832446984211) (lf 15369502784) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 119311441764505) (lf 3383707)) (node (node (lf 17044242358287) (lf 136355683172466) (lf 17044242358287) (lf 17044242358287)) (lf 12953559213) (lf 6376087639) (lf 3359063)) (node (lf 3825541159) (lf 15638012041) (lf 1630361895557480490) (lf 3539327))) (node (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 6241820755) (lf 13872528070710125068344)) (node (node (lf 963870385950048390) (lf 1687653) (lf 963870385950048390) (lf 963870385950048390)) (lf 136902151184565) (lf 9150562459341049888920) (lf 3326245)) (node (lf 53330676293649) (lf 869298094524989600) (lf 123709823844512) (lf 3162467)) (node (lf 58827831861259) (lf 5436448843) (lf 139104127639757) (lf 133050571571216)))) (node (node (node (node (lf 1543626759) (lf 136349643374616) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 13893198023) (lf 1657395038596497456)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 52232641470535) (lf 139104597278908)) (node (node (lf 32437673615379) (lf 128657491050586) (lf 32437673615379) (lf 32437673615379)) (lf 103916399583387) (lf 53332555817045) (lf 3391803)) (node (lf 10773348927599370633250) (lf 56630687883271) (lf 57731273482311) (lf 3359091))) (node (node (node (lf 84122371432583) (lf 15704342558) (lf 84122371432583) (lf 84122371432583)) (lf 4362477585) (lf 941365585509941392) (lf 68727597867123)) (node (node (lf 10268876947) (lf 12483076154) (lf 10268876947) (lf 10268876947)) (lf 100617260679318) (lf 53332287348809) (lf 3162371)) (node (node (lf 14832378011) (lf 16242221170) (lf 14832378011) (lf 14832378011)) (lf 11658900736126696718380) (lf 14832853197) (lf 3342661)) (node (lf 100617059377319) (lf 5973352521) (lf 8121032777) (lf 3219847))) (node (node (node (lf 10403045515) (lf 14630469667) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 118211795902611) (lf 139104933028021)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3326223)) (node (lf 10551960966121102950414) (lf 16980091053) (lf 53332555800657) (lf 3211609)) (node (lf 12416524455) (lf 58829979607051) (lf 130307900137643) (lf 11678122000))) (node (node (node (lf 96216999387275) (lf 12215238710) (lf 96216999387275) (lf 96216999387275)) (lf 3825639475) (lf 7852499029) (lf 136905641107641)) (node (node (lf 101715094462613) (lf 16242032754) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184537) (lf 51133398278171) (lf 3162411)) (node (lf 12953329809) (lf 106115221553312) (lf 1859683) (lf 3408231)) (node (lf 129205167038635) (lf 7315529805) (lf 1135037413930598572) (lf 10200834072)))) (node (node (node (node (lf 4764917767) (lf 1425438) (lf 4764917767) (lf 4764917767)) (lf 97318524510375) (lf 53331750395921) (lf 63228563054643)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828646) (lf 12617996332616565440534) (lf 1056863)) (node (node (lf 50031738740763) (lf 15033213024) (lf 50031738740763) (lf 50031738740763)) (lf 103366643826842) (lf 68725718605901) (lf 3350935)) (node (lf 1417385) (lf 127008023060679) (lf 1612345848116297766) (lf 3178869))) (node (node (node (lf 92919001391241) (lf 1425443) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 50033618231379) (lf 68727329415221)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 66526426882073) (lf 3285391)) (node (node (lf 14832607381) (lf 16913309820) (lf 14832607381) (lf 14832607381)) (lf 139101174472891) (lf 139103322218701) (lf 3424585)) (node (lf 100617059360903) (lf 14564270279) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 13624369291) (lf 1335397) (lf 13624369291) (lf 13624369291)) (lf 100617462112403) (lf 120410953375891) (lf 9298276040562678857908)) (node (node (lf 118207768879239) (lf 15435874371) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 123709622493337) (lf 3440927)) (node (lf 35736342749209) (lf 35738221944865) (lf 106390194929471084095537232) (lf 3244381)) (node (lf 11879653513) (lf 129207314784459) (lf 8389501035) (lf 13825605648))) (node (node (node (lf 113811198697611) (lf 1687726) (lf 113811198697611) (lf 113811198697611)) (lf 7852204085) (lf 14832836821) (lf 136905573990584)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 9150449853405299277976) (lf 12765570287955625000986) (lf 3162419)) (node (lf 123705863905425) (lf 811075) (lf 1053968771944571042) (lf 3391851)) (node (lf 8633859947400709554314) (lf 15906480331) (lf 1925295) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 15906611405) (lf 7315726417)) (node (node (lf 927837190347636870) (lf 1876142) (lf 927837190347636870) (lf 927837190347636870)) (lf 16443154611) (lf 16443416725) (lf 14020102025498824900668)) (node (node (lf 6789122479188201341064) (lf 133055269191766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32439015923739) (lf 121510733373595) (lf 3408183)) (node (lf 352291) (lf 1745101) (lf 893029) (lf 3285391))) (node (node (node (lf 11208351879) (lf 1687582) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 123709085573325) (lf 134706483585203)) (node (node (lf 14161191059) (lf 136351656640566) (lf 14161191059) (lf 14161191059)) (lf 101717107957911) (lf 118761685926038) (lf 8658067521)) (node (node (lf 14698111115) (lf 136354475212896) (lf 14698111115) (lf 14698111115)) (lf 35738222026797) (lf 123709890978005) (lf 3522881)) (node (lf 1876149) (lf 1035945575865450695) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 2885804043) (lf 12483584058) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 63227757748243) (lf 112434676557187076642734132)) (node (node (lf 47832447000599) (lf 119859653066816) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 103972048106303450790821912) (lf 3482023)) (node (node (lf 990895282450497676) (lf 133056611369066) (lf 990895282450497676) (lf 990895282450497676)) (lf 16980091067) (lf 9298167940976811344076) (lf 3277139)) (node (lf 8486322021408760414342) (lf 14027399305) (lf 1630362445917470794) (lf 3441023))) (node (node (node (lf 11611021453) (lf 15704809578) (lf 11611021453) (lf 11611021453)) (lf 133603213631667) (lf 1089988771796639890) (lf 66527500640313)) (node (node (lf 963853893275631750) (lf 14362984534) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614297257) (lf 136903761928345) (lf 3227941)) (node (lf 35736342700049) (lf 11806492703664302850080) (lf 123709622460577) (lf 3440993)) (node (lf 8560118009301034123400) (lf 1053955576194228362) (lf 8389500973) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 114912858300615) (lf 1657395038865129552)) (node (node (lf 6493974569610265067656) (lf 16644423800) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443220149) (lf 48934106587207) (lf 139104127525053)) (node (node (lf 7969822190145161576584) (lf 14630559834) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414162721943142426) (lf 120960977551514) (lf 3211577)) (node (lf 1400995) (lf 1630279) (lf 1941733) (lf 3457393))) (node (node (node (lf 13356032135) (lf 827422) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 123709085573265) (lf 1099011914909499570)) (node (node (lf 12013756563) (lf 13825949754) (lf 12013756563) (lf 12013756563)) (lf 101167352135846) (lf 1777753) (lf 1056865)) (node (node (lf 981886983751221386) (lf 15704342629) (lf 981886983751221386) (lf 981886983751221386)) (lf 68723839311925) (lf 139103053766869) (lf 3227973)) (node (lf 56628540137479) (lf 5436416071) (lf 7047274537) (lf 3449251))) (node (node (node (lf 5033517067) (lf 1687587) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 102158438020455122562727954) (lf 139104664576213)) (node (node (lf 30238650327047) (lf 126456722931776) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023577) (lf 123709622509769) (lf 3178761)) (node (node (lf 10551681742394114621454) (lf 138554706460786) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 139101174472877) (lf 6376087583) (lf 3424599)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 15906726091) (lf 83572547584016))) (node (node (node (lf 17043571204107) (lf 16644333688) (lf 17043571204107) (lf 17043571204107)) (lf 8929043885775664726162) (lf 7852433491) (lf 13872528070709319761976)) (node (node (lf 1253401) (lf 1876174) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 9150593986187708924056) (lf 3162407)) (node (lf 10805780625) (lf 106115490054320) (lf 123709823778976) (lf 3309923)) (node (lf 10994520700901422022666) (lf 6241755211) (lf 139104127639725) (lf 136349106503696)))) (node (node (node (node (lf 2617368583) (lf 138548666662936) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 936862535504150670) (lf 1990771)) (node (node (lf 7674638256168252833928) (lf 13825916982) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796967) (lf 12617996333166656897094) (lf 139104060407996)) (node (node (lf 50029859659795) (lf 133055537627226) (lf 50029859659795) (lf 50029859659795)) (lf 102816351084699) (lf 53332555817037) (lf 3522875)) (node (lf 1384611) (lf 12027664485213765386246) (lf 57731273482279) (lf 3391859))) (node (node (node (lf 110510650499207) (lf 16241279006) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783085) (lf 1008921229322190992) (lf 66528306159701)) (node (node (lf 12147957909) (lf 15369453626) (lf 12147957909) (lf 12147957909)) (lf 1515577) (lf 66526963769431) (lf 3187075)) (node (node (lf 10403094669) (lf 16643981413) (lf 10403094669) (lf 10403094669)) (lf 106115557187765) (lf 16980353243) (lf 3162439)) (node (lf 96218610196615) (lf 7047094345) (lf 8121032745) (lf 3375485))) (node (node (node (lf 11476787339) (lf 14631067738) (lf 11476787339) (lf 11476787339)) (lf 92487031301390908245950482) (lf 133605361361107) (lf 9298276040563618513076)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 94300641436780481642561560) (lf 119311441666201) (lf 3277083)) (node (lf 10551960965571011592206) (lf 1581121) (lf 53332555800609) (lf 3391835)) (node (lf 11342766217) (lf 12175256454401242972170) (lf 15772442795) (lf 100065222246416))) (node (node (node (lf 113809185431691) (lf 12483674170) (lf 113809185431691) (lf 113809185431691)) (lf 4094074931) (lf 14564368595) (lf 136904835801273)) (node (node (lf 119307280507029) (lf 16644685944) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 51133398212635) (lf 3244331)) (node (lf 15100813457) (lf 581699) (lf 63229100089443) (lf 3424615)) (node (lf 102816082649227) (lf 7315628109) (lf 1067481769849749676) (lf 10939990040)))) (node (node (node (node (lf 4765048839) (lf 12214255646) (lf 4765048839) (lf 4765048839)) (lf 11879702699) (lf 6510223433) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828630) (lf 119311441748167) (lf 25636634718)) (node (node (lf 10404368998033136959498) (lf 15369764960) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 103366643761306) (lf 68725987057749) (lf 3375425)) (node (lf 1482921) (lf 118210990497927) (lf 1612345848116068390) (lf 3228021))) (node (node (node (lf 110511187435657) (lf 1425571) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 63227757764691) (lf 68727597867093)) (node (node (lf 47830433718291) (lf 138550948364346) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558569) (lf 66526963769429) (lf 3293443)) (node (node (lf 846764701211852940) (lf 128658296356966) (lf 846764701211852940) (lf 846764701211852940)) (lf 12685107381) (lf 15101305037) (lf 3162443)) (node (lf 127005875364007) (lf 15638012103) (lf 1049465172316979368) (lf 3539325))) (node (node (node (lf 13624500363) (lf 1876131) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 133605092909203) (lf 2039929)) (node (node (lf 118209782161559) (lf 15704342595) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 136903762026649) (lf 3490079)) (node (lf 53328528793625) (lf 35737953509409) (lf 106390194929471084095537184) (lf 3277149)) (node (lf 15637815465) (lf 120410282221707) (lf 7315742797) (lf 117657408552976))) (node (node (node (lf 783705509597364358) (lf 14362722390) (lf 783705509597364358) (lf 783705509597364358)) (lf 7852236853) (lf 16443449557) (lf 136904768684216)) (node (node (lf 119309428007063) (lf 14362124374) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 12765570287955624935450) (lf 3277107)) (node (lf 123708011454617) (lf 11953940565911115726914) (lf 1089997568963535010) (lf 3441003)) (node (lf 1417261) (lf 13758980237) (lf 1892559) (lf 105563317338136))))) (node (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 14832738445) (lf 7315726385)) (node (node (lf 44533509398543) (lf 15436464230) (lf 44533509398543) (lf 44533509398543)) (lf 12685090997) (lf 9003002018649834406036) (lf 14020102025498824769596)) (node (node (lf 7969714099905612644488) (lf 136353804124246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272303001642) (lf 120410684874907) (lf 3424567)) (node (lf 417827) (lf 1876173) (lf 958565) (lf 3375473))) (node (node (node (lf 13355835527) (lf 14362001438) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 114912858316945) (lf 134156727894226)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 972895731106496662) (lf 1056889)) (node (node (lf 14698373275) (lf 138553498501216) (lf 14698373275) (lf 14698373275)) (lf 68723839311931) (lf 123709890977997) (lf 3547567)) (node (lf 1026919682631073954) (lf 1035941177416278150) (lf 1908841) (lf 3375481))) (node (node (node (lf 5033287691) (lf 12885426211) (lf 5033287691) (lf 5033287691)) (lf 32439284441139) (lf 63228026183699) (lf 139104933028083)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 35737953542169) (lf 123709622509781) (lf 3514795)) (node (node (lf 990895282853150860) (lf 136355146301546) (lf 990895282853150860) (lf 990895282853150860)) (lf 12953559221) (lf 6510338139) (lf 3293523)) (node (lf 1384489) (lf 15638143177) (lf 1630362445917470762) (lf 3473791))) (node (node (node (lf 13758505101) (lf 16241279011) (lf 13758505101) (lf 13758505101)) (lf 133602945163411) (lf 1089990970819895442) (lf 13872528070710125199448)) (node (node (lf 963870386017198226) (lf 14631419994) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614297241) (lf 9150593986187843240136) (lf 3260709)) (node (lf 53328528744465) (lf 106115557171377) (lf 123709823844560) (lf 3490145)) (node (lf 1400875) (lf 1053962173263995018) (lf 7315497005) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 128653061865496) (lf 89070240874630) (lf 89070240874630)) (lf 12685025453) (lf 14027448523) (lf 1657395038865129520)) (node (node (lf 7674566190327676371080) (lf 16912859260) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443154581) (lf 48934106587159) (lf 139104597410012)) (node (node (lf 7969822190145161560200) (lf 15369715802) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648939) (lf 120410617757850) (lf 3277113)) (node (lf 1466531) (lf 56630687899719) (lf 2007269) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 1875998) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 123709085556881) (lf 133605831098546)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 101167352135830) (lf 53332287348821) (lf 1056833)) (node (node (lf 10805797005) (lf 15705350250) (lf 10805797005) (lf 10805797005)) (lf 68723839311917) (lf 14832853205) (lf 3260741)) (node (lf 10846928731713944436742) (lf 5973286983) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 10403029131) (lf 1687715) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 120410953392339) (lf 139104664576181)) (node (node (lf 47830836371463) (lf 128655746220096) (lf 47830836371463) (lf 47830836371463)) (lf 66524279021593) (lf 136904298930391) (lf 3162383)) (node (node (lf 10551960966121102983190) (lf 138555109113976) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 16980123837) (lf 6376054815) (lf 3490135)) (node (lf 7046897705) (lf 1663051) (lf 15906726059) (lf 9663922192))) (node (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 8929061900174174208146) (lf 6241853525) (lf 136905641238745)) (node (node (lf 48930482233367) (lf 15436726374) (lf 48930482233367) (lf 48930482233367)) (lf 106115288604825) (lf 1794139) (lf 3211559)) (node (lf 12953329817) (lf 106115490054304) (lf 123709555343520) (lf 3342691)) (node (lf 10994736873683535806474) (lf 7315497035) (lf 139104127393965) (lf 138548129792016)))) (node (node (node (node (lf 4764852231) (lf 286750) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 1712209) (lf 64329148555315)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 31339772796951) (lf 12617996333166656897046) (lf 1139544861982818492)) (node (node (lf 32437673615371) (lf 136354072559706) (lf 32437673615371) (lf 32437673615371)) (lf 846779546229620890) (lf 68725987057755) (lf 3178813)) (node (lf 1417379) (lf 118211393167559) (lf 56631493189671) (lf 3424627))) (node (node (node (lf 92919001325703) (lf 16643981342) (lf 92919001325703) (lf 92919001325703)) (lf 97318524526737) (lf 1008921229322158224) (lf 66528306159669)) (node (node (lf 14295441557) (lf 126456320278586) (lf 14295441557) (lf 14295441557)) (lf 35737953558581) (lf 53332287348761) (lf 3227907)) (node (node (lf 12684845205) (lf 16644874360) (lf 12684845205) (lf 12684845205)) (lf 106115557187757) (lf 139103322218709) (lf 3211591)) (node (lf 100616656707719) (lf 99135754527527676485877768) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 13624270987) (lf 15033172003) (lf 13624270987) (lf 13624270987)) (lf 92487031319405306755432466) (lf 120410819158163) (lf 9150688575524852891828)) (node (node (lf 118207768879251) (lf 1687619) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719541) (lf 136903762043033) (lf 3359007)) (node (lf 1318945) (lf 35738222010417) (lf 53332555735073) (lf 3490139)) (node (lf 15637749927) (lf 12175328511995280900106) (lf 1062978719843958954) (lf 102264245534736))) (node (node (node (lf 96216999387271) (lf 12886327360) (lf 96216999387271) (lf 96216999387271)) (lf 7852171315) (lf 14832804051) (lf 136905574121688)) (node (node (lf 101715631349911) (lf 16913121404) (lf 101715631349911) (lf 101715631349911)) (lf 7084382990303170461848) (lf 50033349713947) (lf 3309867)) (node (lf 15101075617) (lf 614467) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 129205167055019) (lf 14027432139) (lf 1925351) (lf 11678187544)))) (node (node (node (node (lf 10134560903) (lf 12482723870) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 5436416017) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 15369420854) (lf 5570256915) (lf 5570256915)) (lf 1396146674501730326) (lf 119311441748119) (lf 8658067577)) (node (node (lf 12550627475) (lf 126458870415456) (lf 12550627475) (lf 12550627475)) (lf 102816283967642) (lf 68725987057741) (lf 3408193)) (node (lf 1876137) (lf 127008023109831) (lf 1612345298024710182) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 63228026200147) (lf 68727597867061)) (node (node (lf 17044108140551) (lf 12885450816) (lf 17044108140551) (lf 17044108140551)) (lf 35737953558553) (lf 66526426865689) (lf 3326211)) (node (node (lf 990879889287708812) (lf 133056342933606) (lf 990879889287708812) (lf 990879889287708812)) (lf 139100906021045) (lf 16980386013) (lf 3342667)) (node (lf 127005875298439) (lf 13490512009) (lf 1117020815994978472) (lf 3359103))) (node (node (node (lf 9731940491) (lf 15435874339) (lf 9731940491) (lf 9731940491)) (lf 102816485367955) (lf 133605361344659) (lf 66528306077785)) (node (node (lf 118209782145171) (lf 16241279043) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 136904298930377) (lf 3522847)) (node (lf 35736342749201) (lf 11806492703664571351088) (lf 106390194929471084095471648) (lf 3342685)) (node (lf 12416524425) (lf 129207314800843) (lf 7315742765) (lf 119856431841296))) (node (node (node (lf 927820697673220230) (lf 14631157850) (lf 927820697673220230) (lf 927820697673220230)) (lf 12416622771) (lf 14564368533) (lf 2072701)) (node (node (lf 101715094446217) (lf 15369683030) (lf 101715094446217) (lf 101715094446217)) (lf 33539064487979) (lf 12765570287405265141786) (lf 3309875)) (node (lf 123708011454609) (lf 1679561) (lf 1089999767986790562) (lf 3457387)) (node (lf 3288703019) (lf 14832771277) (lf 1892527) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21da4a8c4590941 0x25563e989538466 0x255e1ba837b0b31 0x25660c181890b35) (w 0x184a4adc3c10715 0x1f043b8495d92aa 0x1b5e3e086d68ee3 0x16a4492495f8e3a)) (q (w 0x130c4064961923e 0x25963e0871c92c7 0x58c4b3c11b029d 0x245c41b88bb0a8e) (w 0x15602a807c92d3 0x247a392c6c90e49 0x1eaa4b1c94112c6 0x25b6390896b8f5a))) (q (q (w 0x25be3d587ad0f15 0x22c24b8c23306c9 0x13541c549738236 0x25de2d4888692eb) (w 0x1d924bcc6d70f4d 0x15843b2c7ab0f5a 0x25ee2d486668f57 0x25f6488811b116d)) (q (w 0x1a7236bc6d70ec5 0x1efa4bfc6cb0f7e 0x1a743b189818f82 0x1e9a4c2c5611307) (w 0x16a44bd85990ee2 0x1c463e08710930f 0x1ba24c4c4210fcd 0xdf40c987310ec2)))) (q (q (q (w 0x263636287769317 0x74c157498f8b3e 0x26064c087a69323 0x26564bd89938d3a) (w 0xaba4cbc3df0a11 0xfdc4ad4999856a 0x26763e087869337 0x109e213842b0715)) (q (w 0x1e0a4cfc6c90dbd 0x17a437287838f4a 0x1e0c39649a18326 0xc722f4c37d0bd2) (w 0x1f2434e47838222 0x1a7436487ca9347 0x2ec15746df8dbe 0x10840b38560934b))) (q (q (w 0x26a606d84a8934f 0x25724d5c11b02a1 0x57c3f0495d8b52 0x199430949ad82c6) (w 0x1d8c3c383650ac2 0x9a400749af8e3a 0x1ec437d49b1831e 0x1bee0c982550dc2)) (q (w 0xd7a4d9c2c10535 0xa2c32d49b5864e 0xee41e084a8936f 0x26ee13f826a9373) (w 0x26f6105820d0d21 0x231a4dfc7110e39 0x266a4e0c16f02e2 0x142c2b5856d08ea))))) (q (q (q (q (w 0x1e9439649c38a1a 0x271e26b867c938b 0x69a4e4c6470c55 0xd1418d49cb85d2) (w 0x273e428800e939b 0x412365c6cb0f69 0xd3c41c49d185c6 0x1da43b349d39042)) (q (w 0x1b0e361870693ab 0x1c7a383c6d70abd 0x20a24ebc7b70f72 0x1ee438949d98a96) (w 0x276e35289268e27 0x3a42ac855001d 0x212400749dd90e2 0x277e42c800e9093))) (q (q (w 0xe2a422c845001d 0x15bc29d85370852 0x1f1434e49e18ad6 0x14ec212856c8f8b) (w 0x278427084db0716 0x14ec29b838a93c7 0x1a54109837093cb 0xbbc4e549e7869a)) (q (w 0x14c41ec850c9397 0x25d6265897493d3 0x27ae460860110ed 0x24224f6c4250715) (w 0x23924f7c8390a9e 0x3a4f8c8250a9e 0x27ce1c5885d90ba 0x19aa381c7c10e05)))) (q (q (q (w 0x91418449f592da 0x16342c7868e93ef 0x15b4284899b13f3 0x1eb43a649fb8a52) (w 0x27f636186da8e9b 0xdc2420c841001d 0x28061a689ff846a 0x2292501c5310715)) (q (w 0x281644d8897096a 0x1b72503c7b90f6d 0x25943a546c78d8e 0x1c343d986e28dbb) (w 0x21c44e5470d8326 0x1d2e19b833b1276 0x223c504c235034d 0x1bf2505c93b10e2))) (q (q (w 0x1aee37382570d76 0x1bf65058239111d 0x214647f8851034d 0xc62505c72906f9) (w 0x1a42506c18d031e 0x272c507c58d0b1e 0x21c40d349cb941a 0xbbc4e588719276)) (q (w 0xd341b84a0d85d2 0x64c36086ea9423 0x1bae1f0850c8d83 0x2822509c6470cf5) (w 0x163c3144a098472 0x285e19d831a942b 0x286644081f513bd 0xaca50dc45b0949)))))) (q (q (q (q (q (w 0x18a250ec18b031e 0x1ee43aa4a1f8c8e 0x5364fe814c9443 0x288e35386ad1249) (w 0x289646386a911a5 0x289435886ab1249 0x69c5048a10944b 0x216448e89271102)) (q (w 0x62c0c782ac90b3 0x206c2a7887c9423 0x20bc2a788fe944f 0x87c14082ac91ff) (w 0x209a504ca111412 0x153447c49d993b2 0x14224ecc9d90a9e 0x11044884a1187c2))) (q (q (w 0x25943df4a29927e 0x23424b2c69d06c6 0x1672515c8c50882 0x153c4834a2d8b52) (w 0x1c341694a2f906e 0x20f400742d3926a 0x287650e800e9463 0x20ca427c84f001d)) (q (w 0x28d641a8a338aea 0x189a51bc5751241 0x70a51cc5890b1e 0x1da43e441c38316) (w 0x28ee36f81528f93 0x28f619a82590631 0x28fe2c5858f0cf1 0x29061c1838909cd)))) (q (q (q (w 0x2232521c6c50f19 0x1de2522c87d096a 0x29263d38a478f82 0x66e0cd81a105f1) (w 0x1de23cbc7ad0f2d 0x1f043c94779933a 0x143c1fc83e4933b 0x26743c34a4b8a16)) (q (w 0x1b2e3658792949b 0x1e4e13f82870635 0x1b84527c7b10d65 0x19aa528c1930002) (w 0x18cc41b4a538986 0x295e3dc879494ab 0x1dca52cc99d0f4d 0xfa3b9c7950f72))) (q (q (w 0xb0446747958792 0x295441c4a5b928e 0x297612282aa94ab 0x1ace35a86b30001) (w 0x204a35ac6330c41 0x21da52fc2bf0582 0x1c52530c8730582 0xb1452946c98d92)) (q (w 0x6442c4857c8e2b 0x1c4638887b48afb 0x1c8a529c5a90cd9 0x152441246c58d8a) (w 0x18c43474a6391d2 0x1b16362878c94cb 0x299e31883210d25 0x2082534c4210c25))))) (q (q (q (q (w 0x14b45014a6b8582 0x195a501c5090a5b 0x152440d4a6d88fa 0x53414e4a6f9102) (w 0x29920a6c2c50182 0xc72532c61d0bb2 0xe5c2964a718a06 0x1dfa53ac50914e7)) (q (w 0xa3432b477f8f1e 0xc2253bc6950d1e 0x1ee43bd4a79849e 0x29ee23c84648ef7) (w 0x1a5253ec6c9060d 0x1ec43a14a7f8902 0x1cf2540c7290e87 0xf54394873d8f62))) (q (q (w 0x18cc47b4a8386fa 0x25c634d8970950b 0x1842543c33b0d25 0x1a6c5294a89844e) (w 0x2a2e2ed868894a7 0xe2a546c2c511a5 0x12ac2528397098e 0x2a461dd83a6951f)) (q (w 0x12a2549c4ab094a 0x143a54ac4cd072e 0x176c3084a9788b2 0x1dd63d687749533) (w 0xe2a4c8c9910385 0x149c2844a9b8a4e 0x2a7e23d838a953b 0x159a550c47d0715)))) (q (q (q (w 0x13341c54aa3881e 0xe842554aa5898e 0xfdc1dc838a954f 0xe2a554c5670952) (w 0x9141594aab89be 0x2abe1fc850a955b 0x18cc3358a590c41 0x19f414586589563)) (q (w 0x149454d4ab38cee 0x23342ba88ce956b 0x103620684a0956f 0x2ae61ec8aa50ace) (w 0xbda532ca650b89 0x7842de42f784fe 0x19f255dc6770cf6 0x10a44f64abd83ba))) (q (q (w 0x2afe4c882b293db 0xdc23fac7f5001d 0x1ca2560c373050e 0x1ca61be8001149e) (w 0x26ec135828106dd 0x17fc2fd857a949f 0x91c1268a509587 0x1a2c146865a849b)) (q (w 0x1841a5813c958b 0x6560ca800e958f 0xdc41b781d905f1 0x19dc2c78ab285f3) (w 0x2b2e13282b29593 0x2b362b783ff0ad5 0xe2c23e85f50d1d 0x2b46132831e959f))))))) (q (q (q (q (q (q (w 0x15aa569c3370639 0x1a5256ac56d0782 0x11f43474ad78642 0x2b6e23a850895b3) (w 0x2b7643e854b10fd 0x2b7e43982bf0fed 0x23522bdc5890af5 0x1582570c6a30d62)) (q (w 0x1da43c84ae38842 0x2b9622c84a48f23 0x2b9e29883db0a19 0x189a4d4c9751351) (w 0x11542858ae98902 0x2bb6294869295d7 0x2bbe2dd84d30ced 0x2bc633b81e10cf5))) (q (q (w 0x2bce25583bb0949 0x64a57ac693111d 0x1b5c2ae46bb8d76 0x14240888511029e) (w 0x143a36bc459152e 0x30c0a74aaf955e 0x9943174af78a9e 0x2bee12d82ae95f3)) (q (w 0x19aa57ec7b90db1 0x18cc4c0c69d1302 0x2c064c1855c95ff 0x1292581ca210f85) (w 0x16c1f24b05899e 0x54a583c50b0a12 0x195a584c29d13fa 0xd82585c2850c4a)))) (q (q (q (w 0x10ca4fac6ab13ea 0xe042b3856b02ea 0xc143114b0d870a 0x176c2e24b0f8b96) (w 0x2c4e0b7836e9623 0x1d023aacafd0ea9 0x108e211837d138a 0x1d06221843b0e51)) (q (w 0x1e3c3e3c7c70d39 0xe2a3bbc7770f1f 0x2aaa4e2c4e109b6 0xa3418c4aab89b2) (w 0x1eac3364afd850a 0x262a3d5c5a90986 0x12aa58ac43d0492 0x1e443b34b17873e))) (q (q (w 0x1e4613286288ecf 0x2c662d5841d0c19 0xdba58dc9fd0539 0x5743fb4b1d869e) (w 0x1a743e4874e963f 0x1a72590c4990f93 0xd144474b238f86 0x145c57a8b258a2e)) (q (w 0x6dc17182b095eb 0x2c9e28b8b0085c7 0x2c4a57ac51115e9 0x1ee43e14b298672) (w 0x1ee634e87b78f6e 0x1ccc1be47c38d06 0x16a43bb85988e67 0x275e4eb86888eef))))) (q (q (q (q (w 0x1a223a7c7690e9d 0x2c823dbc69d0f6e 0x17e443d4b2181a2 0x2cb60bd856e9657) (w 0xc34597c6c90f95 0x25bc3064b318d3a 0x1c9c3854b3392f6 0x1a7414e87cb0e17)) (q (w 0x128401584a48e4f 0x2cde0b48b00966b 0x156a59cc8851575 0xdca59dc60d0ece) (w 0x5f41b74b3d856a 0x2d0618c8874967f 0x2d0e59a83a70941 0x19f25a2c4ad0941))) (q (q (w 0x133c55d4b4785ca 0x2d2e26785669693 0x70a5a6c0c31035 0x2d3e15682af0052) (w 0x1e325a8c4791575 0x1e3e306878d8f1e 0x159a5a9c0d1029d 0x2d425aac4050802)) (q (w 0x206a5a8c38b1556 0x264c3364b5795ee 0x2d6e2d4859896b3 0xaba5aec2dd0559) (w 0x1cb41be4b5f8156 0x2d862d3860c8e5b 0x2984162817d0fed 0x191c3474a6190e6)))) (q (q (q (w 0x2c7e58f881a96c7 0x20f641e800f01ae 0x223c44089e516c5 0x2d9644286a10d5a) (w 0x159a5b3c033011d 0xf6c54e4b698a7a 0x2dae00a859e953b 0x19f45b6c1d70b79)) (q (w 0x1cc6398837c96df 0x189c31782850cb5 0x17a610285e896e3 0x206a3b2c7650ccd) (w 0x35c3fb4b7382c6 0x2dd625684c3094a 0x2dde08d834510e9 0x1d5a540ca8106f9))) (q (q (w 0x4ac28747578ed2 0x2cbe597869c8ed3 0x221a5bcc0d10539 0x265444347778eee) (w 0x5f43c3895c96f7 0x12ec3df87f70f82 0x1efe4438b7b0d3a 0xc22243c0b7090d)) (q (w 0x14dc34747c1965e 0x2df6190836c965f 0x13ea5bfc11109f5 0x15ba581c69d1606) (w 0x1a3a5c0c56d08f6 0xe7c2504b8393ca 0x2e1e0d4859a970b 0x2dea5c4c7c90929)))))) (q (q (q (q (q (w 0x2dec4464b8b895a 0x2e3e353888c971b 0xb8433d4b6596ca 0x15ee0c8857a9723) (w 0x702137c18f04dd 0x163c32b41c18316 0x19662c786588caf 0x9b22bfc1910afd)) (q (w 0x6340fc426d831e 0x7ee0c681fa83f3 0x19520e2c18b0389 0x63c13546558b1e) (w 0x26de2c789b684d7 0x17d232dc58f0cb5 0x162c2de45f58b1a 0x16fe2c585be8b7b))) (q (q (w 0x17ca2f8c58d0be1 0x63c4dd45f38b1a 0x2e4e1aa89549377 0x2b0a536c58f14d9) (w 0x163c5854ac38322 0x2b162408ac49617 0x25ea0f7c18503dd 0x161c321497b8d4e)) (q (w 0xf5e1bb83d68c87 0x19121eac37707a9 0x161c32046458b0e 0x95e0c382568c83) (w 0x6ba12ac18704a9 0xde422641af8306 0x11261bc8448889b 0x7b2225c3790895)))) (q (q (q (w 0x60c0d841ed830a 0xe561ba83948363 0x15e22bbc1890aed 0x1aa438a45798312) (w 0x259e2a689668e2b 0x269a171c0d905c5 0x1a9c4c349a78d5a 0x1d2e3a58a0c930f)) (q (w 0x2b8a506c18f149d 0x61c37d4a4f8d5a 0xb4e43582d28df7 0x2c9a571c5391619) (w 0xde43a04b0d8a8e 0x2c9e3568b3a8e83 0x26ba3d5c6a90f55 0xde458a49af8d56))) (q (q (w 0x2cee0ac8966962b 0x235ec6bd0001 0x1adc00046bf8d7e 0x635c80008d6f) (w 0x64a35cc6e10325 0x1b940c946e18dc6 0x1b9637381928dc7 0xdf20c9c6e90325)) (q (w 0x1cbc1be46e78e56 0xede39d83b686fb 0xeda34ec7cb0d39 0x1ec43b543b78f5a) (w 0x1cae3d887348dd3 0x1bb2367c7b10d9d 0x1ec437946ed8f62 0x1b863d986e08de7))))) (q (q (q (q (w 0x1e72373c7b30dcd 0x1e9435b472f8f4a 0x1b8e3d286e28d6f 0x2396c7a50e59) (w 0x1e1437240018f0a 0xdf63c2837c8dcb 0x1af239ac7610e8d 0x1d8439846bd8ec2)) (q (w 0x1b4e38d86d28e63 0x1c0237cc71b0df1 0x1c6c35f47018e36 0x62e0c5800e8d7f) (w 0x3a0ccc199001d 0x60400741918322 0x6360c6800e8303 0x3a0c7c18f001d))) (q (q (w 0x212c0074197832e 0x1cee42d800e8e37 0x3a3a3c819001d 0x21a4007476190c2) (w 0x1e16436800e8ed7 0x3a3cec865001d 0x1c0d3400f8fa2 0x2e00581a6800f)) (q (w 0x15da006c00d034d 0xdec2bc41a786f6 0x69e2c081a68aef 0x15fa2bbc5810aed) (w 0x162456145798b12 0x1e9623c8b0a8aff 0x17d23d6c58f1589 0x1a944da47b18802)))) (q (q (q (w 0x1f2e19d89ca8f67 0x28223e8c54f16a5 0x1a9c4ae436786ce 0x212e3518b0c9033) (w 0x2c5242dc54f1641 0x12c43984861830e 0x10b43df48658972 0x2b7434f84170c06)) (q (w 0x10445a1486990fa 0x223c44688690942 0x192424085670ad6 0x189c318847d0c9a) (w 0x223a434cb2b0af6 0x18342ec85db1706 0x2cac44488850b52 0x290c5a8888d10db))) (q (q (w 0x22141c584790f8e 0x2d44446495d910e 0x159c20b895d0d4e 0x11dc228847515ba) (w 0x21a6442838b10d2 0x19a24aec2a51375 0x183c34289b586ae 0x25fc5218a070f4e)) (q (w 0x2a8a4e5c7c71646 0x189c2848b0708fa 0xe2c43484550a4a 0x21a6595857b110a) (w 0x2826595857b0c4d 0x63a551c0b10c51 0x118a561c00b000e 0x2b163138aa39546)))))))) (q (q (q (q (q (q (q (w 0x1fdc40d811b15ed 0x21b2585c15702e2 0x14f42b6886d882e 0x206a586c7c71486) (w 0x206a58ac7270182 0x2d4e43f8b218a9a 0x21b45b44b0d961a 0x2da659087c71486)) (q (w 0x29864398a611629 0x1ac1e7841510f5 0x206c08d815109fe 0x1d5c530826510ea) (w 0x55c12289a30d8e 0x13442b287f71642 0x118c5868b69093a 0x2cac2bd86290162))) (q (q (w 0x221c43f8869070a 0x15964468a090872 0x15b4530c42510f5 0x268c363853d1616) (w 0x2c365108b229617 0x125c0628abf10e5 0x2ac05889a30e9e 0x2b7423187f7000a)) (q (w 0x12b426784e310fa 0x159450484391672 0x22322b2c869070a 0x28262b286a71672) (w 0x223450484cf1545 0x15ec2b286270d4e 0x15965958869070a 0x14ec504ca610acd)))) (q (q (q (w 0x29861c2888516e2 0x2982551c3b31315 0x298659588690af6 0xd9258ac4250c05) (w 0x2c845bd4b39859a 0x18c45b4c4ad10fe 0x29862b28a61111a 0x21fc3da8b2112fd)) (q (w 0x2e562ed86829643 0x18c444485111642 0x15945308647111e 0x28264348a091656) (w 0x64c1e985e10b89 0x165c1c787310e82 0x10ec0e582b9035a 0x125c39382a10932))) (q (q (w 0x1c2c1328873018a 0x1a7443a877b0e9e 0x1fdc5858b231346 0x133c271887d15ba) (w 0x18bc1228a09095a 0x15ec41d88791106 0x21fc43483e9110e 0x191c4478b2b1112)) (q (w 0x2afa15cc56514c2 0x1c7221dc0050156 0x2c542b34a0992fe 0x21a4595853d14c3) (w 0x1e363c68610957f 0x18c455f8b691119 0x10ec4394b0b8aca 0x268c3a78497018a))))) (q (q (q (q (w 0x21f456e84630fee 0x12b458584cf09c6 0xae421c8625157e 0xae62b28869070a) (w 0x191c21dc6a1111d 0x1af437f4abf971e 0x159455f82b88dff 0x159609886948573)) (q (w 0x2afe4d186c716ad 0x142456ec3d910f5 0x5c42754b0b8a4e 0xe14436856d0ace) (w 0x25fc3c3888d0a4e 0xae44348b0b08b2 0x10bc3df486d910e 0x2e2c5668567082e))) (q (q (w 0x21f4293886d0c62 0x21a415c8b0b08b2 0x2c2c22c8a27111a 0x29823dfc2b910d2) (w 0x2d3424b486d8a4e 0x289c3e4c7c914c3 0x21b425684e30fee 0x10e422c887d0f7e)) (q (w 0x21a415c8b2b1616 0x2d92436cb8f0f7f 0xfec5b24b0b8802 0x2b742864b158a12) (w 0x55c2938af70222 0x149c585856d1036 0x10e45308751133e 0x138c43e87f7162a)))) (q (q (q (w 0x2c2c2b38b4b095a 0x149c3df869b10da 0x2ba215cc8690572 0x11e431747bf88ee) (w 0x17f443d48698c52 0x1f1c3bf8b1090db 0x2b760a8881a94c3 0x2222567c9e7159d)) (q (w 0x5dc4a94a6194c2 0xae24a9c7870c22 0x8542fa42b990da 0x2cbc585c69315d3) (w 0x10b44aa8610962b 0xcbc3604b21882e 0x2d5e1a58370965f 0x15b25b2c0ab08c5))) (q (q (w 0x2da629e842f02ea 0x1d225c5ca0906c9 0x1c5184b978d7e 0x18aa5ccc00b001a) (w 0x5c42b64b9b8872 0x1b7e36f814e973b 0x262a5cfc2c51301 0x176c3db4ba183d2)) (q (w 0xcec34a47b79112 0x2df615a8b7c9747 0x28c23c6c5db0f19 0x21d25d2c0df01c2) (w 0x10e42854ba7824e 0x2eae24b81111753 0x12aa5d6c3f70a11 0x14e41c54baf8746)))))) (q (q (q (q (q (w 0xdc25d9c8851763 0xd825dac2270642 0xad41b74bb78e4a 0xbac1788b989773) (w 0x28241b04bbb910a 0x125c36e83649413 0x206c25d82cd0186 0x5c44aa88770fee)) (q (w 0x1b760ab817502ee 0xe2a544c5d91511 0x206a5dec88515c6 0xd143494bbf829e) (w 0x2f0e5d9856a9783 0x12a236ec4410db9 0x17f44434bc58176 0x10b40bb8819178f))) (q (q (w 0x2ecc2b38417177a 0x22345e1897f0f0e 0x2ef62ec860c9033 0x125c5e4c2451349) (w 0x1d3c15a88730c42 0x268c57f8b9f14ae 0x18325cfc6331646 0x2b3c2ec85f712ee)) (q (w 0x2e7c3c3888f0d1e 0xe2c23e84ad12fe 0xb3457f4977910a 0x2c8443d4acf90ee) (w 0x1a3c2ec897f0f0e 0x105c4bb8acf111e 0x11f42568bb30ada 0x21f422084db0fee)))) (q (q (q (w 0x222c442838b098e 0x1b7440c888d0572 0xe2c40c84c710fa 0xae4445888d110a) (w 0x25de20785088dbb 0x15d44bd8a491621 0x113c5a14a498c66 0x2cd40538a30959f)) (q (w 0x142c02d8b21894a 0x56457b4b9f8a12 0x15b421687d31036 0x44443d869d133e) (w 0x55c55f4bcb8a16 0x1fdc28581111796 0x131c23a84db10fa 0xe2c36e887f1032))) (q (q (w 0x21ea36ecbb3110a 0x159c5a98509081e 0x20642278a269033 0x131c513481996a6) (w 0x22141c586dd1032 0x178c4c546dd9766 0x13645e148198bca 0x2afe442838b0dba)) (q (w 0x1a3a5e1c4330acd 0x2f363288bcb9616 0x2d442844bcf911e 0x2f0a5a8c5fd081e) (w 0x13645d98abf02ea 0x2f4636e88850716 0x1f4c20b897f12a5 0x22242ed8567085a))))) (q (q (q (q (w 0x2ecc5e88abf0bf2 0x22141c586dd09b2 0x2ecc5e885f9179e 0x254e442838b0dba) (w 0xe2c26c8b510acd 0x10e41e78508957f 0x2f3e21c84a496a3 0x25925e8c6310cf5)) (q (w 0x1b143094bd3864e 0x2afc43d4bd586ca 0x1b744a98b53110a 0x2ce43fb46dd9766) (w 0x5dc0b8887712aa 0xa3432b495382ae 0x254e0ba8952957f 0x12aa59cc38d0955))) (q (q (w 0x2afc34a4bb3804e 0x22145cc4abf8d1e 0x112e540844a9733 0x2a062888b250d29) (w 0xe2a592c4f10c39 0x1a545ebc5410a86 0x58c43b834f17b3 0x2f625edc81b110a)) (q (w 0x121a5eec88516ee 0x2b62243c64d08a2 0x13fa56ccabf08f6 0x5a43fb4bdf961e) (w 0x2f8e0b4836097c3 0x16d430981cd0cd1 0x2f9e21c84a097cb 0x12a425080ab08cd)))) (q (q (q (w 0x2fae1b2887697d3 0x190a5f6cb7310ed 0x189a5f7c66d04f6 0x199a5f8c64d08a2) (w 0x3742544bef97de 0x2fd6327862897e7 0x11325fbc16d0fed 0x2fe624a84990136)) (q (w 0xdc25fdc3fb07c9 0x9045cc4bfd82e6 0x1482600c34917ff 0x189a601c72d0eb6) (w 0x1122602c4970872 0x301e30f861d0142 0x23a604c3470015 0x36c58f43fd87fa))) (q (q (w 0x3845d7483d907a 0x2efe05d8bbe963f 0x183430983f50bd1 0x12a2605c5a90bd3) (w 0xfb42e24c0d871a 0x11645cf4c0f87ea 0x30461cd84a0973f 0x187c60380a1172d)) (q (w 0x10432f81ad0c3a 0x28c443985990b3e 0x128459a80dd071a 0x20ec43c8b75094a) (w 0x1fdc25e84b5095a 0x18cc5ca40a18986 0x2e5e19d831c96eb 0x304e34986250635))))))) (q (q (q (q (q (q (w 0x12a260ac28d0cb5 0xa041364c178746 0x306e18f831d1833 0xe2a60ec39d0951) (w 0x1c1c0a74c1f873a 0x3086122829c8e0f 0xd92611c1230639 0x35c5184c258e3a)) (q (w 0x2bc2324c2781b6 0x4444fb4c298a1a 0x1eca615c50b0c56 0x1a1a616c2310596) (w 0x176c4444c2f8cc6 0xb2c118835e9863 0x1a1c31f863d1032 0x4ec0874c338d12))) (q (q (w 0x178c3064c3586de 0xe041dc8be8986f 0xe041cd8be89873 0x2f3e05d8bce9877) (w 0xdc261ec11b1035 0xe1455f4c3f8672 0xf942864c418802 0x119400480af1887)) (q (w 0x9941564c45960e 0x26045338360988f 0x14cc297838a94cf 0x1b8c37a81ee8a5f) (w 0x31264c1855e8dc7 0x2f4634382b517a1 0x143421c83cf14c9 0x9fc1374a658a16)))) (q (q (q (w 0x1fda625c2b30562 0x313633e887705e6 0xe2a627c2b506c9 0x7e2264c4d30992) (w 0x38460b41f980b2 0x139426e838a982f 0x314e179837298a3 0x256a62ac4811565)) (q (w 0x19ea4adc47b07fe 0x30a42844c578cb2 0x194c17a8b989853 0x17a42d386770cfa) (w 0x11bc25b84b30fee 0x21e4441855f0ac2 0xbcc33e45e98cfe 0x316e193836098b3))) (q (q (w 0xd8a62ec1210a15 0xd4c5cc4c5f864e 0x74c15381c098c3 0x70625485a50052) (w 0x19e2153c34f0d29 0x1a52631c65305b6 0x1a4a632c5ed0686 0x175a633c653067e)) (q (w 0x2b9c2f586950626 0x2b41364c6987b6 0x2aca635c319063a 0x7b2636c3810786) (w 0x1872379c6b90de6 0x19ea637c7c50f2e 0xa3432c4c7185b6 0x31d608886de98e7))))) (q (q (q (q (w 0x31de2f683530d29 0x1b725f0cbe110ed 0x2d2a63cc381070a 0x196263dc3f707f2) (w 0x2d2a63ec5bd033a 0xd446304c7f8a7e 0x7ac22386be98c3 0x2a04399887517be)) (q (w 0x21e444185150a26 0x17142ec85cb1076 0x2f7e2888c769503 0x21f43fb84410f91) (w 0x31c23e4c4cf09c6 0x7cc18c4c718c96 0x117c31741f384ca 0x320e63086929903))) (q (q (w 0x1a42642c2150d25 0xfec2844c878bb2 0x14c45b14c89880a 0x32360b485609917) (w 0x323e22c8c890991 0x3232648c3ff0715 0xb843fb8877096e 0x99418d4c8d85ce)) (q (w 0x32560ae881a9927 0x325e26b87f71096 0x322e2648c8f1915 0x2e645dd82ed17c1) (w 0x2eee1798bec9733 0x321a5f0c0650119 0x1e1c3068c8798c2 0x191c1a28690991f)))) (q (q (q (w 0x326e29585669933 0x159a64ec33706d9 0x11d46144c9f8a7e 0x52440d4ca1932e) (w 0x1d3c3ab849709f6 0x110442589a31947 0x12b464b4ca590fa 0x2a0a64bc4ad194a)) (q (w 0x171c31c8a83809a 0x10645308ca58d06 0x221c2ba85db083a 0x1ed43bd855b0bfa) (w 0x325c4bf8b230ec6 0x12b443d88791106 0x223c59588891116 0x32545804c979102))) (q (q (w 0x32a626b87f7194f 0x2c02655c4ad1102 0x1104651c9a31946 0x2204655887d195b) (w 0x2b72655c4ad1116 0x12b46544add80d6 0x32be1ec8c289953 0x139426e852d0716)) (q (w 0x1fdc2568ca689bb 0x32ac43f8ca909ba 0x325c440887b110a 0xe342ba859889bb) (w 0x325e0e4898a89cb 0xfac10086390c76 0x1a0c3078b190c1a 0x176c530859b0b8e)))))) (q (q (q (q (q (w 0x222444387b70aea 0x1dd43bd85f90bfa 0x1f1459187870f6a 0x20ec43c888312fe) (w 0x223c2d3888b10f6 0x1a0c2fc8c309953 0x223c43d897f0f6a 0x30c665486770c62)) (q (w 0x32a61c086511575 0x2c046538b731899 0x1afc0d68872989b 0x171443b83d305c2) (w 0x157c305860506ca 0x1d4c62684c5192a 0x10fc22387330dce 0x18c433e861d056a))) (q (q (w 0x2aec2d385ab07d2 0xe5c2cc859f0716 0x15d46548be9071a 0x17e42fe8889110e) (w 0x1d8c3ba87970ef6 0x25fc3e28b230e3a 0x20ec43c8883110a 0x222c277865d10f6)) (q (w 0x2fb221fcc310912 0x137421f444798b2 0x169c223443f9102 0x1e403a8a30888f) (w 0x282c39e83d680eb 0x169c1c9859887af 0x18c404e86770d66 0x13162ba861d0c46)))) (q (q (q (w 0x187431182770c89 0xf442628a0a84ef 0x17e42fe8889110e 0x1e5c27c84fb0096) (w 0x12cc25787570eea 0x220c65689a30f8a 0x110443d883b10f2 0x2eec33d404b9116)) (q (w 0x2faa262c61d0c62 0x1a4239ec2b505e6 0x12c43e47538bda 0x12e26e8881087e) (w 0x19da21fcbcd0715 0x94435f4bbb8786 0x1ce431188730082 0xe5421c80dd107a))) (q (q (w 0xebc00e84a10952 0x21e42cc859b071a 0x111c128c87d1076 0x157c2ad8c950fee) (w 0x29842ed8ca48e73 0x25fc3da88791106 0x2f364448b230ef6 0x11c41f0883d1601)) (q (w 0x187403a86e7082a 0xe5421c845b0e6e 0xe3400e84a10952 0x21e444185990b36) (w 0x1e5c3ba887d10f6 0x29d4250483d8f8a 0x18c41e7861d0872 0x169c30286770b8a))))) (q (q (q (q (w 0x1f4c5e6888f107a 0x105c20c841d0842 0x1dd43cb877b0e72 0x25fc3e28b230ec6) (w 0x21f42fc88890aea 0x222c43f887b110a 0x20f61f58b608e73 0x2c643188bcd0cee)) (q (w 0x15d453085db0d06 0x221c4bf87b50f0e 0x14d46144a759112 0x6ac4304beb8912) (w 0x187c12282ad10e6 0x321c31886710c3a 0xe2c2ee85df0b76 0x2fac1e783d90b8a))) (q (q (w 0x16642cd838f0352 0x21ec44188850b4e 0x1f143cb87750aea 0x19c64458b230ef6) (w 0x1acc0f58c611681 0x79c41d88790726 0x218464688729683 0x2d042cc85ad0c0a)) (q (w 0x177c1d581df1416 0x172c1c583cd0bba 0xf3c1ec84130b8a 0x10f4222824517d6) (w 0x19f4318861d0c3e 0x223c65486710cee 0x21e4441888514ea 0x1dd44bf87630aea)))) (q (q (q (w 0x2c8c3bd87c50f2e 0x221c39c85f91112 0x104e445887b10fe 0x131424684470b31) (w 0x157c2ad8c950fee 0x1dd43cb8413082e 0x15d44bf87c50ec6 0x221c39c85f91112)) (q (w 0x220443d804b10da 0x1842025c4dd1116 0x14bc28644138ece 0x13163198686888f) (w 0x1b9c00e87370729 0x107420c86350b36 0x220c3bb8b7b0b52 0x1f143ba888710f2))) (q (q (w 0x25fc3b185750ab6 0x1376244888d110e 0x11e440d8b770d25 0x12a42508bbf08ee) (w 0xe34128888f17d2 0x15d43bb85a916ea 0x268c363897f0f6a 0x221c3e287970eea)) (q (w 0x12b443f84891116 0x223426e84c30fee 0x106437346719116 0x742af83950e6e) (w 0x197c2cc859b04a2 0x2843fb84390c3a 0x12b426084bd0986 0x220c33884ef09ba))))))))) (q (q (q (q (q (q (q (q (w 0x25fc3b1857510f2 0x221c3e287970eea 0x286244888b111a 0x177c30781ff0b8d) (w 0x166c39881cb0326 0x106431a86370cda 0x220c5bd85a9083a 0x1e1c2ba883b10f2)) (q (w 0x1f143ba897f0f4e 0x9464438b230ef6 0x1d8c0508a450ab6 0x222c444888d12fe) (w 0x137637387368143 0x2204595886d0141 0x8fc600404b8096 0xad43e9837306de))) (q (q (w 0x156c33688770842 0x8ac11886c08143 0x16c40d5859a8ce3 0x1ce606881528b63) (w 0xdba430c2730df5 0x1e843204a7582e6 0xbcc5894b418e62 0xc8440d816310ee)) (q (w 0x157464a87f70f6e 0x22044478b2b1306 0x85c0474beb911a 0xf2c22e869100ea) (w 0x2aec3138b9918c2 0x15ec33d867715e2 0x1fdc2fe87d309ae 0x55c64a84170842)))) (q (q (q (w 0x22144c1855d0ab6 0x2fac595864710f6 0x2e66440804b111a 0x2d8a600c3f9153d) (w 0x191c1ec85011616 0x10541c68b889617 0x1d4651887f1616 0x189c31484390162)) (q (w 0x10843e9886d0af6 0x21f44c1855b082e 0x2fac3238b2b1732 0x12c440887b111a) (w 0x206c64a86d69307 0x3745d287f707c2 0x2b1236bc0bb10f6 0x7343604b898c62))) (q (q (w 0x1ccc307866d0406 0x1e1c3d38419083a 0x1edc593863f0c7a 0x22242ed8b7b12fe) (w 0x21b444385a91656 0x20ec43c8883111e 0x282593c9831102 0x55c5b987630f4e)) (q (w 0x221c2d48b0112fe 0x18c43a78c048143 0x2825b9cb7b1346 0x22044c18b2710da) (w 0x9f42388b408143 0x2c9e2fc88889307 0x2e6622e80df0949 0x1a0a5d2c6490c4d))))) (q (q (q (q (w 0x143a4c1c6891306 0x1b925f5c45f0252 0x18443cf85ad0406 0x9f420c86410c1a) (w 0x2c64341898308e2 0x25fc3db87870f6a 0x221c59588890bb6 0x21e4441888f10da)) (q (w 0x12c30a88811076 0x13e443f479f8142 0x1d420a83cf1616 0x323c3ab84210fa6) (w 0x191c43d897f1346 0x189c31480b10872 0x2aec2bd83bd0786 0x2bc42d38b2b10da))) (q (q (w 0x22343cf86470cee 0x12b40258881110a 0x54c40d479f8142 0x16741ca801b002e) (w 0x1b9c0c987370392 0x1064101863f0e62 0x183430786830ab2 0x1e1c3da86c70eea)) (q (w 0x25fc4d187c50f6e 0x223c59588890bb6 0x130441d88791106 0x221c2d484bd096a) (w 0x1e7c44080a110da 0x12841cb8bda9617 0x166c00e839497b7 0x13e42e18777180b)))) (q (q (q (w 0x1b9c39b8bdb0872 0x157c30685d90bba 0x221c2d488791106 0x1d5c4bf87870ec6) (w 0x21ec3e287751346 0x54c0d680708dcf 0x206c43980410b3a 0x2ec06e8c27071a)) (q (w 0x304a39bc4a50942 0x21d45bb8bdd080a 0xe5c1c58c3d1036 0x1d408883cf082a) (w 0x10e422e84fb09f2 0x1f4c39986d30e6e 0x105c2ac84210832 0x21e444188850dce))) (q (q (w 0x2fc444485a9096a 0x12f44438b2b0af6 0x268c3ab86c70982 0x130c3fb87c50eea) (w 0x21ec256865d148a 0x29cc5cf44f990da 0x21fa373c88512a2 0x291458586e709f2)) (q (w 0x284256879f0cba 0x12e025888110f6 0x2861bf838509cd 0x9aa273c0d112cd) (w 0x9a418f44f98502 0x1cde12286228dcf 0x2a0a3cfc7310f41 0x1dec52185c71632)))))) (q (q (q (q (q (w 0x15d459187c714c2 0x22242ed88791106 0x147443d8b2b178e 0x220402585170a3e) (w 0x1b7a539c88f1116 0x206c5188aa70176 0x284428581110242 0x29cc43d851108b2)) (q (w 0x12c447851710fe 0x117c62e4a839102 0x30c5fb80929617 0x10e41c58497006a) (w 0xd6442850b15d6 0x4440a8804500e1 0x164c3078227006a 0x29842e48a311036))) (q (q (w 0x10541e783e107b2 0x1d0c5fc838d0726 0x1ccc50580750da6 0x176c527841d0fa6) (w 0x147c28e88791106 0x144443d8b0b0c2a 0x1d3c36387870af6 0x105c591877b1346)) (q (w 0x22244bf87630ac2 0x145c43f8a731656 0x21b4443888f0096 0xd64408a8310fa) (w 0x31641e6842b12a9 0x176c3c38b610c22 0xe2c1cc803912fe 0xf6422a88891462)))) (q (q (q (w 0x143428583df07c2 0x1d643d888f110a 0xc34185832904a9 0x3240a886bf008a) (w 0x1b7c363871301a2 0x4438089a31646 0x49443a8a311036 0x1fdc03a8111024e)) (q (w 0x291425984b70e66 0x2c2c01a84ad0aa6 0x29cc30a8a8310fa 0x145c28e851f10fe) (w 0x20ec43c8883111e 0xd602585111102 0x166203ac47508cd 0x2a04302859b003a))) (q (q (w 0x94413b84f10b8a 0x1d5c443867f0aea 0x2c8c52b877b1346 0x1cc43d087c50eea) (w 0x144c43c8883083a 0x2c9c02588810a2a 0xd44bf87630ac2 0x222c436887b1102)) (q (w 0x1304605425590fe 0x2efc252430d8aa6 0x18c430e843909e6 0x166444685a70cee) (w 0x15d4256804b0eee 0x2c8c52b89a30d8e 0xe6644387c50eea 0x166c2d48be704ed))))) (q (q (q (q (w 0x1cac3d08395003a 0xe341d78a0b0e62 0x19fc43c88830732 0x12c2898515006a) (w 0x15d4256887d1102 0x1f143ba8b2314ae 0x2cac44485fd110e 0x21fc445887b04aa)) (q (w 0x1d5c61e84fe8733 0x1d942b043cd9346 0x1d8c3c385e88857 0xd42e08bdf12fe) (w 0x9da278c04b1102 0x22242ba8b2314ae 0x1e84436888709e2 0x12d452284b30e62))) (q (q (w 0x110412a84ad0aa6 0x145428983990912 0x220443c888310fe 0x222c01a867f0096) (w 0xe660888adc84ab 0xcec35f81eb10e9 0xd8c6038877088a 0x166c1908631003a)) (q (w 0x181434a868f0b32 0x172c2e285d90c12 0x1ccc50583cf0e86 0x220c21c846b0a12) (w 0x13bc288883b10f2 0x9da278c575181e 0x13c430e84730f3e 0x15846078251083a)))) (q (q (q (w 0x1d8c3bd8a570eea 0x25fc59187c50e3a 0x220c2fc88890aea 0x19fc025888110f2) (w 0x221c43d8255006a 0x2c82128c88b10da 0x30142cc44f19422 0x1ddc55d888c8bd3)) (q (w 0x1054318838d072e 0x13c421c85070c3a 0x19f2283c87b110a 0x16642d386070e7a) (w 0xf3c13b85c5091a 0x1cc43fb8c290f42 0x12d425984b71952 0x220c442887d148a))) (q (q (w 0x15d4256867f10f2 0x2ba2302c8871116 0x1b4e349868f0802 0x141c21c861d0c62) (w 0x29941cc860509e2 0x1dec52b8775181e 0x2c8c3e2871d0d8e 0x22242ba897f1346)) (q (w 0x944256846f0bf2 0x222c12a886d110e 0x12c288888110f6 0x191c5c64251806a) (w 0x1dc42f442558c62 0x12d418685770f0e 0x1b02186c5a90982 0x71c43b86690592))))))) (q (q (q (q (q (q (w 0x1a3c630834f0c62 0x18342ec85df0d2a 0x1f144bf896b0f0e 0x144441d85a9061a) (w 0xd412886150cfe 0x1ba444387330aa6 0x21e42608a0b0e56 0x220428a85131106)) (q (w 0x13d4184430d8096 0x91459183cd0e26 0x18a419088750872 0x14443498af50c4e) (w 0x2204025803504a2 0xc3444643cd8af6 0x94401a864704aa 0x13c61c285f4861b))) (q (q (w 0x17e42fe830d0799 0xd92186c87f10f6 0x1c742b0866d0c16 0x1f144bf89d512d6) (w 0x25e438a43cd9346 0x1b5c40d8873029e 0x18c41cb84ab0176 0x15ec5f8862709da)) (q (w 0x4444ba87f70bfa 0x142c4cb888d07b2 0x11642568c8b0a12 0x14444408885173e) (w 0xc3401a82510096 0x1d9c30944f590f6 0x320a283c421149e 0x12b4522864715e2)))) (q (q (q (w 0xc443e088748bd3 0x9142fa89e90222 0x1a4c3148321042a 0x15ec12a887b0d1e) (w 0x21b42f48b2b0c0b 0xd4128830d09ea 0xd602585111102 0x16a41138c531119)) (q (w 0x25fc3c3860d0c22 0x206c2ed816310ee 0x17e444485fd110e 0x21ec4478c950fee) (w 0x12c01a855702ae 0x110424b42519102 0xdc41778242861b 0x21dc4f3834f1626))) (q (q (w 0x1f4c0b3816b0fee 0x13d622084948487 0xdc4349828b17fd 0x2fb41a789e706de) (w 0x55c128824302ae 0x22040258511006a 0x12e3198b7a806b 0x1ca2121c9b10635)) (q (w 0x6c1c78639017a 0x110427a861d092e 0x133c271887d0fee 0x20ec43c8883095a) (w 0x18e41d68c968037 0x166c307827d0402 0x1edc341860d0b32 0x159c56485110b4e))))) (q (q (q (q (w 0xf4c1e885c70036 0x1e5c3bd8a071486 0x1f1c530874f0eea 0x15d44d187c51646) (w 0x20ec43c88831116 0x221401a8c7913da 0x22242ed85fd110e 0x6e447887b0bf2)) (q (w 0xd9443a8c9315bd 0x1a743db8725064e 0x4cc09c887712aa 0x14440ba817702e2) (w 0x137c2b7856702ae 0x31e44f6801b0572 0x21ec2fc8885006a 0x298200dc87f111e))) (q (q (w 0x15d43198b75164a 0x281c3e2879710fe 0x221c00d888d1646 0x21ec2fc88890bfa) (w 0x2e245bd40bd911e 0x15ec63c84ad099a 0x223443d85f90bfa 0x2f444582b90036)) (q (w 0x254c2b740bd806a 0x223434e8725017a 0xd463c89ed0036 0x30a200dc87b110a) (w 0x2f655584cf0a4e 0x12b405e804b1119 0x6c01a8c79110a 0x222c2ba8a61079e)))) (q (q (q (w 0x17e444485fd110e 0x2f32025c87b111e 0x22341d58ac9107a 0x14442938b750dba) (w 0x281c521804b0ace 0x15d459187c714c2 0xd463c89ed1116 0x176c2fe8887110a)) (q (w 0x223c43d85f91112 0x2dca025c01b09de 0x223443e87f7169a 0x12b426f84cd09c2) (w 0x21ec2fc85fd0af6 0x326c01a804b0572 0xd463c89ed0036 0xd200dc88510f6))) (q (q (w 0x1052025c4ad0f92 0xfec5bb815100d6 0x29dc349881b02ae 0x27b436e89e50ada) (w 0x6c442887b18f2 0x2f634e899f006a 0x188c43982450559 0x21f43fb8441058a)) (q (w 0xad405e84cd09c2 0x166c336838d0352 0x15d42d486310eee 0x2dec3ba879712d6) (w 0x17f43e28889110e 0x21ec025888d0bf2 0x12b443f888b006a 0x221463c89ed193e)))))) (q (q (q (q (q (w 0x12e00d803510f6 0x17f42bd82551589 0x21ec25684cd0bf2 0x12c15c801b18f2) (w 0x31e44f68c9f006a 0xd400d888510f6 0x85432b8aec8097 0x2aac55f85f50342)) (q (w 0x267c1cc40bd8a52 0x142424e84150d3a 0x2f41ec89e91852 0x17e42b681570ace) (w 0x27b400d804b0a52 0x21ec01a888518f2 0x2f42fe8604817b 0x14a42b385f9095a))) (q (q (w 0x31e44f6801b0096 0x6e442887b006a 0x15bc2b684df13c9 0x12e3578876806b) (w 0x15aa05ec6c90615 0x1ab400d425182ee 0xe6621d801a84ab 0x10942b681770095)) (q (w 0x221426f8aab13ca 0x954440887b0036 0x12e00d8b8f0732 0xe6412a8881193e) (w 0x22342fc843e8757 0x109421485630d4e 0xe6402589e10756 0x221443d82551102)))) (q (q (q (w 0x1094555401b8036 0x95610986908097 0x19e41ccc47d0cb1 0x10842098a4e8757) (w 0x6a42b9859a8827 0x18fc31e88188877 0x17a60fa831c8ac7 0x2292302c4d10951)) (q (w 0x7dc18f460b859a 0x16cc2da88188daf 0x1c064eb8c5e8dd3 0x1afa362c6c51531) (w 0xd8238ac113022e 0x1af2395c2c9065a 0x2ec239ec1150232 0x1d962b387438a7a))) (q (q (w 0x1d9e18e8281063d 0x227c006800b1081 0x1ede093831c8eef 0x189a3bbc0070eed) (w 0x118a3e4c47d08ea 0xf7c65047d388ea 0x20f623d8a9a9077 0x210628680af0a11)) (q (w 0xc62436c47516c9 0x1e7c5f7487584c2 0x1dde44f87768f3f 0xdca43bc42d0ad9) (w 0xdba43fc24105de 0x2d5a440c34705d2 0x9a418d489f847e 0x255635889a292a7))))) (q (q (q (q (w 0x28e0a180a3028d 0x25e6130864b0c51 0x12a24ebc65f0d05 0x2b418c49e7804e) (w 0x18045374a31863a 0x2986296850a948b 0x187a532cc550ced 0x31f455d4a6f849e)) (q (w 0x29343064a739566 0x29de3b9861c949b 0x187a540c28504d9 0x291453147738ee6) (w 0x25ec52c861c948b 0xe2c23d850a94b3 0x2a0e03a84a894c7 0x143c28684771921))) (q (q (w 0x189c142826a9537 0x17843424ab38c5e 0x2b7e22d8a9295bb 0x18ba574c4590c5d) (w 0x2bd622c8627050a 0x116457a826b0c5d 0x2c960fa8c1a9643 0x129455783bb14c5)) (q (w 0x1b1462f4a638956 0x11d425446c58466 0xaba593c3a1154e 0x70c0ce81d304de) (w 0x15d430e4b4d9896 0x2d9651f893696c3 0xdd61ba84dd0729 0xa6a1caca570c41)))) (q (q (q (w 0x160452844dd849e 0xef42544b7386f6 0x1a2c6394b77878e 0x12940138a908d17) (w 0x946254a918956 0x12b46064b7b969a 0x2e3631986689713 0x189a276c4ed0949)) (q (w 0x11dc2324b8f8c8e 0x91c1948306973f 0x15bc29c89ec9763 0x2f1e2f78694977f) (w 0x2ab25e6c04b0069 0x176c3424aad8352 0xea61dd83a897b7 0x1e425eec5750c3d))) (q (q (w 0xc3c13547918c8e 0x1a441fc82810bae 0x175a5efc5eb0d1e 0x1a3c3488501061e) (w 0x1a363468a708a03 0x1a3434983110a19 0x26ec28085cd0b9e 0x13241e38ac50cf2)) (q (w 0x189c0588bdf0716 0x14063e486470c52 0x6942c68c9904d5 0x18a431380b10a02) (w 0xd0c34845018c8e 0x9fc2c58ac30bda 0x19ec57886771376 0x18a431380b10a02)))))))) (q (q (q (q (q (q (q (w 0x133c4f845018c8e 0x34424b45cd948a 0x20840b087d88b9f 0x149c28645ed918e) (w 0x29c62fd887a8d1b 0x1a72584c0d11611 0x1bda53ec32714fa 0x1daa37bc1ed0d7a)) (q (w 0x2f7e499800b000e 0x2f9e11c8235000d 0x2fb611c82351585 0x21125f8c82f0019) (w 0x211645a800b000e 0x20bc00580070e8d 0x17fc0e24bf197e2 0x180458341c5844a))) (q (q (w 0x2116006884497ef 0x2fe618e81f50319 0x2ffe281847708cd 0x1c005800d1091) (w 0x3641594c059196 0x21a44db4c078376 0xa1c18c4c0d8c52 0x309e1a18c6a9827)) (q (w 0x195a618c47708c5 0xe40834a7f94fe 0x30f620285f48073 0x26f4626c6930d22) (w 0x317610685f498ab 0x15e2630cc850d1d 0x304a2fbc5a50bee 0x74c1124c1384fe)))) (q (q (q (w 0x29fc32a4c7383b2 0x31e62bf862894ff 0x31f648b84c31009 0x1eae0b384210f55) (w 0x69e360876f034d 0x14f42b68403028d 0x320e0dd82b28807 0x13b2229c4530715)) (q (w 0x13b61bf838508ce 0x2512642ca8511e5 0x18cc3f54c878c66 0x191c34847eb8fde) (w 0x323e2ba88a0991b 0x304a648c33506dd 0x7dc61e4c95843a 0xc6261ec6930d22))) (q (q (w 0x18c45cd4c97867e 0x328e17883729737 0x329628884ad0ad5 0x329e2528b3501c5) (w 0x8ec0da80770449 0x10bc218838a9957 0x19ec1e38b6c885f 0xe045b74b6d8cf2)) (q (w 0x2dbe5b6865908fa 0x73413c83f11545 0x1a14341860d0406 0x1432551c6a10c1e) (w 0xdfc21b4cad824a 0x17fc40d4435886a 0x206e2d4860e886f 0xdb2658c3450f6d))))) (q (q (q (q (w 0x12ac4f84cb38676 0x194c19f8690996b 0x2cde3588b36996f 0x32ca65cc551148a) (w 0x49c2854cbb85e2 0x29de53b8598997b 0x119c5f48005074d 0x1a842ed878e997f)) (q (w 0x7841e385be8f1f 0x276c46341e18cea 0xb8415645bf95c2 0x15d44c787c68ceb) (w 0x229425d87f8931f 0x1fd425d878493b7 0x33061b3836e95c3 0x201a661c2e10cf9))) (q (q (w 0x2492662c4b50976 0x331e6628813096e 0x332647d84c31005 0x8e4665c2dd06e5) (w 0x1894058826e999b 0xe142194ccf850a 0x33244834cd18702 0x12dc4724cd3998e)) (q (w 0xa141564cd59002 0x1b2e365868499af 0x2d0a66cc6011049 0xdb266dc4a1077a) (w 0x9ba66ec235069a 0x337e15882ad0152 0x1a62670c21f0559 0x338e1c285370bea)))) (q (q (q (w 0x33961a5834717e1 0x339e17882eb17e1 0x19f259fc2f3167d 0x20aa674c4a1077a) (w 0x5ae4d687cf02d6 0x27b24d6c52b1385 0x15ba4e1c56d098e 0x2d40874ceb954a)) (q (w 0x33be266883c99db 0x13a61bf838509d1 0x21b23d8c2130f61 0x1204345486d893e) (w 0x2ffe0578bfe8d17 0x22020b5c16b0bd9 0x5e443f45ed82de 0x33166628cc89103))) (q (q (w 0x2a6262fc6a518bd 0x345614a998d42 0x131634f84c49587 0x173a545c6a11515) (w 0x152c18645cf8a9e 0x320e0708c82861b 0x30e2243c4cb090d 0x15344d54c398782)) (q (w 0x3326522801a9357 0x1ce2395c69f0e55 0x15244aa47398a9e 0x2dce0c48b7292ab) (w 0x33a25f1c6b117c5 0x28e45b84ce989a6 0x112e1bc844a96e3 0x2d02654c3891951)))))) (q (q (q (q (q (w 0xddc1eb4b418b0e 0xf5e35786c486ef 0x2db2362c1850ded 0x17ec5fb46f7947e) (w 0x2656353899496db 0x2f9257fc69f15fd 0x161440c4be58d4e 0x104e35684129033)) (q (w 0x158a374c5830dd1 0x1aa421545638b0a 0x272e34f89ca8857 0x20604080030105) (w 0x20e073800501d1 0x121a073c6ad1631 0x152c27a40e98a82 0x13d63538b74890f))) (q (q (w 0x2c92298c53118d1 0x1a945e9454b8012 0x29f63528a7c9633 0x1c2592c6a71815) (w 0x32725bac6b70da2 0x14141f34bd38336 0x22d4422450580b6 0x21a432d8628908b)) (q (w 0x2ece0118bb2916b 0x142a5fbc1bb1895 0x15d42cd4c0b8a22 0x33c616b836c98d3) (w 0xac2679c3a70951 0x6f437b4cf58046 0x253a67cc2b119ef 0x2f0a67dc9430b52)))) (q (q (q (w 0x2f0e1c0838508ee 0x2e267ec6ef035d 0x9746704485890a 0x24fc2d4894a99c3) (w 0x24f42d4894699ff 0x2c00687609a03 0x340e11c823517ce 0x341649588cd05ae)) (q (w 0x1c005800d0f09 0xb5c1708d07926e 0x23d2684c1d9046a 0x87c1584d0b8c02) (w 0x241431989089a1b 0x3446053831a9a1f 0x3032689c0dd055d 0x110430e4d1584ca))) (q (q (w 0x346629486949a2f 0x206268dc53d1549 0x18cc49d4d1d883e 0x2f7a68fc9371266) (w 0x343c289dd0c66 0x348668f80070016 0x348e11282a30631 0x1c005800d0321)) (q (w 0x9645614d258b12 0x34a6006818a9a4f 0x34ae1108a3d0016 0x1962696c2351939) (w 0x86c1b64d2f88f2 0x1bca698c335147a 0x1b9438c4d338402 0xbc411c836c8e33))))) (q (q (q (q (w 0x34de2ff857a9a6b 0x19a24edc9db112d 0x11643134d398b52 0x34f622c8b349a77) (w 0x1da269fc1270a19 0xd04693476987c6 0x349a6a0c31f063a 0xc626a1c23f0482)) (q (w 0x47c18b4d4584ca 0xa41574d478672 0xaba6a4c265188e 0xa601481b71a4e) (w 0x1d1a6a5c6710e65 0x353601180a700a6 0x1a4a53fca7f0d21 0x2a7a5ffc7a517fe))) (q (q (w 0x353e25284ab0776 0xc3221bc4371061 0x140c2314d518976 0x29fc27886569aa7) (w 0x355614584f1989a 0x33d26abc5fb1899 0xf0433e4025804a 0x96432c4cf58786)) (q (w 0x1dcc2cd465984ca 0x3566053831e8ee7 0x187a6adc5a90b35 0x84c53f4d5d94ae) (w 0x1b8467e421389e2 0x358605387469abf 0x302a6b1c3cf0a1d 0xc3c1b64c0b8872)))) (q (q (q (w 0x359e25d89949acb 0x35a634f87b90989 0x2e6e27d8b9b0d0d 0x330a6adca351ab5) (w 0x18fc0c943ab8756 0x19e41cc867c9ad7 0x15ac0ed8c349adb 0x199a61ac17d06e6)) (q (w 0x1a7c40c86e90972 0xbbc0be83729adf 0x35ce127829c9ae3 0x3492365c6cb0c3d) (w 0xc6a6bac2db05ca 0x343fa4d77867e 0x202c003880b0016 0x2c003879c9af3))) (q (q (w 0x28c26bdc92f001a 0x1c0c64d7d83e2 0x1c4274d7f801a 0x3606476800d0016) (w 0x19e26c1c25b0559 0xcec18c4d858c8e 0x34406088029b0f 0x36263548c489007)) (q (w 0x2c006800713bd 0x50402780689b17 0x1aa44c24069828e 0x363e2a688249b1b) (w 0x200c3fc80c3112d 0x5640ae87e09007 0x3646005800e912f 0x1d8248ec91d1b15))))))) (q (q (q (q (q (q (w 0x362e005800d000e 0xd241b74d939256 0x2f7e0068bde9b2b 0x365e2ec83cf0b91) (w 0x2542531c45914c5 0x25426ccc3bd078e 0x336a6cdc3b90782 0x1684054818f07c2)) (q (w 0x1efc69e89510c56 0x36641c58c010902 0x142c5578a63152e 0x1a843e34c0188b2) (w 0x3676068829e9b33 0xd826cfc26117e9 0x7ba6d0c2bf02b6 0x7be18383090092))) (q (q (w 0x161c0e5827b0325 0x163c2c586769b47 0x369e357835e9b4b 0x36a6406815b1061) (w 0xdc25c5c2c11715 0x17ec0fc4dab847a 0x18aa0fcc5d70a62 0x17540fd453184ca)) (q (w 0x8fc1b841fb8afe 0x175e4c986688bab 0x2f8a4c9c51d0e61 0xcb45974be3859a) (w 0x30de20c8c36965f 0x1cca6d6c6710f45 0x19026d7c51f0a3a 0x264a6d8c27b1b5a)))) (q (q (q (w 0x18fc0d349938a3e 0x640d841a78c66 0x275e4eb855a8033 0x198630786610d09) (w 0xc6a6d9c05f0279 0x1dfc2e34db5823e 0x36e628b855e9b6f 0x36ee25e84c11031)) (q (w 0x19ea6dec1170d65 0x36dc6cc4dbf89c6 0x2f434e4dc18bb6 0x15240b18a08817b) (w 0x27c41ef89d89413 0x15ac29c842e9b87 0x2da44e28dc58ade 0x18bc43484629b8f))) (q (q (w 0x372e0d482a09b93 0x2e6a6e6c60111c9 0x21425cdca071442 0xbbc4284dcf8696) (w 0x17b41b883730696 0x8d44284dd182de 0x37466e885ed0472 0x32be1c28527195d)) (q (w 0x373a6e9c1a90449 0x5dc1b74dcf868e 0x375e5218d989bab 0x36e635084211b71) (w 0x27126ecc0cd0d65 0x8f45fe4ddb884a 0x46c28b870697fb 0x4f22a4c6a30a92))))) (q (q (q (q (w 0x334c4c042118422 0x36863578da08e0f 0x19126eec9ed0acd 0x1bb435c4ddf88da) (w 0x1c1e52287068ddb 0x184223fc47f028d 0x136c21746118842 0x1a4a26dc56b0ada)) (q (w 0x105c5de4de18c8e 0x378e3538d38977b 0x37626dec1131b79 0x15dc2cd4dd9818e) (w 0x379e175836e9bcb 0x2aaa6f4c2b50539 0x37ae2b6856f0a7a 0x188a43ecdcd10f9))) (q (q (w 0x9aa6e6c61f1bbe 0x200c4134ddf8162 0x145c08d8b9a9bdb 0x28263588a089737) (w 0x27de08d89f71735 0xc2c183809d10c1 0x19c412581ee90c3 0xa145b741ef8df2)) (q (w 0x15d431146f98dee 0x2e6e06a89ce96df 0x2f5a6f7c6311329 0x284c6c28de1078e) (w 0x16f41e3867a9be3 0x2fd26f9cc630ca6 0x11c43214df584ba 0xab2321c6690cda)))) (q (q (q (w 0x26526fbc281050e 0x3202652cd69194a 0x4c42854c8184ce 0x16a44da881a9bf3) (w 0x6cc66f49b58d56 0x37f623c8b069bf7 0x15aa6ffcae3085d 0x2ec1584e019556)) (q (w 0x381629f86949c07 0x136a6e3c17b1b8d 0x3ec047417b82f6 0x95e37f825689b7) (w 0x1bfe4a78517122d 0x95a611c1f51845 0xd9212bc187013a 0x2c6c3e84e07845e))) (q (q (w 0x1c641984b1b81a2 0x1c6615b86b88663 0x38261c585bb0cf9 0x1f6a1e5c3cb007d) (w 0x1a2c33d4e0b8842 0x157428b88e68d17 0x297c30587f89c1b 0x297c54687fc8c17)) (q (w 0x200c06287f094bf 0x2c6bf40c58912 0x194c176867a951b 0x383e3238ac49aff) (w 0x1b7c3ab848f09f5 0x125a708cb011346 0x2c0436f874f09e6 0x24cc5ef4e139346)))))) (q (q (q (q (q (w 0x1fb416087d497bf 0x1742e98bfa9c2b 0x174e0c582ac80bb 0x2fee3f785170fbd) (w 0x19f270bc90d1805 0x46c7084e19856a 0x386e08d86de9c23 0x160e2c385830ccd)) (q (w 0x23e647c80d11131 0x312451083eb09f9 0x50a70ec5151646 0x346c84e1f80ca) (w 0x140964d91800e 0xd4c70f4e218006 0x388e05a81049c3f 0x38960928121109d))) (q (q (w 0x344a2e9c18f0ba5 0x2d02713c2d904ba 0x98c6da4b41876a 0x4141e48bd69b6b) (w 0x196433d4e298212 0x38ae12787c08cb3 0x38b612280bb0e4d 0x38be176864b0cf5)) (q (w 0x23c2718c2610635 0xb0447a4e338bb6 0x2dc0844e35912a 0x93c22086229c6f) (w 0x38266548e089c73 0x13fa16ac70d05a9 0x2a32386c11907a6 0xcec2784e3b8412)))) (q (q (q (w 0x2b0c0068dc89c7b 0x24f469c89469c7f 0x22dc69c88ba9c83 0xd341a48d249c87) (w 0x6841a48c4c9c8b 0x39260bc83709c8f 0x1ff22eac3370ba9 0x1fc2725c16302ba)) (q (w 0x384a0b4c16302d2 0x2152709c4b70186 0x2156006800b000e 0x35e2726c4211309) (w 0x5840ae87cd047e 0x200426188f49c9f 0x245c08d88ba9ca3 0x215648788549ca7))) (q (q (w 0x157272ac4c31175 0x2a346c34e579ca2 0x396e5078d271cb3 0x253a72ec7e51b21) (w 0x1fea72fc8150986 0x145c47b4e559caa 0x397a731c55d1cc3 0x398e7318e570a2e)) (q (w 0x399612081731945 0x22ac45d873d1ad5 0x5444d580bf1086 0x1fc239ec58702a6) (w 0x1f320b3c16102ce 0x59e0b387cf02ba 0x337a455ce3311ed 0x1eac4774d6b9bee))))) (q (q (q (q (w 0x37de40088f50fb6 0x399e47b8e330d11 0xdaa5b2cb651585 0x2eaa734c173047e) (w 0x30c3e286df0e9a 0xd2c1a388549757 0x29d61a78a749cd7 0x1e7a736cac3143d)) (q (w 0x1f245b84e6f88e6 0xe142408b069ce3 0x31f470649b7936e 0x842706ce631232) (w 0x39a2108c34b06d2 0x46c48c4e638696 0x1840a24e69917a 0x227e0b9889e9ce7))) (q (q (w 0x17c273ac34b1811 0xf1c62b44ed89da 0x9641d585bd0702 0x25ea1d5c2e1169e) (w 0x1fae3f689890fd6 0x2d3e00580071a51 0x189a12ac2551899 0x315e3238a1310da)) (q (w 0x2d621a6c34d0ea5 0x1eac3eb47538b52 0x37f23d5c8bb116e 0x1a4c34a86570bde) (w 0x37f60b981409a53 0x39ba73bc06b1475 0x26543d38419083a 0x16a44bf8d8d1602)))) (q (q (q (w 0x1f942f68d909cdf 0x1d3c18647e582c2 0x2bee06a8afa9b23 0x1b941be85e501cd) (w 0x18f431f82d10e1e 0x30dc3d3897b16b2 0xb464bf87870b52 0x1b963f485db1035)) (q (w 0x176c643470f8fde 0x24f43198bda990f 0x1f0a5edc943127e 0x382c4c24e798bb6) (w 0x1fae21087ea9cf7 0x39f64bf87a7130a 0x39fe19c816f06d5 0x1fb2740c9891531))) (q (q (w 0xf842e946118c22 0x3a1631989949d07 0x1e123d5c7ab0ff5 0x1412743c7610ea6) (w 0x162c60043f987f2 0x162e0c18da28a0b 0x340a062c2930189 0x15343864c019256)) (q (w 0x340e0548d108e1b 0x30da61ac2ef1869 0x1a9c40d4c378d42 0x34462a38db89037) (w 0x2c526d1ce4f1c95 0xe0c6364b158a6e 0x2f0e23a8bc298db 0x34ca379c1850de5)))))))))) (q (q (q (q (q (w 0x6240d34d33830a 0x2c262a78b08834f 0x141a46cc8d91c2d 0x61c12645078d5a) (w 0x1be651f86f8849b 0x1e7a4ebc6a913ad 0x151c4fb479f8b06 0x27de3578c328a8f)) (q (w 0x31b258ac64d1629 0x161c0d343c18782 0x30ce16b8d30834f 0x1e325c5c6ab1715) (w 0x17ac0fc478d8d42 0x151e351854683f3 0x31b64778c8512f5 0x119423b83851885))) (q (q (w 0x176c3f44c439496 0x34c6309860f0842 0x2a0e5d980271505 0x39626dcc20d1519) (w 0x16a42834e179586 0x332e1208cca8a0f 0x24826cac2d71b29 0xb3c68e4e4f8bb6)) (q (w 0x183c309863f0c7a 0x201a167c6670cda 0x38f24e0c0c31382 0xcec53f8b97041a) (w 0x14242078b069a3b 0x55c4e08a3a881f 0x38f616b8c909383 0x2e062b78b8109d5)))) (q (q (q (w 0x260272cca431035 0x348468388510976 0x2b847434e899af2 0x36466c889a295c3) (w 0xc645188123031d 0x98c6a34e8b95a6 0x2d6457f8cfa9a8f 0x14e423f856a9d1b)) (q (w 0x1f7c0ac880488ff 0xb747444e8f9052 0x8fc6834e91856a 0x332c1b7837105ae) (w 0xcdc19a8d069d27 0x15b44cd8c289d2b 0x1ede19c87b69d2f 0x341a74cc3471239))) (q (q (w 0x3a7644f8e9b868e 0x206a74fc9c50add 0x25845ac4ea18bb6 0x12ec4074ea3998a) (w 0x345704ea59206 0x214642880070016 0x6a570c5290ad9 0xce466f4ea78472)) (q (w 0xdb40ce8cc90366 0x3a9e0bb82dd1d4e 0x25ea754c5ff0035 0x63a4b7c81b12de) (w 0x18cc4b74eab84c6 0x248c490891f0bb6 0x15d452c4ead924e 0x334c73e8eac94b3))))) (q (q (q (q (w 0x2c4c11e822702ae 0x331a756ccc906da 0x1fb42ed841302de 0x2494483894f128e) (w 0xdb4113823d1d5a 0x39f2209ccc902ae 0xb7c0b98cd302ae 0x249c57f8922920f)) (q (w 0xb7c66982b5120e 0x1e9c0b987ea920f 0x241c492897f130a 0x55c20982df19a6) (w 0x3312209ccc90bfe 0x55c705898502de 0x33242fd84128fd7 0x241e7508c008827))) (q (q (w 0x33165ac8e8d19fd 0x39f648084bb1019 0x104a746c6011159 0x17ec00d441382ee) (w 0x3ab655186689d43 0xd2c757c6011b01 0x104c7538cc9068e 0xb5c744441382ee)) (q (w 0x3a2611a8239056a 0x341c69089951801 0x334c744836f068e 0x3a9e2ff82350472) (w 0x348460084b51329 0x37442f6891d1a0e 0x8e411a85ff1d4e 0xd2c16f8e909ba3)))) (w 0x2b06560837106e6 0x37462098cc91ba2 0x636c60118d9 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1324114368224616471),(13,1425502),(18,101167351849095),(20,68915671629080378624761991),(26,9335174022963675136160),(28,65289410570967669760229511),(37,9187505493132019638479),(42,783720353071489158),(46,130305953980587),(52,66498447197157976790171792),(58,1089990971155439762),(64,113261375783055),(65,117659959230615),(80,1117015867454570701),(81,990895282853142668),(94,4722789854223926640666),(98,83568722632727),(115,1657384043413250121),(116,1139544310817661081),(166,299598114081900267279946555406),(179,83572548182049),(180,83569393803297),(181,123158188392481),(189,1026944424863801489),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(205,1116994424628682904),(211,37783396502000237560561704),(215,1324087979945549830),(216,1324114368224616454),(224,574474002033400409435051335854),(225,1035923583082487942),(226,55012618834602977764950150),(240,15638143161),(246,1342104577746755594),(247,556754126814229462107906768901429443002402),(249,8966176069101918019757),(252,626468692609219500911581560987),(253,124806113878154),(264,7121276475701340618900),(265,76473708765685620539818161),(289,8965964399367460831366),(294,2028404386284037923462673126735878),(296,123709823844545),(298,1139544861848338609),(299,282270278373146871828672757766),(309,837769598330101906),(310,1089971177462849682),(311,1089973376486105234),(315,921139219441970303187357958226),(339,139104060408001),(348,133605763907758),(359,4193041014238048305398968373240165719806779409),(360,95792390634994998790036855996836598040952471793451032),(361,614054529363309102598229131288),(362,2434136759790973803798492227059736),(369,100616656593031),(379,7084382990303103352984),(380,74960522106096258303393944),(390,12618090910408166268950),(408,307039355139028688265558687778),(422,1139544861915488429),(435,8412584596255769239727),(442,30226318708690562383929350),(443,32040223946946570214768650),(446,14794739153262386675778),(458,1878064824006098994),(460,1135041812513890484),(468,1035947225669755014),(469,5111783787408283524468123253457064),(475,127243279833567804797796360),(480,1135044011537080521),(485,1049431081818857606),(486,316949223642192429954210660384),(490,1486237360156401674),(491,37782879826512643830841361),(508,128657693171867),(510,62871706699349633019265160),(513,1013422628717985940),(518,7969961829225159319755),(519,8634067138824709480652),(521,5111781311527614657895014249529438),(529,247617025176164643819313709072),(531,1026937277300465809),(533,299616552193190518950048956448),(535,1026944424327389329),(538,123159329751184),(539,835614),(541,1612413472376422503),(543,76473745623141674552754376),(547,1026941125121343642),(548,12470404365078758055954),(549,282280555275775397087943393298),(550,12470512453668838203410),(553,8412683687543608770707),(575,1013427026764497036),(578,1103480874954039442),(579,12618090910408166268998),(610,14020088512500852293692),(612,1121521666105204940),(621,537328847096122237376208683148),(622,11437499272096421175334),(626,13208765036330985783399),(627,86441553801713007995387935),(628,1008925627905581208),(630,343045836833105281955892705859383111893138),(632,76473708765685620539818156),(634,14020088512500852416604),(636,851282596369686674),(640,9335174031210683580598),(642,1094502817254269082),(643,299612622926008840273195696145),(662,1139536064883155144),(663,125359158419656),(664,1099011913835569335),(675,8458542304514273450104985848602655),(676,309514329630138465305336471574),(677,8929066404873044705419),(689,309521584144417456451582492706),(690,1139540462862082203),(699,194621209395299),(700,16242262243),(701,15705358563),(702,16242229475),(703,1859759),(705,1693423836756484184),(709,1819518574713471015),(728,13208413748962376736809),(734,128108541313192),(735,138553499058305),(742,136903761969247),(743,12617969311018801094687),(745,828762946549137542),(746,869297544030847121),(747,4722911482203211546680),(756,846779546028163211),(758,12953493657),(760,138554371817676),(761,138554371817644),(762,130307833036972),(763,1089998668676251814),(770,1013428126947156118),(773,1116992773347090489),(776,911198827628094809293187719216),(800,13724918087124272185396),(801,7627107077052457967525339045756980),(802,13724936103172250435636),(810,1135043461982863540),(811,1117027414004367540),(812,623997043402050974995499638963),(813,1135043461982617780),(816,7708226811946787259663774789345328),(824,15089887047994768236578),(826,1121502422369714342),(837,9187568541327712297144),(838,1013430326440575130),(846,28992077918),(857,14351864145614343323654),(858,13651153631026661179442),(859,14647012050793696149510),(860,14315123789751604543522),(861,2312442300355490579888528234397714),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,3449143),(866,19949416044135956002979846),(867,3514655),(868,3547451),(869,316950433269082905973854011442),(871,3186959),(873,1139544861848600785),(875,1058448728716075162),(878,1013422079767593088),(879,4722789838828884672534),(880,14499591230488700059682),(881,262473513392650549699564290058),(882,7464506133608252709607241985425424),(883,1094477525197996179),(884,309521583849251543470790049826),(885,990912328437547147),(886,10884029392041627942946),(889,30225285546889652440727562),(891,1121530463070388391),(892,76171514204267911373545639),(893,282280554095039643588122443794),(894,1135013221050491004),(895,9298276025712023183453),(896,2596457946921626782605488307961888),(897,3383607),(899,614085967227338116651662868536),(901,3547447),(902,12765628834200420605963),(903,7464550726651088233947452372549648),(904,3121467),(905,3416379),(906,123615100291544634567647238),(908,960671696029278924051612762146),(909,80273610948675),(914,3547457),(915,4722789852024635015190),(916,2028448957264014187361744988487686),(917,11806479223652350337056),(918,14647165200672710262850),(919,3252597),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318099),(923,1666430276136091730),(924,10551929453568162258958),(925,80273610948709),(926,26127107312885360010047456800451178254117927854094),(928,2028466291749516060052333485178886),(929,125359426871496),(931,80273610948638),(933,7121285487298574753916),(934,3449175),(935,3514711),(937,4722911475055714828344),(938,2842911),(939,3514715),(944,1035908187906162790),(946,1026944424595816648),(947,102816485294234),(948,1058466323049701515),(949,1089951383434608754),(952,3383655),(953,35063091988392191935791142),(954,3449191),(955,819754099772031030),(956,3023211),(957,3416427),(959,3481963),(961,103366643761179),(962,1116972981198831736),(966,563008783602286640),(967,563008784273490000),(968,9335174031210079281335),(969,102816753819802),(970,977373487780929670),(971,3449203),(974,1053922586415644778),(975,511805950012342414503419243233543486767170),(978,136355885244595),(981,5030607090344344610915715207610424),(982,136355885326525),(984,130307833077937),(985,11806479192865622130736),(987,120409476784298),(988,25569525854),(991,133605831188693),(992,4722789854223926706202),(993,4722929496601989464156),(994,28186771550),(995,28455207006),(996,133605831155925),(997,9334921798841869369497),(1000,10551929453568162258970),(1001,981904030141407378),(1010,477896845173195353846318374943),(1013,37222724827722458695650581973425725534),(1018,684627416971264024),(1025,963870386016215063),(1036,309517956149306867213540851746),(1037,1657391190574424112),(1053,73148683047312037668110543),(1054,8412728729038447386824),(1056,120960977551507),(1058,837768498281513018),(1060,864771402066083904),(1061,563003285842886688),(1063,113259496685702),(1064,337598327915369054464416913750905064243256),(1066,981883686357368922),(1068,67706967152371988312326240),(1069,4722762847470307696671),(1070,125903880405126),(1072,52174511276858908223245567086349860904),(1074,122408203798455938494070850),(1076,133605831123122),(1078,119861331779735),(1080,1135006073687965820),(1082,1094478076094881962),(1083,1013430876330262673),(1086,1753174),(1087,869287647553724561),(1088,106114214731921),(1099,1008885483583037465),(1103,12953428113),(1109,138554170261613),(1114,9298276039463032750258),(1132,65891032380411818996760648),(1148,8043744286519219970071),(1151,15369683039),(1155,61149153238214233394747677820184256560),(1166,1008905284121591904),(1192,1094495120471548102),(1193,1094478076094660755),(1194,235301998436383),(1195,196819561537603),(1196,196819561537571),(1197,125359158403281),(1198,837771247530205330),(1199,2629919),(1200,1117019166458323040),(1201,9150621011629736509529),(1202,4722789856972772868128),(1203,10551947470165694996502),(1204,708176663915671775896394014742),(1205,3449209),(1206,3088705),(1207,4464634542775027302448),(1208,11806344084876599492625),(1209,8264979067335235330075),(1210,1026940026482163865),(1211,990912328639324367),(1212,1121529913046163637),(1213,1693419988130259032),(1214,8486484160886587252763),(1215,27717009502),(1216,4722911482202540408888),(1217,4237315833064303522959802078134545244209348674),(1218,4722803383716452892704),(1219,4464634540025912688710),(1220,1035907085978312785),(1221,2028448957264014187371642338213922),(1222,3481959),(1223,38689869460746878073749542),(1224,69519986937908557633470598),(1225,122408351372412926619615298),(1226,544999333499224152),(1227,1058466873409683663),(1228,100617260548153),(1229,1026940026280878283),(1230,3383667),(1231,3547423),(1232,2515288693821595256373964144181282),(1233,28723642462),(1234,101167352135703),(1235,12986944728738331566097),(1236,8412683683694915035271),(1237,10551947470165694996494),(1238,1026944424796749978),(1239,1020099165956288421698866642976),(1240,1094477525801844870),(1241,11437526296992653131814),(1242,931042135182645055383241498685),(1243,623996742240606324399093170361),(1244,118211527385238),(1245,837771247731761298),(1246,139104596893867),(1247,2629947),(1248,4543658406599792493329185654431758),(1249,68917073743778261719703712),(1250,1026944424662892697),(1251,1121523864993988761),(1252,1139547611231568050),(1253,37783396497499936804028481),(1254,139100771729562),(1255,963850593868234838),(1256,55314591967526261657600136),(1257,103912170848286),(1258,3514721),(1259,63145469517485573163278127267844948048),(1260,14631485535),(1261,9150548930945954291766),(1262,1134987379708313724),(1263,1008886590141939808),(1264,9335079445721628926112),(1265,9335079445721024561305),(1266,1139536065151606984),(1267,972895727079514247),(1268,1139531116141191322),(1269,1572928),(1270,1026944424327389391),(1271,138552827412575),(1272,14362984543),(1273,7822338331537795268742),(1274,36574286084320138514333728),(1275,517282369375258673271751436169384236122146),(1276,16980418780),(1277,76472860111866094232944800),(1278,2547999),(1279,869298093920985248),(1280,1139516820342284448),(1281,9335079442422691348680),(1282,9150593984536427307062),(1283,3416445),(1284,436884902009831455),(1285,14315123807345938333762),(1286,7121280982050149761170),(1287,16980418748),(1288,990912328639307915),(1289,1139547611231617208),(1290,133606032556210),(1291,1139516821147631770),(1292,8264983612170240573536),(1293,986407080079573139),(1294,824241204979908742),(1295,1139547611231699122),(1296,3416411),(1297,16644833409),(1298,136354475802753),(1299,14362722399),(1300,8929260079443331440723),(1301,8929206021953145167936),(1302,1612355193964904486),(1303,136353804124255),(1304,103366643761299),(1305,1053905541636317214),(1306,1089999759597133854),(1307,8634085096041432768608),(1308,16309330130),(1309,4722789838828884639758),(1310,869297544702107818),(1311,16711983288),(1312,1117018616703426774),(1313,3481969),(1314,1835103),(1315,3383659),(1316,37783396492995787353686090),(1317,8634062630277010899082),(1318,1670905837747241040),(1319,12986944728738331623441),(1320,2028404384168011861222355525255174),(1321,13872496535615719538744),(1322,1135043453391888414),(1323,3416435),(1324,36574286205940421083463762),(1325,9150639008432972570679),(1326,828762947891413043),(1327,1116998270905163831),(1328,9335079442422691332250),(1329,8966144560948835467414),(1330,76171514204269013838307544),(1331,53174251825758666165099982740552876064),(1332,13577380156183648010257),(1333,864757652734271518),(1334,1117027414004408500),(1335,13651113095330338922551),(1336,1925326),(1337,623997044361362754163825082568),(1338,139101174431889),(1339,35063091988392191936053318),(1340,11585073225236054728730),(1341,1103514963975757970),(1342,4612109392530448465962),(1343,9335169527061367193780),(1344,1103514961828012178),(1345,73148055835457595490033799),(1346,1135020363916157043),(1347,1139544860908855483),(1348,1657454966879551568),(1349,1711436585058926652),(1350,1026919682631098536),(1351,68917073721256414755258518),(1352,8486470663288824971407),(1353,8486470663288824971398),(1354,1013428127551529110),(1355,1094495120404332698),(1356,1657393389530382384),(1357,8412701700842472407194),(1358,1058469622188753101),(1359,1026942225639637192),(1360,1103507267595632840),(1361,4237642504136466479389822913818292476390613026),(1362,1026944424662982860),(1363,968389382498336903),(1364,564568668109027016408521334934),(1365,1121521666642092236),(1366,100615380688935),(1367,120410617782426),(1368,316950433453550335714759475250),(1369,8966135548799832473746),(1370,1026944424931451080),(1371,8634112159971199967296),(1372,564568668109040527207269261515),(1373,9187577553475574890696),(1374,1121515066820534441),(1375,9335169527061367455956),(1376,41875712504034219277475964980630126686),(1377,1026919683100868776),(1378,9003105606939157643476),(1379,7121222423158688219275),(1380,9298280542513307254996),(1381,1094477526070509718),(1382,123709555318944),(1383,69521315274641193637101768),(1384,1094477526070542490),(1385,869297544030929050),(1386,123709823721632),(1387,139104060407869),(1388,9335169527061367455961),(1389,990912329109119178),(1390,114852675792886373519163437),(1391,69521315270132641979064454),(1392,1139534415481405600),(1393,123709555384526),(1394,1094495120471548054),(1395,1139539913039519898),(1396,1094498968963571890),(1397,1094498968963555482),(1398,1139544861244612796),(1399,1121530462063894697),(1400,136905573990569),(1401,118211594494102),(1402,1094498968963571893),(1403,10551929440923711389721),(1404,1094498968359362743),(1405,828762948898070675),(1406,134702725243050),(1407,4612231017210527285304),(1408,4722803383716721393696),(1409,4722789871818260496410),(1410,1121520016703504534),(1411,8634067138824709456076),(1412,26296202859679909463449614),(1413,133605428519059),(1414,23287824478),(1415,7505387856700126030729720984199195),(1416,1630371791766306890),(1417,106115490054297),(1418,9335147004664445837516),(1419,1040449725517127830),(1420,4612109392530448449568),(1421,26296202859679909463449626),(1422,139101174431904),(1423,1040449725516931207),(1424,73450582456316567458594962),(1425,27918336094),(1426,500916249595990120877827675837286534676546),(1427,968391031765778567),(1428,106115422945433),(1429,1925294),(1430,1013428677374058641),(1431,123617277192009961460531234),(1432,4722789853673566847002),(1433,316949224343231763948600229968),(1434,118761685926023),(1435,3579091739248066830361),(1436,118211594076231),(1437,86441553675596823252877329),(1438,106114684551225),(1439,1121520015226929305),(1440,2434178864865653283477311055216692),(1441,8486475169637500305608),(1442,118211594469465),(1443,1121523865061089449),(1444,75264635318071910108684488),(1445,1121520017039089872),(1446,599232499111764944048062873734),(1447,1026919682631073959),(1448,120960976576587),(1449,14631157855),(1450,130307229155533),(1451,106114684657824),(1452,4722911475605470642232),(1453,1612355193965133894),(1454,869295345343209638),(1455,950360688727310483),(1456,13651113095330943262802),(1457,1139547611231781084),(1458,6789212565475876470904),(1459,62870046267194771252543623),(1460,15101173905),(1461,13208332681418425622535),(1462,990912328639283375),(1463,13651108587333000773682),(1464,9298276039463033012434),(1465,29922832695026112912244742),(1466,19948530483311984024567814),(1467,128107534688406),(1468,11437373169657520209951),(1469,599232499111764944048062873743),(1470,106114683740217),(1471,12765845008632473411666),(1472,74961702814824861019668632),(1473,9335151509363786260680),(1474,1040450275608510671),(1475,1612380482799722594),(1476,118207567044679),(1477,4464535439940503601184),(1478,113643749973274493660758072),(1479,1139547611231699154),(1480,1121530462130938039),(1481,95667175825457),(1482,14020102025498824892508),(1483,1139516821147566234),(1484,1094493471136735379),(1485,64684283546847403920375894),(1486,123709823778969),(1487,1089992620221554834),(1488,145657470096019569166547312004427082432546),(1489,1139540462862344379),(1490,1121529913046376658),(1491,120408201453626),(1492,120960977158227),(1493,4462672369229669101747390197784601),(1494,990912328639324365),(1495,1040449725516660871),(1496,11585118260682304167978),(1497,118211594018951),(1498,106113609998385),(1499,15975456864322930016288),(1500,106115489857593),(1501,1121530462131069129),(1502,1657454969027035240),(1503,8412728729038245978272),(1504,139104597278907),(1505,1013427028308377744),(1506,118761685827607),(1507,1139531665762648237),(1508,101167351095319),(1509,1139544861848600780),(1510,76473745596118427319787680),(1511,118761684885527),(1512,940909693458729988909940834361),(1513,74960522101592658407694488),(1514,38689463510759173253365792),(1515,139103523545288),(1516,1139540463399272636),(1517,7707939644316080791568356947574844),(1518,13651113095330943262770),(1519,1089970077414260850),(1520,6494033124651959435400),(1521,11806461196059701379097),(1522,13873608934620693921833),(1523,8412584591307564245127),(1524,8929206035155875692742),(1525,1094495119531794579),(1526,68915892971992665942253714),(1527,7627107077052457967525339046019156),(1528,98967590600734),(1529,972895730301067417),(1530,1139544311555596466),(1531,73146875099735434166681735),(1532,6936818041062713081990),(1533,9298140877039728304144),(1534,106115489980561),(1535,76473708765672976156090523),(1536,8486371567602402451558),(1537,307039356319764441765379637314),(1538,864790096045736000),(1539,824256600088977543),(1540,8412584596255030968459),(1541,120406858768467),(1542,9298276039463032791218),(1543,1630361895557636173),(1544,1040450275608510665),(1545,102816753819818),(1546,1135043461982617789),(1547,1040450275608289415),(1548,1089975025887764626),(1549,8929066404872709161106),(1550,972895730502123655),(1551,8412683688093364576391),(1552,1396214294534086678),(1553,103366643802251),(1554,15200693613226860347424),(1555,76473487157030168680571050),(1556,8929215044004330766538),(1557,777500098112323837167787278395),(1558,11806479223652350386217),(1559,940873120095347681622732800057),(1560,995415378779332754),(1561,7121285486199667286183),(1562,1013428676367556761),(1563,1657393389329195085),(1564,1089990971021205705),(1565,8929264583050610270409),(1566,76473560948512811589664939),(1567,106115422879904),(1568,9335169527060293624013),(1569,599233709255209296722970951818),(1570,599233709292125307270466224332),(1571,1094477526137757862),(1572,4722803383716721328160),(1573,8929061901822569136274),(1574,1139544861848338604),(1575,11806749443478283223072),(1576,1121521666105114777),(1577,1121502421899804825),(1578,1139544861848338603),(1579,76473745663672971553079447),(1580,1121523865061171353),(1581,96718788498638895130804256),(1582,130307833036971),(1583,11806479192865622065184),(1584,139104597278893),(1585,1139547610493149365),(1586,1139539913106481325),(1587,1139547609687875765),(1588,13208386729564038815782),(1589,8929070911221921120426),(1590,113648325292785857442291800),(1591,4722888963654916227154),(1592,1121529912375042229),(1593,833262149740863630),(1594,5719067175281458667542),(1595,139103993299117),(1596,134156727500975),(1597,1121520016703463627),(1598,9150566928848098377817),(1599,1139547610023649488),(1600,1094498968963309715),(1601,968374537145409671),(1602,1135040160829743221),(1603,8929278042715825545325),(1604,130306826453197),(1605,76473745663674071132086487),(1606,1139547611231781052),(1607,8486321992267675230262),(1608,869297544769216672),(1609,1094478076094898330),(1610,842274847292006575),(1611,1139513522210095274),(1612,1139547611231781051),(1613,123709756735696),(1614,869297544769175725),(1615,139103322177744),(1616,599234011523580212577161568458),(1617,1121502421899878560),(1618,4563938339417593664579884286722108),(1619,7969961829223346929810),(1620,1139547610359202005),(1621,788223404620783751),(1622,120960977551499),(1623,8929237562002467578061),(1624,139102919286954),(1625,1139516821147680944),(1626,945869184734249055),(1627,1139547610761617589),(1628,436899747295928345),(1629,9335174003719671251113),(1630,120960977617083),(1631,4908912642396202648349303235002568),(1632,68915892990009263474991264),(1633,1121523865061171383),(1634,5111781311528204660937307819016248),(1635,1117015863091470423),(1636,1835182),(1637,869295344739156113),(1638,869295345141883040),(1639,134704335896755),(1640,117112015798416),(1641,1117015867252736089),(1642,963883580156289113),(1643,1103483076057931942),(1644,1433630),(1645,8597218685024632193230),(1646,1139516820946280621),(1647,8929061902373466046630),(1648,8965946382771740352687),(1649,76473561155699287719903404),(1650,106115557031966),(1651,1121502422503882782),(1652,1121514518809747640),(1653,8412728725739174199456),(1654,7969822201690503454856),(1655,8412728729038447386839),(1656,869298094457921712),(1657,69521204589668203077222534),(1658,136903225057464),(1659,9187577528183787217063),(1660,9187577528183787217046),(1661,1135043460975263849),(1662,1765440743427858438),(1663,1117025763930816617),(1664,1117021365884239977),(1665,103366643605651),(1666,69520060747404500412448832),(1667,1116991675178483832),(1668,7121276479000144109688),(1669,16644431992),(1670,828762948629815446),(1671,9298249001915302977622),(1672,12987070831177366765585),(1673,968375087236792473),(1674,76171477315281164759933111),(1675,13651113095330339184727),(1676,1139540463198101692),(1677,1026944424931434711),(1678,626472622208496606211439231130),(1679,1135043461781430389),(1680,76171477310752275358351477),(1681,465521978879489530049099808910),(1682,124806650757288),(1683,8412557571359201657000),(1684,42041866003513379386973340070493716653),(1685,4624867291011779376985480034050182),(1686,869297544769167533),(1687,1135041812513841332),(1688,911194596387726160839586881584),(1689,30225396254380090508771338),(1690,1121502422705234089),(1691,15705333935),(1692,13872528070710125191224),(1693,1099011914909573335),(1694,1094495120471548039),(1695,120960977551547),(1696,8412557571358597644442),(1697,68915893003520062491336849),(1698,1094478076094898346),(1699,869297544702017683),(1700,1094477526137757831),(1701,2028448957264014187378789700739106),(1702,85222285762590),(1703,8412710711340798935190),(1704,103367622207080622914215958),(1705,8154424767462272884882),(1706,626472622319213121990771024044),(1707,1139544858761224364),(1708,842270998262898835),(1709,108207790133549826729885726),(1710,1878064824006230066),(1711,247604330274300416515931127814),(1712,698140964632444958),(1713,120410617364555),(1714,7121285486749288890539),(1715,4464634540025644245017),(1716,4612231017210527318076),(1717,8929075414271926919334),(1718,9298280542513306992820),(1719,511805451490984385436834557390216818393122),(1720,1013416030842986649),(1721,11437499272096421175318),(1722,1121521114201645228),(1723,1139513522210095258),(1724,810742502202212376),(1725,1053941280395296874),(1726,846779546028318867),(1727,1139547609419391129),(1728,113261778665640),(1729,828762948898177171),(1730,1139547611231748280),(1731,1139516821147631786),(1732,4464548966684787605536),(1733,8486529193589024817254),(1734,4464548966684519170080),(1735,13825204315),(1736,38689869402193485445652502),(1737,1035926881885814886),(1738,1139516820879220896),(1739,1630433370859986986),(1740,28455182430),(1741,1094495120404390089),(1742,11437373169657520111647),(1743,1139544311555645621),(1744,11806208974138932191257),(1745,54408192786748712834834463),(1746,16711983320),(1747,1441187618913452080),(1748,1035911484024561697),(1749,869298093920878737),(1750,13761721474687680520226),(1751,123315045737123898500644930),(1752,2434178864865468816027776591470626),(1753,6936696432327499325579),(1754,103366643867795),(1755,1914089222441812010),(1756,1067478468093370536),(1757,2535600814892773518725530872250402),(1758,117570471193471488694116358),(1759,1121530462734844057),(1760,563008783870836778),(1761,129206979223647),(1762,1026944424595423377),(1763,125359426314385),(1764,8966135553199758000274),(1765,1396207697397170198),(1766,921139219441970303187357696050),(1767,963876435814318166),(1768,5111781311527983687357579649876062),(1769,792729753094307879),(1770,123708011675832),(1771,24764194910),(1772,117570471175457090184601610),(1773,8412728726838752960665),(1774,8412728728488490205391),(1775,950361788171845811),(1776,1139547611231649980),(1777,1693419988130259000),(1778,108211921663782136115421222),(1779,1121502422705283232),(1780,1396217593001820182),(1781,1121521666642018464),(1782,963870386016665623),(1783,1103448436072235096),(1784,9335174031210213507256),(1785,76473745605103084304244904),(1786,1139544311555612853),(1787,614087780320919642210554331192),(1788,990912328639160481),(1789,73146875104243433854066857),(1790,8117436690524714205329),(1791,8412728726288997138577),(1792,9187505493132220924064),(1793,101167352037399),(1794,139104060448956),(1795,96718788228417968478093329),(1796,626472923997202643147464048809),(1797,113259362132049),(1798,58491143595840572172175134886596427808),(1799,76473745663672971553325268),(1800,2596388618048186549767325564010527),(1801,316941969976580766386052390937),(1802,9150404794861318774800),(1803,76472970675220451356410024),(1804,136904768684089),(1805,38689094625413994817773590),(1806,38689205319406831163146266),(1807,9335043388333549109393),(1808,119859250946183),(1809,6789217058628868161672),(1810,120410348937350),(1811,1094492919233421465),(1812,626466576804410083844172202132),(1813,38689869402176441069002778),(1814,6604614492306805293111),(1815,1121529912375025817),(1816,1094478076094881946),(1817,128656685899885),(1818,1117005969499889721),(1819,7969952807728964640918),(1820,111829881506892948957519927),(1821,1026919682966642856),(1822,869297544702107808),(1823,601707776203323071159241900200),(1824,931005871577534198519868244024),(1825,931005871429762087546587136056),(1826,1139535513248047272),(1827,1139544861848379573),(1828,869298093987930257),(1829,864774697848676383),(1830,4722803383716452499473),(1831,1053965466496508000),(1832,1117005967486885977),(1833,9150566947541339070491),(1834,9150422813660022513722),(1835,7140022261010161634711677545709600),(1836,1914096369334542384),(1837,626455997486016870419141066920),(1838,810742502202146832),(1839,9298275989428407902297),(1840,1135020362305347675),(1841,106115221528721),(1842,136902151053457),(1843,114857251076358492304146492),(1844,9298140900131283918875),(1845,981890834323800154),(1846,626472924476817994559859818664),(1847,174245177351909002993616636807084042108960),(1848,9298276039463033053394),(1849,8117414164280240144523),(1850,1026926830597505163),(1851,5276345317512429428758),(1852,4722929496601922355292),(1853,62264992948960715774558240),(1854,8486466127797655748697),(1855,869297544769175705),(1856,911193387461893025515791196208),(1857,66196326490279354777616518),(1858,4612231017211131314264),(1859,5030607078254569860916405749874744),(1860,2810231495336331872838917518394681188676534366),(1861,7121289991997781000326),(1862,12483682362),(1863,981868291314892833),(1865,74960522106096806716907640),(1866,9150454359204419666040),(1867,4908907692751813283123541860581536),(1868,8265010643665354555488),(1869,9150454359203413033080),(1870,9150454359203144409208),(1871,8412728721890614706329),(1872,1925214),(1873,41210733378203052683801998239044714552),(1874,8634040080387332194393),(1876,1892446),(1877,842273747645841542),(1878,284384107951089109857426779118800581875801659229618210),(1879,98967791960232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x359a1b3c1a506cd 0x30046bc8d071a42 0x3a241b783471b9e 0x6c2ff82350472) (w 0x32945ef4d678826 0xd1c37e8c011a42 0x17fc11a82391ba2 0xb7c1b783210036)) (q (w 0xdbc74d84131ace 0x8e411a8d6705be 0x104c560801b0826 0x22d46198c468827) (w 0x247430087ea9583 0x338411e82350472 0x1fae209801b06d2 0x1fac4928e4d0fd9))) (q (q (w 0x6c11e815719a6 0x1eaa3f5c16f02ee 0x26223d5c8b102e6 0x3a8c652c98502e6) (w 0x334c5ac81570b52 0x293c0b987ec99c3 0x1d8c6708d67924a 0x5dc0ab8cd312fe)) (q (w 0xdb4670c2b505be 0x39bc49347eb8fd6 0x1f3c5d587cc9b9f 0x2c045278bfb0fba) (w 0x1e3a3eec97f0ec6 0x248416789c1010e 0x23ec3f088071056 0x373c0b981390fba)))) (q (q (q (w 0xd542d4895712b2 0x1f143ba878702ae 0x334c4bf87a70b06 0x55c652891e859f) (w 0x1f741678d668fbb 0x1d8c0ab861519a6 0x6c2fd817712fe 0x2422167c7eb0826)) (q (w 0xb3a3f5c927096a 0xb3e00d85ff02de 0x247460085a91a61 0x8e411e8235068e) (w 0x23ee1b9836f044e 0x264c42881fd0325 0x217c46d892b1602 0x3a8c31f85b50b66))) (q (q (w 0xb74383866d0ea6 0x160c47d82b505ae 0x334c4bf87a70f0e 0xb3c00d85fb1a16) (w 0x264e73789428e0f 0x238c49c894f124e 0x334c20986150e0e 0x249415a8ea28827)) (q (w 0x176c307822706e6 0x25fc3c3892112c2 0x21465ab88508e0f 0x1d4c4e0c92b1a0a) (w 0x23ec15a82d705ba 0x334c4bf878706aa 0x3a4c6658e9c91f7 0x23ec40989a70fda))))) (q (q (q (q (w 0x25fc3b1801b0e0e 0x57441c470799a6 0x17ec3838927102a 0x104e209801b059e) (w 0xd1c383c9071af5 0xdbc1138239046a 0xd544e048fb86e6 0x241e16e82d7056a)) (q (w 0x3a942b784170f1d 0x241c2d48753095a 0x1e1c00d88fb056a 0x8d474d490792fe) (w 0x269e1b9836f0472 0xb5c16e8d0910a1 0x214649b89a7056a 0xdcc1b783470df9))) (q (q (w 0x33ec25d8b59056a 0x21444838909102a 0x104c167801b0bf6 0x21461a589fe8827) (w 0xb7c1b9836706dd 0x366452188fa86cf 0x8d41b386fd1a0e 0x104c16f83730472)) (q (w 0x6c2fd82cf0bfe 0xd9e5c382ac859f 0x72c02682791a65 0x17142e386850cd2) (w 0x291c503896b0b36 0x1e1c3c4878b0ee2 0x176c2ba86330c1e 0x221c44588890b52)))) (q (q (q (w 0x104e441888d111e 0x347c49d8e79125d 0x14e42958c390716 0x2b342b7856b0a22) (w 0x166c00e83748f13 0x175a47dcb5b0f17 0x2494493863312c2 0x15d436545d79246)) (q (w 0x13b410c49078c66 0xc640978127054a 0x7c41b88d4715a6 0x8e411387068433) (w 0x1c1e6ad883089db 0xdbc08881570dbd 0x86c3838335062e 0xabc15680bb0352))) (q (q (w 0x25fc3c384ed04b2 0x86e69687c50eea 0x86c484c33906d9 0x55c73b82248437) (w 0x3840c7837303ea 0x98c12c8bed0176 0x166c0d482ad0562 0x250c67d88390aea)) (q (w 0x1dd44a6893b1292 0x2ec63a49238f8a 0x1fb4157831702b2 0x8e411e8d271d2a) (w 0x171c0f38909126e 0x251c41b85750bb6 0x86c4a589411026 0x6c1678d2d1246)))))) (q (q (q (q (q (w 0x13b210dcb230ef6 0x16a46c944ed846a 0xb3a491cd210cd2 0xb7449183370432) (w 0xb5c27687a7056a 0x6c4bf87870436 0xa944f3807e8433 0x1804569831900a6)) (q (w 0x8640bf81f1066e 0xb3c27683711a46 0xcdc66284ad0f0e 0xb5c16e892303e2) (w 0x25fc3d3821b056a 0xe345e2407f8036 0x1ac2ba859902a6 0x250c67d883902ae))) (q (q (w 0xdc4691894d1292 0xcdc0f8807f046a 0xb3c66284ad1246 0x1e9c34e899f0036) (w 0xad43e2877512fe 0x1fe10d82dd05ae 0x54c04b80bf0d6d 0x7b403586f502a2)) (q (w 0x171c6918157009a 0x7f40f883711622 0x341c74a85750bb6 0x204c4a38d09106e) (w 0x21ac470894f1282 0xb5c16e807f1296 0x2c8c4cf877b0436 0x1fe00d82fd0d3a)))) (q (q (q (w 0x1fc68a82651581 0x1fe00d85fb0af6 0x24ac2d485750ee5 0x35ec5ef8d211a4e) (w 0x6c69681b31a0e 0xac40d48259048a 0xb7c689826501ba 0x332204bc2cf00fe)) (q (w 0x7440e1802d0c0a 0x2fe16f80dd0562 0x2fc1b9817d1991 0x1fc16f80970bf6) (w 0x375c276407f859e 0x258c3ee40978dfa 0x206c6988e4e817f 0x25fc3c380bf0b52))) (q (q (w 0x18d41ba415382ee 0x177420f80150387 0x28ec30f8b5b0b36 0x1fbc2ba881b0c26) (w 0x25244a18cfb1072 0x2ec0a9894d1272 0x1dd44bf87870912 0x2c8c52b81570f8a)) (q (w 0x250c67d8c6883a3 0x312a0f6c94d1292 0x91412d81d1043e 0x25c11e8227059e) (w 0x54c0f641d180fe 0x8f40e882ad0352 0x89c3e287750036 0x7462ba894882a7))))) (q (q (q (q (w 0x25c0d281531981 0x54e00d8d0b0036 0xaa40588b390b39 0xa0466f826f0352) (w 0x8661a58d7a83db 0xfc41d6863d06e9 0x176c545878f0d0a 0xd1c10c421b802e)) (q (w 0x167451d85810436 0x6a40d987070b36 0x7b415782ad0176 0x25fc3da84890b52) (w 0x2f6c19087c50eea 0x866190897f0f6a 0x1f143ba81ed06cd 0x25244a18cfb0aea))) (q (q (w 0x16ac4c541ed929a 0x35ac0d4859b0b5a 0x18ec31c8c0f03d2 0x1dfc34286890b8e) (w 0x176c2ba87b5131a 0x22ec4a3897f1b32 0x21ac47089351282 0xc840f682191296)) (q (w 0x6c1b9836d02ae 0x34320f6c2cf00fe 0x7b400d815301ba 0x25c00d4153859e) (w 0x5dc3c441ed85ae 0x175c0bb856e8433 0x204430684c3082e 0x12b43c38633190e)))) (q (q (q (w 0x25fc3d38669198a 0x397c10c85d68437 0xb7c16785a90436 0x54c15a8cc5095a) (w 0x12b410c89628437 0xad41678cc50436 0x22320a9c15305be 0x54e0a982199a16)) (q (w 0x2fea10dc3471ba9 0x8b439e425b8842 0x20ac48581c7010e 0x96c48e88070fc2) (w 0x5bc1a5817302ee 0x2a2c0ab85a90f1e 0xd1c2ed83210d0a 0xc8434286311a76))) (q (q (w 0x206c113837306da 0x20e20e3c2cf0bb6 0x246440a80bb1676 0x2bd471387ef055e) (w 0x15ec04b823d04ba 0x397c6e7422d917a 0x5bc0bb8939124e 0x1854116837302ae)) (q (w 0x1dd44ab869d133e 0x20ca116c5a90f8a 0x244c40780bb1676 0x2bd471386e5055e) (w 0x89c04b823d04ba 0x293a04bc8b90af6 0x203c3f489210986 0x55c0b7817302ee))))))) (q (q (q (q (q (q (w 0x8b40e3809706e6 0x1d8c3c387b50036 0xb3c34e897f133e 0x25e0a9807f0af6) (w 0x203405d8b3b1061 0x389c3f382af1222 0x300411e825d15ea 0x247a0e3c99f0036)) (q (w 0x34ec488851702ee 0xc8454586850c62 0x1ed40e3837306da 0x24f42ed869d12fe) (w 0xb3c04b8943116e 0x25e0a9807f0af6 0x5dc3d541c783da 0x71c5ab82df056a))) (q (q (w 0x25c16e82d7108a 0x10843e6407f80fe 0x21c4d541ed8986 0x7b448587e11056) (w 0x1e3c0bb815702e6 0x154c1a5891c810f 0xdc42b783211516 0x19a43188d3b010e)) (q (w 0x1ed425684170c1e 0x1e3c521899f0f4e 0x366434e897f0ea6 0x15ec16785db00fe) (w 0xb7c16b82b502a6 0x16a40e3809705ba 0x24840bb8b5680ff 0x203c6bd87530986)))) (q (q (q (w 0xb7c16b82b500fe 0x1fe0e3809705ba 0x223c043c60111ed 0x2fa03fc07f03db) (w 0xd2c6c540bf82ee 0x1fc49580bf06e2 0x25c16e82df05ae 0x18044db407f838e)) (q (w 0x6a04bcd3b08b2 0x37e205fc371046a 0x31241b684590a22 0x34442108227122e) (w 0x5cc49287ed0c22 0x25fc3b1815702ee 0x71c4d3801a838f 0x71e6cc8a430bb6))) (q (q (w 0x34444468097122d 0xb3c0ab8177124a 0x341c44f87ed129e 0xd2c05f82d705ba) (w 0x71c16b82dd1a0e 0x251c167897f0ec6 0x15ec0a9807f129e 0x17e447b407f9d42)) (q (w 0x2fe0ce8dfa812f 0x54e1a5823506d9 0x1fa0e3c8191545 0x1164284407f9d52) (w 0x96e608838a845b 0x28f2167c2dd017d 0xd9e19d8213043a 0x1b7c41b89951061))))) (q (q (q (q (w 0x954318815719a6 0x107e05d81110676 0x1e1400784b50a0d 0x3644e78a190ec2) (w 0x8f41138157083e 0xaac0538a3d03ea 0x84c6bb83691866 0x6c11c82351a4e)) (q (w 0x5dc03f833b141e 0x13b66fb88e8883f 0x35f415a884f00ee 0x348c300817700a6) (w 0x29fc72d8d1d1b72 0x32cc67882df05ba 0x1fc19d8a0f083e 0x2ffc548441f8036))) (q (q (w 0x36e46c38d23054a 0x33c416e8a7f1a3a 0x283c30083671966 0x84a1b3c5fb0676) (w 0xd9c20f83711c7a 0x1fc00d85fb0676 0x7c45ae8e5a86cf 0x35142bd8bf50442)) (q (w 0x6c1b385fb04ca 0x159a1b3c07f0676 0x11e429b84a10822 0x18a220fca6d0cae) (w 0x1a44692858d1586 0x335c6264507869a 0xd3c2c6c36d043e 0x1fc66e80bf1d5e)))) (q (q (q (w 0x1f9a2ebc3670036 0x27547518753149e 0x1fb2302ccd31346 0x175a308c925149e) (w 0x17644b745d799c2 0x175a348c6310d2a 0x30022ebc01b0bf6 0x33741b68c4d1bde)) (q (w 0xd3c3088605056a 0x268c4ea815702e6 0x5e473d88e88c0b 0x15ec6fa81570c0a) (w 0x18140b78cd28c0b 0x175c2fd860102ee 0xdca2ebc01b00fe 0x333475746058472))) (q (q (w 0x365400d86119402 0x2c722ebc07f0bae 0x3372372c753056a 0x247c48e8753056a) (w 0x15d431a88fa8deb 0x2f7c6bd85a912f6 0x236c4c546fd9b26 0x33fc31b863510be)) (q (w 0x2d644c087530b6a 0x1bf40fe8cdd056a 0x2c044c283f1083a 0x1dd44b585830dea) (w 0xb5c2c641fd8f8a 0x12240fe81a10692 0x55c6858367059e 0x17ec03f801b0bae)))))) (q (q (q (q (q (w 0xd3c1b641fd8036 0xb5e16e8239059f 0x1bd446b8e6f11dd 0x342c4b5858305ae) (w 0x37d430a867f0f8a 0x55c0fe86010af6 0x7f603f801b0bf6 0x6c0fe8d950c21)) (q (w 0x6a451641fd80fe 0x12a415882d7871a 0x167a16fc0dd05be 0x10e41c68623155a) (w 0x39421a4c4a50952 0x12b43e2877505be 0xd9e30088e90c02 0x23d22c6c16f12c5))) (q (q (w 0x175c2c6860106ce 0xb7a1b3c1fd0036 0x130c6bc87c50eea 0x333442c8d931a0e) (w 0x12b41b38d951402 0x6c2eb867f03fa 0x180447741fd80fe 0xd9e0bb81fc85bf)) (q (w 0x12b42c6c53f0ad5 0x33346c98d070dca 0x6c1b38d951402 0x1a5203fc1fd00fe) (w 0xd3c2b683710f62 0x3aa403f41fd8a7e 0xd9e0b08a4e80ff 0x13413a81c91a65)))) (q (q (q (w 0x1a1430f859b0b8e 0x22242ed85751492 0x1dc42d488830826 0x281c3d3899d148e) (w 0x18cc443897b0f52 0x2d6a209c88d1116 0x7c454645d7871a 0x16a4534870e8c23)) (q (w 0x250c740893c8dcb 0x15d41a446e58dca 0x20442d48b8c8693 0x130c4b18e5f0f4e) (w 0x286a37accc512fe 0x5a441046fd81be 0x3a1446847079c96 0x2042387c8cd11aa))) (q (q (w 0xb3440a880d1d0a 0x88457e470f8e1e 0x31e468a88b5188e 0x2b2a39ec2650afe) (w 0x2f8a3b9c2651322 0x22b447b8801064e 0x1bd23c4c60113d6 0x2a8a387c5510e1e)) (q (w 0x2564404880f0bb6 0x12f44b18e5f12ae 0x1dd433286630986 0x1bd438787870f6a) (w 0x3a842a8897f0f8a 0x1cf400d466380fe 0x1e22331c6630deb 0x1fc00d897f0e3a))))) (q (q (q (q (w 0x1e9c63646638cc6 0x2062387c01b12fe 0x287239ec86311ba 0x176c756478981ba) (w 0x234446785a90c66 0x232442388cd11aa 0x352c40d47a9917e 0x30dc43388df127e)) (q (w 0x161c32f8633190e 0x272a32fc4c1097a 0x240c2d487ab8bb6 0x1eac4a247b19202) (w 0x36bc27a47ab99fe 0xad41b28e410ce2 0xdec2c082451a26 0x1eac30e86210312))) (q (q (w 0x1ec406e84a50872 0x12d4256872b0cbe 0x1e9c3c3871d0982 0x2c8c52b897f0f6a) (w 0x252406e834886f7 0xdec4a1894d0fd6 0x1fc2a885fb0f52 0x1e9c3c384bd095a)) (q (w 0x2c8c52b897f0f6a 0x197a1a4c7c50eea 0x9e440c437b8c7e 0x1a1c720886311ba) (w 0xdec73c868317ca 0x1e9c3c384c1097a 0x58c41c897f0f6a 0x15642aa84bd0f52)))) (q (q (q (w 0x25fc3da87a70f0e 0x6c03f83490bf6 0x174a13cc6630e1e 0x9e21a4c1911a2a) (w 0x126443e437b8dea 0x312a32fc0bb01ba 0x158a37ac2b30162 0x265440d8613083a)) (q (w 0x1e1c2d4895712b2 0x20e43e2877512fe 0x3962387c7530596 0x1d4c6cc85db039a) (w 0x233446a88cf05a2 0xb4645f88c9108e 0x180436088d71b5d 0xd842c18861030a))) (q (q (w 0x1074118822b0e56 0x2c6438e87a70d92 0x25fc34e8b011b1a 0x3a3419386150526) (w 0x1d4c1ae870e8f53 0x1c3e0b1883102c6 0x1ea447189391325 0x6c2fd82d10e1e)) (q (w 0x9e430a80ed0526 0xb4603f866306f6 0x1ccc1588671189d 0x28b461b85810352) (w 0x16a44ab89590b32 0x145c545470f8e56 0x22dc488893d064e 0x58c3c788328f53)))))))) (q (q (q (q (q (q (q (w 0x1ea42d4870f0ab2 0x1c743c387b50eea 0x130425e897f0f8a 0x37425684a9071a) (w 0x27ac04384b510fa 0x129422c801b0bf6 0x12b425a887d01ba 0x198c1bd827905a2)) (q (w 0x36d4424427980fe 0x23ba168c3451846 0x27a41c5437b87c2 0x36444144663872e) (w 0x632387c835104e 0x1ea618e831b04c6 0x1baa3d5c0dd1735 0x2442375c8c10a22))) (q (q (w 0x1ec645b88311c36 0x2c023eecbd71c3d 0x5b408246eb8dd6 0xd4400647e18166) (w 0x209e5eb8e1f0282 0x17e420a84e5119d 0x363473784171182 0x1dd42d488c9117e)) (q (w 0x170c59244e58f8a 0x13fc27d85530c1a 0x170e26084bd0b52 0x12b425a84a510f9) (w 0x29c3d587f4908f 0x7d41a2831c8f57 0x144c3678a0a90b3 0x2c045278071083a)))) (q (q (q (w 0x1b3e4bf87631b1a 0x10e425485c30bad 0x12b425a884710fa 0x2ec0098e1d0d9e) (w 0x22fc70d89ab0236 0x25fc3c388a91192 0x1dd44d187570d8e 0xb5c62545c38f8a)) (q (w 0x37453185d78952 0x12d4261887d0ffa 0x170c46286eb095a 0x233441087c50eea) (w 0x104004867f1196 0x2594103881a8dd7 0x11cc39986710d82 0x1d4c4ca82cb0592))) (q (q (w 0x1e1c2d4895712b2 0x1e9c2c187c50eea 0x4c3d8486192fe 0x20c448889ab0d9e) (w 0x107443088db116e 0x363458085830832 0x268c363897f0f4e 0x39544b38c7c8d9f)) (q (w 0x219e05d80dd0fe2 0xd9413e8dad0c85 0x185415a866906c2 0x6a42c08c4b0562) (w 0x16a44ac8a2d16b6 0x19c419183089107 0x154c35989af0132 0x387427d8a0b0e66))))) (q (q (q (q (w 0x1ec44d5811b0026 0x24a445b88311222 0xe34441885f11b6 0x219c42384a90872) (w 0x130c25e84c110fa 0x2436784ad096a 0x25fc3d3871d0082 0x1b244d187570d8e)) (q (w 0x154e3e287750d3a 0x1444430837b0a19 0x36345808419083a 0x20442ba8b0e86f7) (w 0xf8c21c8459101e 0x1b7c286850b079e 0x3743f88e550a6a 0x2c8c52b877b0176))) (q (q (w 0x12a41c688828d9f 0x1c74004867f0d9e 0x1f143ba897f0f4e 0x12d443e84c3095a) (w 0x113c33188ee8d9f 0x258c06e88470952 0x12d443e86cf1256 0x15442a9837b095a)) (q (w 0x216403f86eb0cfe 0x21821bdc01b04f2 0x36345808419083a 0x21f422c85d68cc7) (w 0x139425684b5108e 0x1b7c46287750176 0x233441085c30f8a 0x154a272c0410012)))) (q (q (q (w 0x16c02984e5024a 0x19fc091807f0222 0x1ea21bdc37b04f2 0xb5c37a44e5868a) (w 0x37c5cc88470952 0xb5c3c487f485af 0x12b425a84c310fa 0x1f143ba89eb0cc6)) (q (w 0x154e0b6813c85af 0x139416bc2d705bd 0xdec00d827900fe 0x130c3d58a1c85bf) (w 0x21243b08663096a 0xb7c03f837b023e 0x1fc00d837b05ae 0xb7e2fc8a9285af))) (q (q (w 0x308c1bdc1630e8d 0x36ca168c34505a2 0x9bc140828302ae 0x1c3c0b18a2a8987) (w 0x20922e1c4b5092e 0x142a2ebc8c102c6 0x1b3e21c86638a6a 0xabc05d84970b86)) (q (w 0x12d42a8816b0986 0x303c59246eb90fa 0x189c20c85730ab6 0xe3c21c846d0f3e) (w 0x16a405d865f092e 0x185431884b50b06 0x2b143e98e368cbf 0xf846c0470f8c4e)))))) (q (q (q (q (q (w 0x37d429a850d1c3e 0x6cc2cd85730e1e 0x1bac32f82b10352 0x55c0b587070cfe) (w 0x25fc3d387870ec6 0x2c8c3bd89a30e9e 0x15443e2877512ae 0x18c43a982b50b52)) (q (w 0x1bae43e84b5132a 0xad42ce8b890ea5 0x130c62582af0352 0x130e3e287750b52) (w 0x1e2646587dd1809 0x58c41787dd17e1 0xe3425484d50f12 0x55c0d481b30b3a))) (q (q (w 0x1c1c06e855102d6 0x1e7e4dc83a68f13 0x184c11380910c02 0x1d4c25685590952) (w 0x389c3c482b1056a 0x1dd437580dd0986 0x16a44bf87c50f0e 0x17c039870705a2)) (q (w 0x2462a8815702d6 0xb4646681631061 0xdec42440918122 0x209a048c09106f7) (w 0x42401d803d1482 0x12d43a982b50fc2 0xf6059855110fa 0x35457d87890561)))) (q (q (q (w 0x2e6437a44c38e0e 0x1d4c3c484ad108e 0xf426182b505b2 0x5ac2d487c50eea) (w 0x55c38380d50aa2 0x2427282d100fe 0x6c13c807f0122 0x197c2e1403d85ae)) (q (w 0x1d8c383867f0176 0x1d3c4bf87a70f0e 0x255c591877b1346 0x26542d487c50eea) (w 0x51a048c87d096a 0x69414082831c52 0x240ab82af04de 0x10ec38740d58e0e))) (q (q (w 0x18c404880d50562 0x12d43a98995056a 0x1c1c004815710fa 0x2463e287750b52) (w 0x58c1ac87c1103d 0x344c12286011182 0x167206ac707056a 0x184c1c682271ba6)) (q (w 0x1d4c25685590952 0x1dd404880dd01aa 0x16a44bf87c50f0e 0x48c09282d10e0e) (w 0x444027805300b2 0x4243ca81048123 0xb444cc875281ab 0x2b405380af108e))))) (q (q (q (q (w 0x1fc01e809106f6 0xf616b801b04f2 0xf46854091911a 0x58c41b403d8122) (w 0xe0423a8cf28123 0x624311427988ce 0x11045b74283830e 0xb6618688f285af)) (q (w 0x381a13cc2791525 0x1c74533437b8596 0x17a43d4443b92fe 0x13960588b5e8987) (w 0xeee1dd83bf0215 0x170e05680af0c5d 0x17a652284cf182d 0x17a62f485fd13e1))) (q (q (w 0x197e4f88601144d 0xe2c5398b5517b1 0x1462546eb948a 0x1bd418882b28deb) (w 0xb41ce8da50dd6 0x129469e84a9089e 0x291432f80e1099e 0x1c3e4ec86f58bd2)) (q (w 0x2b2c23384791691 0x3694016839d1c42 0x38426784a50952 0x142f486f50e1e) (w 0x153c48145e9948a 0xf6455546f59066 0xe2c63d868c8e1f 0x12a46d2844f073a)))) (q (q (q (w 0x197c07084cf094a 0x239a2f4c5e9148a 0x12a41d0868d9b1e 0x17a432f80e1099e) (w 0x1a4434945e9948a 0x7f60bb81fc8d23 0x122e245849114ed 0x27ea248cd151a91)) (q (w 0x292c64486950262 0x1334552883d0cb6 0x34ec5538a39098e 0x291422c8d3d15ea) (w 0x197c07085e90006 0xf645bd84148f13 0x291434d86dc8f2b 0x1ea421287948f53))) (q (q (w 0x2a542bd8789000a 0x197c07083a1148a 0x113c60f47958c02 0x29145528b350952) (w 0x1ec60ad88008f57 0x143ca8bf710f5 0x15ec3c4865f01c2 0x2afc1fd8d3e8f2b)) (q (w 0x14a44fc87ab070a 0x197c07085e9148a 0x1f763ca857b0f12 0x104e34d8413111d) (w 0xbf42bd87890bd2 0x12a425687dd0f2a 0x180432f80e10742 0x23cc6428bdc8743))))))) (q (q (q (q (q (q (w 0x294c3d3899d11e2 0x320c1588245056a 0x384256887b0376 0x1f8647785e911ea) (w 0x15a41fb81271535 0x2914293837f02ae 0xda45ea89ea9023 0x105c18a8225044e)) (q (w 0x2b3455485670a1a 0xad42d4881110f6 0xb401382b30562 0xe1429387e10952) (w 0x23d447688ef0f56 0x1a6c3ca87dd0742 0x197c07085e9148a 0xac2016c57b0f12))) (q (q (w 0x11642bc85a503c2 0x6fc58f8c170746 0xb632f80e1005a 0xb601685fb1656) (w 0x114460f41e193b2 0x29145528b350952 0xda41bf82b886d3 0x18040f080e1148a)) (q (w 0x2c9c0028aa708ce 0x784070802d0d1a 0x20bc2a6890e83c3 0x2a0a016c02d03c2) (w 0x17e434641e1800a 0x27745ca879c8573 0x7d418f43698d36 0x2dc4674838a8743)))) (q (q (q (w 0x142429485270a4a 0xb452282a51d06 0x11643178c811472 0x63c2938a108747) (w 0xb452283a3151e 0x11643178c811472 0x14a433e8b708747 0x2abc2858aeb154a)) (q (w 0x116451c8a450a0a 0x2a4c152884f024a 0xb4640862f0746 0xe5c53843a388b2) (w 0xf8c28485250716 0x25440168b990322 0xe8c2bd8a9d154a 0x197c22c8a39148a))) (q (q (w 0x1a343008b528747 0x2d221d1c3a30a0b 0x2e40a2454d8c92 0x99c22e862e8b4b) (w 0x20c4524883484cf 0x1a3652489048bd3 0x1e26480854f1061 0x1e9c249899d16c1)) (q (w 0x2954245897b130e 0x153c2d48835146a 0x1ed4756448b945e 0x1df4523896b0f0e) (w 0x1a6c5248b11097e 0x124e2ba85db0b52 0x2d32245c48b0de9 0xd3c34944bf8c02))))) (q (q (q (q (w 0x14a40cc841f0f2b 0x107e016884f148a 0x66406e82fb0ba5 0x107c50e802d032a) (w 0xbee016865f0746 0x133c65489ed1695 0x197c016884f05f6 0xbee522852913f2)) (q (w 0x210454983d9151d 0x27e417d80df08b6 0x291432f802d0a52 0x2a542298a8e85f7) (w 0xbee17d8504883f 0x1424227849f1bb9 0x10e45a24453948a 0x2d6c5b08667071a))) (q (q (w 0x1eec3b8899d12d6 0x16a42ba869b0f6a 0x1fd41e784928f57 0x60442e80dd08a6) (w 0x18cc016871b0e76 0x1eac1b48511143a 0xb43ce89dd0c66 0xda620685088303)) (q (w 0x2d2c206c9ed089e 0x14ac249ca45099e 0x217442781810f0a 0xb4522876b0ec2) (w 0x60617d865f0746 0x24bc49d8a49126d 0xf6420f892b1266 0x18043d4441f879e)))) (q (q (q (w 0x107c42085270e37 0x2a4c25684cf099a 0x60406f845b0dfa 0x197c1d1802d148a) (w 0x213a0c0c50505f6 0x116c16f42fb8bf2 0x197c01682fb01be 0x6060c082b90302)) (q (w 0x114c286812b097d 0x27e4004802d07c2 0x2b6215cca450a52 0x27e424f8aa51912) (w 0x34a216fca450a52 0x2afc2fa81a1042a 0x29142948b07089e 0xb7c2b38c4105f7))) (q (q (w 0x39ca20fca450a52 0x2e4005812506a6 0x149e0048c63168e 0x10fc37ec3dd1959) (w 0x32a45a585270786 0x27e406e841f0b9a 0x60415c8a450a52 0xbea20fc3a30cbe)) (q (w 0xae452285290dfa 0x149e32f83a30302 0x17345a5879f0951 0x14a415c841f0a4e) (w 0x197c1d1802d148a 0x180444242b98302 0x143409584bf08a6 0x2432f83a3005a)))))) (q (q (q (q (q (w 0x13d21f0c18107c2 0x14ac1f0441f8f56 0xf7428443e1948a 0x291424f8aa508a7) (w 0x2c442ba88f2897f 0x176c3068787148e 0x10e45b044f58d36 0xf3c3c38509133a)) (q (w 0x16a431984f50c1a 0x23cc47885db0d36 0xf045678a7289eb 0x159c20b84f511ea) (w 0x23dc47788ed148a 0x60432f84bf0783 0xf841d182b911da 0x23d43198a588303))) (q (q (w 0x12fe52284ad099e 0x60454984390782 0xae447b865f005a 0x23bc47883a311e6) (w 0x18cc20f402d87c2 0xb42958a448303 0xae62fc8a70805b 0x2cca016c505005a)) (q (w 0x24bc49d8d1f0bb6 0x18321d1c5a90d36 0xf8634d85c50ef2 0x1a6c2ed8a4d16c1) (w 0x8545368aec883f 0x149e2948ad90342 0x2b64293883b0be9 0x149e5228caf0a52)))) (q (q (q (w 0x17361c283fb1851 0xb239dc0df15bd 0x17fc43d47618bfa 0xb63b0802d0ed7) (w 0x1422229c453160d 0x2b621f1cb0707c6 0x1d862678aa50802 0x29123bcc02d1129)) (q (w 0x10c45a4478582ee 0x1b2c3ed88f50c62 0x27ac19383d7120e 0x291434d81570f0a) (w 0x1de412788ed13e2 0x15d42ed8417115a 0xdd2365c8f111de 0x12fc1d6846b11d6))) (q (q (w 0xfa424484f50302 0x2d6c00e88ed154a 0x294c3d387710b36 0x134440082c5095a) (w 0x16a43bc89f1148a 0x60647988f10aea 0x2d841d685870385 0x32d42ec84390c1a)) (q (w 0x60447b82df157e 0x2d6c2cd838d003a 0x1ebc3b8899d1486 0x15d42d48a530f4e) (w 0x1224479869b11e2 0x2a941f484c7095a 0x134440082c511da 0x29145a588f50ace))))) (q (q (q (q (w 0x1dac477877913e2 0x2ac447b418194e2 0xb142848ad90872 0x23d4400899b0802) (w 0x133c26884c7154a 0x27c4522869b095a 0x70e3bc88f311da 0x1b2a16fcbad160d)) (q (w 0xbea1bac2fd0ed6 0xbee5228abf16aa 0x1434190811114f1 0x131e1bf83f70dd6) (w 0x33d405d82b51ae5 0x1b24263838b1372 0x15d431187990e16 0xbec43d85ff11de))) (q (q (w 0x70c2b5837511ee 0x23c43bc88f3049e 0x27c416f844f0872 0x70e4768181148a) (w 0x27c425f876b11dd 0x1dac1e043758872 0x23c4479867f06ea 0xdd60c089f105be)) (q (w 0x33d21e0c3f71a7d 0xe2c1cd83c30382 0x23b44f885ff0782 0xdfc1a286ea8383) (w 0x27c447681810ec2 0x31746c343c1948a 0x1c944b889eb1746 0xad43188b610f32)))) (q (q (q (w 0xe2c1e18cf50cee 0x9b40e088ef0782 0x15ac17d815718ce 0x22b41ba88f70ec2) (w 0x23c4479802d0386 0x1f6c22d84390af2 0x27c416f844f085e 0x606522818111da)) (q (w 0x142c1f180a7109d 0x291459a84a5153a 0x2ec14e41c193e2 0x60653881808387) (w 0x203217dc3d91549 0x24aa0a6c831029a 0xf6438d43758746 0x2f6a1d1ca45099a))) (q (q (w 0x22345038a431036 0xc9c62f871f0e46 0x102c5c985d9111e 0x2da40bb812f13d6) (w 0x29142b681570d36 0x143430087a90826 0x17f426684ad0746 0x4be0c08a451696)) (q (w 0x228449f824f0299 0x27ac5c9802d0d22 0x29145b481770262 0x22345d3811102ae) (w 0x127420a860100d6 0xbec55285090a1a 0x17f409789f90ada 0x291426884ad1696))))))))) (q (q (q (q (q (q (q (q (w 0x4be0c085f90302 0x142c25280a7194d 0x4bc2b3402d805a 0x153c41a412f948a) (w 0x1e24245868c829b 0x2aac51784ad0bfa 0x1bd44f788ff195e 0xf3c0c08a45025e)) (q (w 0x153c34643a38a12 0xf3c2fe87890bd2 0x12b41d184751852 0x6046578aab145e) (w 0x1bd44f788ff148a 0x370c65043a3825e 0x149c1d143c18302 0x32bc47f8aab0782))) (q (q (w 0x159c5228181025e 0x17f41ba412f948a 0x133c55289370bf2 0xf821baca45095a) (w 0x4ba1d1c5db0aea 0x107a1e0c18112ee 0x347c497892b0b52 0x27b449d8933126e)) (q (w 0x17f41e08439089e 0x604522812f082e 0xf0c6d284928787 0x17e420b842506ea) (w 0xdd65228181025e 0xdd44fc87610819 0xdd65228181025e 0x27bc68786330299)))) (q (q (q (w 0xf0e2fe8180829b 0x24141d18b51083d 0x4bc20b848b0b52 0x1bd4517814d13de) (w 0xf0c3c4414d86ea 0x6042fc8375029a 0x115c53d8aba829b 0x27b421483c30782)) (q (w 0x23fc0c0812f0096 0x536522814d06ea 0x10945e5847912ed 0x23fc0a6812f13da) (w 0x17e40c08a4506ea 0x2eba097c5050302 0x2b414e884f0176 0x19ac318862b048a))) (q (q (w 0x1e043be870b12d6 0x200416284ad0d36 0x2c443bc8a4509a2 0x142c284805b079e) (w 0x213a0a6c12f08b2 0x34f401684a501ae 0x2dc42b9857b029a 0x23d447b8b07070a)) (q (w 0x142c284805b11e2 0x159a016c12f08b2 0x28e4522802d05f6 0xb609784590a12) (w 0xb416f82fb06d1 0x291422c8a390a12 0x15b2016c65f025e 0x2c1c16f8c890aca))))) (q (q (q (q (w 0x11642858a45005a 0x11642848ab9025e 0x2914016812f13f2 0x3160628dec805b) (w 0xb7a016c02d0cbd 0x11642678b4b06d2 0xb4097865f148a 0x2a7455281c0805b)) (q (w 0x291422c8a39132e 0x27c2097c02d025e 0x1414016812f0bf2 0xb62828a450a56) (w 0x2002097c5db0e79 0xbdc314414d8976 0x15aa0c0c67b15e2 0x120431641c189a2))) (q (q (w 0xee425042df88ee 0xbee1fb83e485ef 0x1ad2052c0a50171 0x297c44940b99752) (w 0xdd6545891286d3 0x9e01380230951 0xe8e016811b09f5 0xe8a1e0c9670eaa)) (q (w 0x225c41543c3961a 0x24720b3c167100e 0x175c47443e18fca 0x24840b188ce87c7) (w 0x104e0b188c4881b 0x20a220fc0990df5 0x103441944138826 0x10965da8a8a881b)))) (q (q (q (w 0x120601686ad1601 0x2c62212c4251531 0x281c617448b805a 0xb45918b011412) (w 0x104e209890a8927 0x96a24ec02d1d51 0xe8c412425b9472 0x189c754857a897f)) (q (w 0x18c441283a30872 0x2c8c5108e330f86 0x239c288802d0d42 0x13d622e826a898f) (w 0x131e0168ea1098d 0x6ae16181ab053d 0x2094400815d1cad 0x37aa14fc02d11d2))) (q (q (w 0x2a44ae450582ae 0x149e1738d128a13 0x25fa2a7cda51575 0x1c4c2a34565805a) (w 0x18a417584f48a8f 0x15e65c8867b0c4e 0x20922ebc1771bd5 0x2af465143c38786)) (q (w 0x131c47b45e985e2 0x17f6353894e898f 0x197e44085ed10e1 0x197a346c02d1891) (w 0x1a4640a865f913e 0x328a34dc07f04d5 0x57458046cb8472 0x1bae0168801104a)))))) (q (q (q (q (q (w 0x2cb2302c2ef0c09 0x57c3ed46f58862 0x131a38dc8c1104a 0xe744d4471f8a7e) (w 0x1d5659b88008e7b 0x129455980a90c5d 0x96c06e857b0ed7 0x395c25f8439094a)) (q (w 0x268c51089d511d2 0x144401682fd1646 0xf8c26385410a86 0x12fe473871f144a) (w 0x1c7e05980d7020d 0x12fe0168ea1097d 0x30723b8c2c90d71 0x11744ae477981c2))) (q (q (w 0x2ddc2bd8cdb0c52 0x284c17e8bd70b6e 0x12fc32386771b4a 0x1a6a25fc2b9098e) (w 0x24dc353862908ba 0x27940d285891472 0x1a9c47a41a5805a 0x31e427a86268b13)) (q (w 0x13d600d85ff0af6 0x13d212dc25b0af5 0x14fc7238a2300fe 0xb417e84bf098e) (w 0x23a435488f489eb 0x96e12d876a8d37 0x288c01683c311cd 0xbf4288825b0872)))) (q (q (q (w 0x131c2a1853f0c9a 0x288c03f425b89ea 0x131c25f853f04b6 0x163c1c5425b805a) (w 0x69629b853b034a 0x9ae13589bb19d9 0x96e0168ea104b5 0xf0e0ab8dab02cd)) (q (w 0x16841c584770941 0x32342bd84050b6e 0xbac6928e45069a 0x369433b8af10af2) (w 0x12fc12d86471426 0x200212dc4c705fa 0x23a21a6c8c11972 0x230225fc4c70a7e))) (q (q (w 0x13d601684ad0eaa 0x12fc27a88ed12e9 0x131c2a1825b0a22 0x23a426681a4897f) (w 0x131c25f825b05fa 0x268c4ea829e834b 0x25d401685511446 0x14442a1834f141e)) (q (w 0x69426384bf04b6 0x131c4768bd6834b 0x69612d81a509a6 0x96e01687b91ccd) (w 0x1a0a25fc6a10bf9 0xb400d44c78d42 0x9840f88ac2899b 0x90e611824289a7))))) (q (q (q (q (w 0xd364748e510699 0x12f4260841b1315 0x3124196832f045e 0x1f6c2498b8b1096) (w 0x213447a8825112a 0x23a401688eb11ae 0x134c18d432d9182 0xcb447b441b863a)) (q (w 0x384565432d8b7e 0x28845bf41bf837e 0x96c1908b230636 0x47c0c844d3805a) (w 0xcb60b5832c89eb 0x26c408f818d0631 0x13d2121cc230486 0x393c49344f58246))) (q (q (w 0x35d40dc82ac8a6f 0x47c42741b984ca 0x38b425445798246 0x346c3a1839d09a6) (w 0x23b44608e35112a 0x124401684bf0a22 0x2dc421c88ad0486 0x69424e857b0f7e)) (q (w 0x96e190825a89a7 0x6a2c7c4bf0a22 0x134e016858f09a6 0x30344768c9517d9) (w 0x5dc1b8836f0c06 0x22b422e858f09a6 0x12742bd87bf16e2 0x1dc5b344d3834a)))) (q (q (q (w 0x12441a6832d02da 0x96c121432d8af6 0x22b425f8511065a 0x151420383ff034a) (w 0x12742bd87bf09a6 0x39fa12dc02d0036 0x2fb414f832d85de 0x44418d841b04c2)) (q (w 0x25fc510876309f6 0xb419c84bf1646 0x15141c3825b0036 0x69428888ad09a6) (w 0x1efc5b8845d0872 0x239c016849d0af6 0xad40e18b7684b7 0x18a433d8677048a))) (q (q (w 0x1f0c3e286310d86 0x2b420e1c02d112a 0x213c2bc860303ea 0x1a840e1877904ce) (w 0x1d0c2bd88f71c66 0x69445684cf1b4a 0x70e288849d04b6 0x99e35086af11a9)) (q (w 0x39c4c183e31601 0x2c8c4bf8a070f0e 0x235c47b8e3311de 0xb413388e911d6) (w 0x15ec3df854507d2 0x127412d865d0386 0xdc2133c5110c2a 0x2f9c20d829f8266))))))) (q (q (q (q (q (q (w 0x332419c82431a6a 0x70c2a2838704ce 0x1efc0d288ad12f2 0x17ec12d849d0af6) (w 0x2d0a0e1c02d0036 0x23a212dc47708f6 0x1a8449342678dd6 0x69445643878d5a)) (q (w 0x101e0168b8a834b 0xd3443d873d0485 0x2f5c29f85430a22 0x70c0d28345141e) (w 0x2460488924869b 0x2f4a23dc02d09d9 0x134e19d8c4d04aa 0x99a276c02d1605))) (q (q (w 0x1444474869b1ca2 0x3a2a133c1c30a7e 0x1cf41b887cb0412 0x99c19d816f1652) (w 0xcec507854317ae 0x99e0e181a5069a 0x4f21a6cd251cd9 0x3cc07b818f0246)) (q (w 0x6041348b770e7a 0x31342bd8217143e 0x132433b85b71be2 0x3de3238345141e) (w 0x3dc280857f0035 0xd145078bd70a86 0xa7c5cb401b805a 0xbac2838db904aa)))) (q (q (q (w 0x2f5c6f88aef0036 0x191c1a28c99141e 0x6e0e181a504ce 0x3de64980591a89) (w 0x34920c0c34303e5 0x3dc19f83430372 0x11743c881bf0322 0xaba0dcc6470a62)) (q (w 0x35d450981bf90da 0x14c40dc857b0302 0x606323879104ca 0x6920dcc5fb0af5) (w 0x70c00d82670302 0x2d0c12d8cbe8037 0x321447a41818036 0x1d0c68d8c3a834b))) (q (q (w 0xc2438884c48387 0x320c06f818c83e7 0xb40a740df8566 0x85e0168494829f) (w 0x1572133c02d0ac1 0xb40a8429f805a 0x556016815482a3 0x13ea19fc02d09f9)) (q (w 0xb42af4495805a 0x13f6016855a89f7 0x126a24cc02d0931 0xb424b449b805a) (w 0x13fe01684fe892f 0x28ea280c02d135d 0xb45804507805a 0x150e0168afe8a63))))) (q (q (q (q (w 0x26022a2c02d0e4d 0xb44e5455b805a 0x157e016869c8abb 0x2c8a2b0c02d0f89) (w 0xb44d1458f805a 0x16fe01687c68b43 0x1b7a2fec02d1661 0xb44c2464d805a)) (q (w 0x1a6e0168a7c8d07 0x263a34ec02d0f1d 0xb463746df805a 0x10ae016842a8dd7) (w 0x1f0a393c02d1329 0xb46b44755805a 0x1df601687c08ed7 0x36223c0c02d1b19))) (q (q (w 0xb46cc4785805a 0x1e3e0168dc08f13 0x25923c6c02d0f19 0xb44eb4791805a) (w 0x1e760168e108f33 0x2f23cfc02d1c39 0xb470940bd805a 0x1eae0168e2a8f53)) (q (w 0x33123d7c02d1cdd 0xb43a947b9805a 0x1eee0168e788ea7 0x38323e0c02d1d0d) (w 0xb45ac47c3805a 0x1fe016807e8f8b 0xf3201ec02d0079 0xb470d43cd805a)))) (q (q (q (w 0xd9e01683668f8f 0x602016c02d0875 0x31440e4181956a 0x6fc31640c59006) (w 0x2b143258e3e837f 0x225458488248877 0x1a2c2b3462d91ca 0x1f2e35088708d17)) (q (w 0x31aa3eec2f105d6 0x1f86659833b05d6 0x1f841758a0f0c21 0x1846659833b1976) (w 0x7823f0c5ff0b79 0x14ac0e141e18046 0xb6c66b867a8387 0x200e2888a8a8fcb))) (q (q (w 0x3502408cb770b79 0x27c3944827824e 0x275427e409f88d6 0x1ca635484b50b42) (w 0x157a417c11102a9 0x1ed44fb483b933e 0xc9c2af85650e4a 0x281c2c7483d8d4a)) (q (w 0x4fc08080949083 0xc34462410180ce 0x211e1318d58827f 0x216613183151885) (w 0x217609480ab1495 0x62a401c3211005 0xac415781bb04c6 0x219e31988d490c3)))))) (q (q (q (q (q (w 0x21b620a85f907f1 0x21ee62b8c8b1425 0x121a441c44109d9 0x110427f48858e9e) (w 0x19ec1438692910f 0x1d3424b48898ca6 0x223e2ba8946911b 0x35ca44bc6010999)) (q (w 0xbb454648bf93fa 0x304c63542ed85ea 0x232e1a1831c9193 0x31121b4c60b06d1) (w 0x1abc460460b8a52 0x5d42b546af912e 0x55c2c648db8a7e 0x237e0b8856a91bb))) (q (q (w 0x118233bccdb0ced 0x15946124461997e 0x1256220849491c3 0x1582471c52d0d25) (w 0x16fa47dc61f0f2e 0x38d446048ff9486 0x12ec06184969203 0x241635088f69207)) (q (w 0x126a483c15b15ed 0x2104342490f8e9e 0x24ae1a18bc69247 0x11041cac3950b1d) (w 0x24ce5db855e925f 0x274249bc3390639 0xa7a49dc03701b2 0x444326493f8a2e)))) (q (q (q (w 0x252e3bf85be928b 0x248e2ed86a11245 0x13ea058c0b104d9 0x138437a44fb8842) (w 0x25360bd89e50deb 0x17563a581790ba9 0x27b235dc2750d75 0x255e2b386930ca2)) (q (w 0x25760d086531899 0x258631885d91369 0xc6c31785c31aa5 0x140c057846292c7) (w 0x145c346446388ee 0x2106420868888ef 0x29424b2c3eb07a9 0xc2c022801303d2))) (q (q (w 0x1684363864d02a2 0x1cca185c58f0e26 0x38ea4b7c4af0966 0x7661b8836f03b2) (w 0x1d52420c3271081 0x8bc3b849718c66 0x8a61b183610452 0x6065a584cf0301)) (q (w 0x7d46398053063d 0x1dc6357858e845f 0x22a24a5c94b0b95 0x20824bbc8bb0582) (w 0x231a4bfc6af11c2 0x93c2fe48c79c96 0x1f3416287ec9303 0x126c234844c930b))))) (q (q (q (q (w 0x11cc320444d8932 0x1ed419388410d0a 0xc8c0c944698aca 0xc2419186b8930f) (w 0x1c624c5c14b1bb2 0x262c32685451b7a 0x1abc2af86c9049a 0xfdc1fe471986aa)) (q (w 0x262e06087c687fb 0x1cf24c7c5351a7d 0x14fc5ce473d86fe 0xdbc13f81d89323) (w 0x4241e48a9e84ff 0x36fc07243c9820a 0x141c4124993899e 0x265e350816b132b))) (q (q (w 0x264c4cb8073109d 0xce4011806b0176 0x35b40eb82b10732 0xa940ee890883af) (w 0x2cfc66449099986 0x34bc1d58b8501ca 0x1f40408053172e 0x34b419b82091a86)) (q (w 0x2e444848ac3193a 0x8c12c826304ca 0x2b4a040c2a5147e 0x8246a1807d00a6) (w 0x9645618c9d1a5a 0x3961528a3f0046 0x15403e8053172d 0x332202accbb1a86)))) (q (q (q (w 0x96402a83991326 0x20407282a5147e 0x15613282630046 0x32cc043860103ad) (w 0x39402a82391a6a 0x96413182650102 0x75c0434055854a 0x98c02986010986)) (q (w 0x99412c82a50046 0x29cc668868a80fb 0x35b42dd807d0986 0x8c152825904ca) (w 0x18040398053033e 0x1ac05d899480fb 0x154039816b0d5e 0xf1c32c405580f6))) (q (q (w 0x9946b685bd0702 0x1ce2ff82a504b2 0x15403985ff00f9 0x1ce2ba88fa80ab) (w 0x239203dc6ad1055 0x23cc47888ef05ae 0x574406407d91ce 0xdca040c831123e)) (q (w 0x56c46340e59a86 0x75e38388071056 0x3960ab816701ca 0x19ea104ca37123d) (w 0xe66697846508ea 0x1d342988c0b092d 0x216411243ab8ac2 0x9942fd8bed0c02)))))))) (q (q (q (q (q (q (w 0x28fc664825904c6 0x38415280250552 0x251441244659d56 0x28fc07286011886) (w 0x36405d826304ca 0x13342fd86af01c2 0x3961528eab08ca 0x17fc2b0879700f9)) (q (w 0x1abc26685fb0c02 0x39475580e1048a 0x359411240e584ca 0x119651f84cd17da) (w 0xaa4755802501ca 0x3961318259054a 0x964152802508c9 0x11961548eab04c6))) (q (q (w 0x1d0c5b481751c01 0x196635788fe8a63 0x18042ff8a4b00f9 0x295c3268111099a) (w 0x105c28286af0ee2 0x38ca282c6af0c1a 0x28fc28284cd0c02 0x2ec12281ed0cb2)) (q (w 0x3aac070839908ca 0x9946b685a704c6 0xe6612c82a501ca 0xe64282ccd90999) (w 0x169e5e689e08733 0x12e4f6804b1951 0xf9e294853b07cd 0x1e44468813f1185)))) (q (q (q (w 0x19bc56181e5044e 0x1a3c3a683210686 0x1c3c1fd85610d2a 0xf9c2b384ad1556) (w 0x169c0ab804b082a 0x12e3578a3f0c06 0x1c4f2892b087d 0x4fe2fb85b90b6e)) (q (w 0x1e0a1f3c53b1255 0x55c0f2864d043a 0x10045aa80350cde 0xf9c29d8c4d0d2a) (w 0x1abc1f38ac3068a 0xe2c67a8c9e806b 0x209401a8aab1952 0xe6409f804b0c02))) (q (q (w 0xaa405d825904ca 0xac00f80e1004a 0x119415280e5147e 0x244a00fc2b91d56) (w 0x1884220891517ba 0x7741a28d6c804b 0x28fc132820f1586 0x7d41128259054a)) (q (w 0x7c61182a9003e 0x1541a284c28057 0x7c001802b00a6 0xae23c8466803f) (w 0x23a200fc01f0999 0x35743b840359c16 0x12e41a8831146a 0x1b9202ac83b1355))))) (q (q (q (q (w 0x1e72072c5bf1486 0x1e4c546413f8a2e 0x6fc63842a583a6 0x6fe16d825d0c96) (w 0x5fe0bf823d06e5 0x9761d683b10c19 0xabc69681b31a4d 0x248c47842a98562)) (q (w 0xc842fd860111ee 0x2d9411a8cdd06da 0x33e40d98631050a 0xb8432e82b1055e) (w 0xb840a9439980fe 0x87c678415380fe 0x6cc67b8d81051a 0x54e0a9807f05c2))) (q (q (w 0xa1433c83c70fc1 0x28fc11c8bed0fca 0x1fc33a80a905c2 0x239466a83aa843f) (w 0x1524473850b08b2 0x4e441288e91c16 0x5cc0b7813102ee 0x4c60ab88ad11ee)) (q (w 0x189c21c888d0ac1 0x284c32388e5095a 0x17ec2bd813110f6 0xdcc2ff836d1ad6) (w 0xb8451f8153043e 0x18041cc80bb00fe 0x54e32382548263 0x1332098c1310999)))) (q (q (q (w 0x8f4266421f8366 0x36140ee82ce850b 0xb740ce821f19be 0x4c40bb838685bb) (w 0x27b42eb439985ba 0xe642f484d9120a 0x67c09882dd070e 0xb7644b8588833f)) (q (w 0x4c20cfc131033e 0x194c72342dd85ba 0xb8466e8d810733 0x67c26685fb0c02) (w 0x225c482419f85ba 0x1df2098c131033e 0x34aa0cfc64d1792 0x7c15681b30376))) (q (q (w 0xb8451f8d2d0552 0x1fc30085888553 0xac203fc1310552 0x1fc2664131803e) (w 0x211c1058d0280ff 0xb763d888248553 0x2852170c4bb13e9 0x2b4410582a51a4a)) (q (w 0x82e14381d304ca 0xa966a28d030319 0x2ac15481fb15f1 0x324a0fdc009108e) (w 0x99415782b30416 0x15fc2d187728417 0x7ec159820b0b86 0x13320fdc265000a)))))) (q (q (q (q (q (w 0x18042bc42a98afe 0xacc10584cd0376 0x7d426642b384ca 0x2b441e3c18d0763) (w 0x48c44b884e88cb 0x11960fd846503f6 0xb940ad82e111e9 0x209440088e50c62)) (q (w 0x180463c89eb1b02 0x38415a8287099a 0xd042328d4901b2 0xacc132807f0642) (w 0x20040ad864c85c3 0x1abc30089eb104a 0x324c08880bb00fe 0xb8407b82a501b2))) (q (q (w 0x234207bc4cd0566 0x1abc46788cd00e6 0x2aac4ab860a80e7 0x68461342a58a52) (w 0xb8662e85f50567 0x11961c0865111c5 0xab214fc4b5053d 0x113c53041318262)) (q (w 0xb9409844bb8702 0x1d8474b41b7836e 0x14ee2b58ae108fa 0x5e412082ef06d5) (w 0x15e61c28b148a93 0x316a2c4c0050e75 0x1f7435745a38d4a 0x13ee35684fa8b4f)))) (q (q (q (w 0x11922dbc6a3127d 0x1aa401e44658712 0x101620285cc8b73 0x2172229ca1108a5) (w 0x1aac1bd45cd8012 0x12ee1c484ba86f7 0x7e22fbcda514c9 0xe042a641f987b6)) (q (w 0x96e1c0825a8a9b 0x17c2301c1850dc5 0x5743d442e185c2 0x194e4828e668be3) (w 0x27a32cc6a10f75 0x5b4080409f86f2 0xb7e16f89628203 0x124a1bcc6b10799))) (q (q (w 0x1a9c3dc43cd8d62 0xb6355802c8927 0xd8a072c6a901c9 0x12fa1b1c3550d5e) (w 0x19742dc44bf8b4e 0xe0e1c1873c8b4f 0x15322dcc6a70ea5 0x1a7c4b843898712)) (q (w 0x19be35288408a9b 0x124a33ac2db1be5 0xba400344938cba 0x1eb4315467985de) (w 0x1a2e30284cc8cf7 0xe8234fc2390999 0x29ac40e43a18256 0x17b40b781d88d43))))) (q (q (w 0xcae1958adc8d4b 0x1aa619d8a0f1c2d 0x28a2355c2350999 0x961ca8a57004a) (w 0x1ac640280c11131 0x1b8e096804f028d 0x1b963fd82cd1175 0x156a383c16f10a1)) (w 0xd14121470f858a 0x239c08d88ac8487 0x73b904a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1324114368224616471),(13,1094496220117393614),(15,1121499123834839191),(18,69290918202838283242896288751320490034),(19,118761685377159),(20,68915671629080378624761991),(21,1103514964244193426),(22,76472675203001665288863776),(26,123159127916625),(28,65289410570967669760229511),(30,9150620989088540393569),(37,73148646198845036336398366),(42,4722776342873476685838),(46,130305953980587),(52,66498447197157976790171792),(57,73148646198845036336513074),(58,1089990971155439762),(61,15033442334),(62,916148777717380262761917431858),(63,1581239),(64,1035951069798907937),(65,117659959230615),(67,16912867452),(72,1117015860943790113),(75,16913358972),(79,2028471242300489109506482273075206),(80,1117015867454570701),(81,990895282853142668),(82,954879131560116373),(88,1089987120515678387),(92,916142128071627735384957280306),(94,576493741612023834),(95,8929061902373466005673),(98,117659959230487),(106,455612715245090992391564951686),(111,64986515114354248252702858),(114,76170960747855221330026544),(115,1657384043413250121),(116,1139544310817661081),(123,16308986039),(128,544759209186050283942486155409),(151,70726772624412777812230184),(152,1121499123901980838),(159,316950432567998533234344591391),(166,927825094242934871),(167,1288047087694594070),(168,1288047087694594062),(169,9335174031210616160433),(170,1288046537603203086),(179,123155504037921),(180,83569393803297),(181,123158188392481),(189,1026944424863801489),(191,1013416031379906705),(192,616563661211475943816483684552),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(205,1116994424628682904),(207,455617247535904041732648722458),(210,1135043461781241973),(211,37783396502000237560561704),(213,11437526317883373985814),(215,1324087979945549830),(216,1324114368224616454),(219,1121499123834757255),(220,15436898479),(223,9187573047676252905653),(224,1013430876867133593),(225,8929264588548772438231),(226,55012618834602977764950150),(227,284383374490713565741235274140450503101979439223078946),(232,9298212923639857995875),(235,123158188458017),(236,8412584595705812050080),(240,1089990971020664967),(246,2064508),(247,556754126814229462107906768901429443002402),(249,309521584070553912365539541018),(252,76473229078273864857125019),(253,133603213631635),(254,139103926231233),(260,8634112177563386011744),(261,1094477526070411414),(264,7121276475701340618900),(265,76473708765685620539818161),(267,1540279456911474758),(268,2031736),(269,123708011643061),(271,12282306727),(276,64474048483590812123112580156039102481),(278,1094495670428688586),(279,6899915547366716153995),(289,1139544308938301574),(294,2028404386284037923462673126735878),(296,123709823844545),(298,1139544861848338609),(299,282270278373146871828672757766),(301,1035949424760234190),(302,1657395038864875591),(307,12987084341976047943712),(309,534846318737317434147820683400),(310,1089971177462849682),(311,1089973376486105234),(315,921139219441970303187357958226),(316,599232500292500697545736077446),(319,8412584595705744941216),(321,203417369329699),(322,12953460881),(335,106390195037559124419862560),(338,344407132454281079470642773552600880611516),(339,139104060408001),(340,227),(345,9335142475223409205418),(348,235),(359,139101174431920),(360,1035933474257379361),(361,614054529363309102598229131288),(362,2434136759790973803798492227059736),(363,111829881547431942942285874),(364,103372086728974026784038934),(366,113259898740769),(367,73450582465323217091780786),(368,8929291613443661979830),(369,100616656593031),(374,9187505471138766872729),(379,972895731106586825),(380,74960522106096258303393944),(381,1053957225595887754),(389,11693206324639258850398830625206598190873434079250),(390,12618090910408166268950),(405,114852675792886373519155245),(406,869297544232247449),(408,307039355139028688265558687778),(415,1558296054712582170),(420,623996742166607659126263726214),(422,76473745663674068514472104),(433,1441187618913386528),(435,1585320401054195729),(436,1116998272919207993),(442,114856586921469712085499964),(443,32040223946946570214768650),(444,4464548963384440586272),(445,11806461178465904492561),(446,14794739153262386675778),(449,118210990121095),(451,16913268865),(452,9187573049875746185429),(458,576524531696025650),(460,1139547610627449013),(464,986391134678147211),(465,12765561280206010277919),(468,1035947225669755014),(469,542264285573855104046893105174),(472,12550758539),(475,127243279833567804797796360),(477,7416487435122425118868),(480,27808651527885493341773846),(481,8265010643115799937057),(483,102815814008966),(484,564567458592767445992035500180),(485,1049431081818857606),(486,309521583406471128460841713695),(490,1486237360156401674),(491,37782879826512643830841361),(496,4543737650481146651058823999266847),(497,123159128309793),(499,1139534414541709485),(508,128657693171867),(510,7564079388915934544008),(513,1013422628717985940),(514,1090001416650145997),(515,544971292731113504),(518,1053965470992777249),(519,8634067138824709480652),(521,1008926176184057889),(525,73450656103665879947215002),(527,282280554095039643588122443799),(529,247617025176164643819313709072),(530,940945658153457411926331719760),(531,1026937277300465809),(533,36574286156395326617550880),(535,1026944424327389329),(538,123159329751184),(539,835614),(541,5050921699085469258634026959601832),(543,76473745623141674552754376),(547,1026941125121343642),(548,12470404365078758055954),(549,282280555275775397087943393298),(550,846853145309220564801958363154),(553,1053963273782313099),(560,599232500292505204447992463560),(561,121510397894811),(562,1139547609620979900),(564,7545373322991838050063339166851124),(571,4722929486155488034848),(573,74961887327300491655905336),(575,1013427026764497036),(576,53332488683552),(578,1103480874954039442),(579,12618090910408166268998),(581,562985691509030944),(584,76171477315281164759916679),(585,9298249010711395762232),(586,12765664863547799822362),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(590,231),(605,1139531116678127770),(607,138550881648769),(609,6936818045462168944774),(610,14020088512500852293692),(611,1711436585663037532),(612,1121521666105204940),(614,174),(617,626472622282283582506277453976),(621,537328847096122237376208683148),(622,11437499272096421175334),(626,116010826260627),(627,86441553801713007995387935),(628,1008925627905581208),(630,576511335945879578),(632,76473708765685620539818156),(634,124807120380038),(636,851282596369686674),(637,1585320401322639377),(638,12987084341976316444752),(639,1558295504352788506),(640,124523823969265791388745760),(642,30),(643,576478346570022926),(644,102266997989527),(659,1121514516997619865),(662,1139536064883155144),(663,125359158419656),(664,1121521666641952913),(667,1135035763991093344),(669,626471715514104891236194934944),(673,563016481593032760),(674,576491542320398358),(675,1032515439619671655611281924127),(676,869298093518168209),(677,8929066404873044705419),(678,563016481593196636),(679,1121530463070650568),(681,6936669410179979288716),(685,576527280542253112),(686,4612231017761222754369),(687,3539072),(688,3440768),(689,309521584144417456451582492706),(690,3383424),(699,194621209395299),(700,1139544312092827861),(701,15705358563),(702,16242229475),(703,1859759),(705,1693423836756484184),(708,8486488680436113793171),(709,1819518574713471015),(710,139103322177696),(711,3408000),(720,3506304),(721,11806479192865622130720),(722,544757697290793400622189265036),(723,1035928528602734689),(728,13208413748962376736809),(731,12987070831177367224352),(732,66527366414392),(734,128108541313192),(735,3473536),(737,133605830647955),(742,8634062628076712550547),(743,12617969311018801094687),(745,828762946549137542),(746,7121285487297299619964),(747,1121521666642018497),(756,1121515067424448672),(758,12953493657),(760,4722803382067117940761),(761,138554371817644),(762,130307833036972),(763,9298280542513307295960),(766,576493191252230170),(769,32040223802813787805122570),(770,869290946692645017),(773,5132048863433349210006662137102540),(776,626472924439766858985140256943),(790,64685132227626951044759566),(800,13724918087124272185396),(801,7627107077052457967525339045756980),(802,13724936103172250435636),(806,576478346570055702),(809,14020660531782042222652),(810,1135043461982863540),(811,1117027414004367540),(812,68727262240860),(813,1135043461982617780),(815,1135013219238289532),(816,7708226811946787259663774789345328),(817,139102919475354),(823,563009333223759931),(824,15089887047994768236578),(826,9335174024060367970472),(827,75264635318065312367788238),(828,8412584594056007590023),(829,9150679556779517911218),(833,576514084523606048),(837,106114214789273),(838,576514084792041504),(840,1135013218701246488),(845,562985691509047338),(846,68726658236496),(847,12953460905),(848,864791192133902366),(850,1026926830530420889),(852,9334921798841533825192),(853,12953460909),(855,1572993),(856,8043600154838469697559),(857,14351864145614343323654),(858,13651153631026661179442),(859,14647012050793696149510),(860,14315123789751604543522),(861,2312442301262406305528384630046738),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,3449143),(866,19949416044135956002979846),(867,3514655),(868,3547451),(869,1121502421832769696),(871,139102919016531),(873,1139544861848600785),(875,1058448728716075162),(878,1013422079767593088),(879,4722884455657577693222),(880,14499591230488700059682),(881,544759510679549847462451773586),(882,9150422813657874776121),(883,1094477525197996179),(884,309521583849251543470790049826),(885,576524531696156754),(886,10884029392041627942946),(889,30225285546889652440727562),(890,123708548259985),(891,1121530463070388391),(892,76171514204267911373545639),(893,282280554095039643588122443794),(894,120960977576075),(895,9298276025712023183453),(896,2596457946921626782605488307961888),(897,3383607),(899,106114617548953),(901,3547447),(902,12765628834200420605963),(903,4722911482202137485337),(904,3121467),(905,3416379),(906,123615100291544634567647238),(908,9135121246392914320891094153031535434934031302662),(909,113262583742497),(911,7969961801733610037384),(914,3547457),(915,66528238952536),(916,544988887400505424),(917,11806479223652350337056),(918,14647165200672710262850),(919,3252597),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318099),(923,1666430276136091730),(924,10551929453568162258958),(925,119860593377307),(928,2028466291749516060052333485178886),(929,125359426871496),(931,80273610948638),(933,7121285487298574753916),(934,3449175),(935,3514711),(938,576529479565672540),(939,3514715),(946,1026944424595816648),(947,102816485294234),(948,1058466323049701515),(949,563016481593065532),(952,3408064),(954,3449191),(955,819754099772031030),(956,972895730502393991),(957,3416427),(958,576493741612089370),(959,3481963),(960,544988887132012576),(962,544988887400448032),(964,3473533),(965,59485062437019639940397353019881619527),(966,68726658039856),(967,68726658187306),(968,576496490458251296),(970,139104597278913),(971,3449203),(972,7708187196958688130282974519984208),(974,316941969902793790093026131999),(975,4722803382066446860314),(978,136355885244595),(981,4722884429816101527578),(982,136355885326525),(983,21270163250965454466994218359836917792),(985,11806479192865622130736),(987,120409476784298),(991,133605831188693),(992,614087778107247297475147137080),(993,7140032177226632345236222520336416),(994,576527279736946744),(995,4722776342873476685846),(996,133605831155925),(997,1135006073687965825),(1000,10551929453568162258970),(1001,981904030141407378),(1013,9298167937122211668057),(1018,684627416971264024),(1025,1711489367120257131),(1032,1049465171444301974),(1036,309517956149306867213540851746),(1037,1657391190574424112),(1043,8412701688746569187496),(1047,1288114707659669518),(1054,2535600812172505880590685340917794),(1058,837768498281513018),(1060,864771402066083904),(1061,563003285842886688),(1063,113259496685702),(1064,106114617548960),(1066,981883686357368922),(1069,4722762847470307696671),(1072,6899911046515867697290),(1074,122408203798455938494070850),(1075,9298023770806375309376),(1076,133605831123122),(1078,8154397743114857177230),(1080,1135006073687965820),(1082,1094478076094881962),(1083,1013430876330262673),(1086,1753174),(1087,869287647553724561),(1088,106114214731921),(1089,4722884447410435317786),(1090,15827824379233628250182),(1091,12765664862997775466522),(1092,1139547609688113333),(1095,9150638968851158327395),(1099,207),(1103,12953428113),(1109,138554170261613),(1114,9298276039463032750258),(1119,10588949044705781800982),(1123,8265006119717513207839),(1124,8929070911222122463402),(1125,1139513521673158810),(1132,65891032380411818996760648),(1133,139103322177681),(1134,139103322177569),(1135,123709823844505),(1136,576496490189815840),(1148,8043744286519219970071),(1151,3022976),(1152,1117005970171936825),(1153,12618117929806504124441),(1155,10551929459065653248025),(1159,1932092074401251350),(1166,1008905284121591904),(1169,68727262240828),(1175,4722888963654446407730),(1177,576496490458316832),(1179,106115422830746),(1181,6752269527285920596103),(1189,576519582752784426),(1190,1139536065151049873),(1192,1094495120471548102),(1193,1094478076094660755),(1194,235301998436383),(1196,196819561537571),(1197,125359158403281),(1198,1139547610627408053),(1199,2629919),(1200,931042139757982528364947710013),(1202,1486237360491945994),(1203,10551947470165694996502),(1204,708176663915671775896394014742),(1205,3449209),(1206,3088705),(1207,123314123386405015691821122),(1209,8264979067335235330075),(1210,1026940026482163865),(1211,9150449853946866901047),(1212,1121529913046163637),(1213,1693419988130259032),(1214,8486484160886587252763),(1215,864721918002200606),(1216,4722884429266077171738),(1217,4237315833064303522959802078134545244209348674),(1218,9150269686871960772624),(1219,1000285777286429109445917474850),(1220,1035907085978312785),(1221,38688983800832165461352473),(1222,3481959),(1223,139102919409851),(1224,139103322112153),(1228,100617260548153),(1231,3547423),(1232,2515288693821595256373964144181282),(1234,101167352135703),(1238,1026944424796749978),(1240,1094477525801844870),(1241,11437526296992653131814),(1244,118211527385238),(1245,837771247731761298),(1246,139104596893867),(1247,2629947),(1249,68917073743778261719703712),(1250,1026944424662892697),(1251,1121523864993988761),(1252,1139547611231568050),(1254,139100771729562),(1255,963850593868234838),(1257,103912170848286),(1258,3514721),(1261,9150548930945954291766),(1262,1134987379708313724),(1263,1008886590141939808),(1265,9335079445721024561305),(1269,1572928),(1273,7822338331537795268742),(1280,1139516820342284448),(1281,9335079442422691348680),(1282,9150593984536427307062),(1283,3416445),(1285,14315123807345938333762),(1286,7121280982050149761170),(1289,1139547611231617208),(1291,1139516821147631770),(1294,824241204979908742),(1295,1139547611231699122),(1297,16644833409),(1302,1612355193964904486),(1304,103366643761299),(1305,1053905541636317214),(1311,16711983288),(1313,3481969),(1317,8634062630277010899082),(1322,1135043453391888414),(1323,3416435),(1325,9150639008432972570679),(1326,828762947891413043),(1329,8966144560948835467414),(1334,1117027414004408500),(1335,13651113095330338922551),(1338,139101174431889),(1340,11585073225236054728730),(1344,1103514961828012178),(1346,1135020363916157043),(1347,1139544860908855483),(1348,1657454966879551568),(1349,1711436585058926652),(1350,1026919682631098536),(1353,8486470663288824971398),(1355,1094495120404332698),(1360,1103507267595632840),(1362,1026944424662982860),(1365,1121521666642092236),(1367,120410617782426),(1369,8966135548799832473746),(1370,1026944424931451080),(1371,8634112159971199967296),(1375,9335169527061367455956),(1377,1026919683100868776),(1378,9003105606939157643476),(1379,7121222423158688219275),(1380,9298280542513307254996),(1382,123709555318944),(1384,1094477526070542490),(1385,869297544030929050),(1386,123709823721632),(1387,139104060407869),(1388,9335169527061367455961),(1389,990912329109119178),(1392,1139534415481405600),(1393,123709555384526),(1394,1094495120471548054),(1395,1139539913039519898),(1396,1094498968963571890),(1397,1094498968963555482),(1398,1139544861244612796),(1400,136905573990569),(1401,118211594494102),(1402,1094498968963571893),(1404,1094498968359362743),(1406,134702725243050),(1410,1121520016703504534),(1413,133605428519059),(1415,7505387856700126030729720984199195),(1416,1630371791766306890),(1417,106115490054297),(1419,1040449725517127830),(1421,26296202859679909463449626),(1424,73450582456316567458594962),(1431,123617277192009961460531234),(1434,118761685926023),(1437,86441553675596823252877329),(1438,106114684551225),(1439,1121520015226929305),(1440,2434178864865653283477311055216692),(1441,8486475169637500305608),(1444,75264635318071910108684488),(1445,1121520017039089872),(1447,1026919682631073959),(1450,130307229155533),(1453,1612355193965133894),(1457,1139547611231781084),(1460,15101173905),(1461,13208332681418425622535),(1462,990912328639283375),(1464,9298276039463033012434),(1465,29922832695026112912244742),(1466,19948530483311984024567814),(1468,11437373169657520209951),(1470,106114683740217),(1472,74961702814824861019668632),(1473,9335151509363786260680),(1479,1139547611231699154),(1483,1139516821147566234),(1487,1089992620221554834),(1488,145657470096019569166547312004427082432546),(1489,1139540462862344379),(1490,1121529913046376658),(1496,11585118260682304167978),(1497,118211594018951),(1500,106115489857593),(1501,1121530462131069129),(1502,1657454969027035240),(1503,8412728729038245978272),(1504,139104597278907),(1505,1013427028308377744),(1509,1139544861848600780),(1511,118761684885527),(1512,940909693458729988909940834361),(1515,139103523545288),(1518,13651113095330943262770),(1520,6494033124651959435400),(1522,13873608934620693921833),(1523,8412584591307564245127),(1524,8929206035155875692742),(1525,1094495119531794579),(1526,68915892971992665942253714),(1527,7627107077052457967525339046019156),(1528,98967590600734),(1529,972895730301067417),(1531,73146875099735434166681735),(1532,6936818041062713081990),(1534,106115489980561),(1536,8486371567602402451558),(1537,307039356319764441765379637314),(1539,824256600088977543),(1540,8412584596255030968459),(1542,9298276039463032791218),(1543,1630361895557636173),(1546,1135043461982617789),(1548,1089975025887764626),(1549,8929066404872709161106),(1552,1396214294534086678),(1556,8929215044004330766538),(1557,777500098112323837167787278395),(1558,11806479223652350386217),(1560,995415378779332754),(1562,1013428676367556761),(1563,1657393389329195085),(1564,1089990971021205705),(1566,76473560948512811589664939),(1567,106115422879904),(1569,599233709255209296722970951818),(1570,599233709292125307270466224332),(1574,1139544861848338604),(1576,1121521666105114777),(1577,1121502421899804825),(1578,1139544861848338603),(1580,1121523865061171353),(1582,130307833036971),(1584,139104597278893),(1586,1139539913106481325),(1588,13208386729564038815782),(1589,8929070911221921120426),(1595,139103993299117),(1596,134156727500975),(1599,1139547610023649488),(1601,968374537145409671),(1604,130306826453197),(1605,76473745663674071132086487),(1607,8486321992267675230262),(1608,869297544769216672),(1609,1094478076094898330),(1611,1139513522210095274),(1613,123709756735696),(1617,1121502421899878560),(1619,7969961829223346929810),(1620,1139547610359202005),(1621,788223404620783751),(1624,139102919286954),(1625,1139516821147680944),(1627,1139547610761617589),(1630,120960977617083),(1635,1117015863091470423),(1639,134704335896755),(1640,117112015798416),(1646,1139516820946280621),(1649,76473561155699287719903404),(1650,106115557031966),(1651,1121502422503882782),(1652,1121514518809747640),(1653,8412728725739174199456),(1655,8412728729038447386839),(1658,136903225057464),(1661,1135043460975263849),(1662,1765440743427858438),(1664,1117021365884239977),(1667,1116991675178483832),(1673,968375087236792473),(1674,76171477315281164759933111),(1675,13651113095330339184727),(1676,1139540463198101692),(1682,124806650757288),(1683,8412557571359201657000),(1690,1121502422705234089),(1691,15705333935),(1692,13872528070710125191224),(1693,1099011914909573335),(1694,1094495120471548039),(1698,1094478076094898346),(1700,1094477526137757831),(1702,85222285762590),(1703,8412710711340798935190),(1704,103367622207080622914215958),(1706,626472622319213121990771024044),(1707,1139544858761224364),(1711,247604330274300416515931127814),(1712,698140964632444958),(1713,120410617364555),(1719,511805451490984385436834557390216818393122),(1720,1013416030842986649),(1721,11437499272096421175318),(1723,1139513522210095258),(1724,810742502202212376),(1725,1053941280395296874),(1726,846779546028318867),(1727,1139547609419391129),(1728,113261778665640),(1729,828762948898177171),(1731,1139516821147631786),(1737,1035926881885814886),(1739,1630433370859986986),(1741,1094495120404390089),(1742,11437373169657520111647),(1743,1139544311555645621),(1744,11806208974138932191257),(1745,54408192786748712834834463),(1746,16711983320),(1747,1441187618913452080),(1748,1035911484024561697),(1749,869298093920878737),(1751,123315045737123898500644930),(1752,2434178864865468816027776591470626),(1755,1914089222441812010),(1757,2535600814892773518725530872250402),(1758,117570471193471488694116358),(1762,1026944424595423377),(1763,125359426314385),(1764,8966135553199758000274),(1765,1396207697397170198),(1766,921139219441970303187357696050),(1769,792729753094307879),(1772,117570471175457090184601610),(1773,8412728726838752960665),(1774,8412728728488490205391),(1775,950361788171845811),(1776,1139547611231649980),(1777,1693419988130259000),(1778,108211921663782136115421222),(1779,1121502422705283232),(1780,1396217593001820182),(1781,1121521666642018464),(1790,8117436690524714205329),(1791,8412728726288997138577),(1793,101167352037399),(1794,139104060448956),(1796,626472923997202643147464048809),(1799,76473745663672971553325268),(1802,9150404794861318774800),(1804,136904768684089),(1809,6789217058628868161672),(1810,120410348937350),(1815,1121529912375025817),(1816,1094478076094881946),(1817,128656685899885),(1820,111829881506892948957519927),(1825,931005871429762087546587136056),(1827,1139544861848379573),(1828,869298093987930257),(1831,1053965466496508000),(1833,9150566947541339070491),(1838,810742502202146832),(1839,9298275989428407902297),(1840,1135020362305347675),(1841,106115221528721),(1842,136902151053457),(1844,9298140900131283918875),(1845,981890834323800154),(1848,9298276039463033053394),(1850,1026926830597505163),(1854,8486466127797655748697),(1863,981868291314892833),(1868,8265010643665354555488),(1871,8412728721890614706329),(1877,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf622e82690c5d 0x95a3a9c0530259 0x854561425784e6 0x1d8650f8de116c6) (w 0x20da048c09111a5 0x25dc44846a18d42 0x20c469c88368ee7 0x1a54544836c8f07)) (q (w 0x378410a8b628f27 0x1ea616085a2842b 0x20843d8c2330f9d 0x1b8e37181408f73) (w 0x143a3ddce6111cd 0x59a287c50d173e 0xc9c38047dd8bda 0x228406888308e03))) (q (q (w 0x1de63bc81968fc3 0x1f960ab860502d5 0x207605780ad1391 0x173e41285cf1129) (w 0xc1c02481ff0c05 0x358425248358612 0x34f443e483b966a 0x59a420c4ad096a)) (q (w 0x49c4d647e58fca 0x37ac2188530908f 0x217625688da90b3 0x2a8243dc03317c1) (w 0x223629f88db15aa 0x33ac552842d1bfd 0x225c456442d96d2 0x230e3238af09133)))) (q (q (q (w 0x1934468c0d11129 0x35cc5be8a7891c7 0x1b6c36186d90e26 0xe0432b8bca8db3) (w 0x24bc47948fb86fe 0x225c482c8e511ce 0x2c1403f82450d5e 0x28c463086310056)) (q (w 0x1a541068319003e 0x2aac3bc49098686 0x242409582a5087e 0x31841f381a30ca2) (w 0x83418e8a3118ca 0x103a0d1c3430d2a 0xc643d28c6507ce 0x159c1a18695041a))) (q (q (w 0x68463081a314da 0x103e35786dc854b 0x1abc20786011209 0x91431883e700fe) (w 0x319447d820d0632 0x31840d183430d2a 0x1b72152c2a50342 0x128420883a70bfe)) (q (w 0x23ec2b382a5166a 0x6840d187a514da 0x31841f3807f0d5e 0x1a54106831918ca) (w 0x38120d1c53f0686 0xd0c0d18d45041a 0x8363c585988347 0x762152c2dd1181))))) (q (q (q (q (w 0xb7618d831d04c2 0x17121d3c2eb1921 0x166a1f3c3eb07e6 0xd320e7c1cf0396) (w 0x284c4618da5050e 0x132c25242879bc2 0x15d445b434d88a2 0x323c45143eb9172)) (q (w 0x104625a8682881f 0x2814341443f906e 0x10fe43e843f1636 0x12864528a050e4d) (w 0x20b441b84b50f5d 0x26242508b1b1046 0x10fe511887d087e 0x10fc44d8b1b1055))) (q (q (w 0x26ec30a831d0222 0x21f415a824504da 0x12864d886d6887f 0xa1a2cdc6f51569) (w 0xcd47184287842a 0x194619a88748b8b 0x15a21e5c1e30795 0x13fa2b4c4e10852)) (q (w 0x23f236bc4410236 0x160448689311a2e 0x29543c146dd8b0e 0x96012858e8deb) (w 0x20c441482d71065 0x204c0ad88368ef3 0x208e0028bf68f17 0x372405780ab0415)))) (q (q (q (w 0x19ba055c26515f2 0x82e245868d0c12 0x1a12414ce711669 0x71a43ac35f0c0e) (w 0x71e16482cb0cca 0x19962b68ddb0ad5 0xd233dc4f90cf5 0x233a461c4171696)) (q (w 0x2d0a47dc7e90466 0x117427c42f785ee 0x23f63238b8f0c52 0x3782482c0c112cd) (w 0xd2c00648fd91fa 0x21444224909868e 0x11de3518476922b 0x185c234c7a308d1))) (q (q (w 0x2ec42e3869b0ce2 0x1b243c4877f0bb6 0x24ae19389230abe 0x183a234c67108d1) (w 0x1a6c49586171682 0x1dfc5218bb10b8e 0x11cc2af86c90f12 0x19bc1f883271246)) (q (w 0xed45d046178bb6 0x183c15e83f10c2e 0x1e2452187b30f1a 0x248c239855f0e4a) (w 0xed62ed866f064e 0x10b230bc3451a89 0x6242e3442d82ea 0x36ec215466f830a)))))) (q (q (q (q (q (w 0x338a215c6070c12 0x10bc446847f00ca 0x11fe29f856d16d2 0x1a6e19c86a5062d) (w 0x2682352c3211771 0x17434a43f387e6 0x1934180829c911b 0x24ae2af870b0182)) (q (w 0x222e445860111e5 0xaca479c2e7055d 0x892497c1f10346 0x9ec499493183ce) (w 0x24fe3388b2f1246 0x17fc15881bb0b4d 0x6ec0de85a6928b 0x24cc1808544837b))) (q (q (w 0x255e1aa86af0c9a 0xc724b1c17d1d3d 0xf3c0f3850d1006 0x200e2ed8b110b8e) (w 0x2002269c07f09a5 0x11646154971912e 0x264e319892292ef 0x122a4cacd9b1569)) (q (w 0x168a4cbc23302be 0x203a4cdc32717a2 0x265400d499d8572 0x144c28a8a0a932b) (w 0x5a60b488068a2b 0x368a4d0cae91115 0x1a4c4d1c28b0482 0x14d41a78a7506e2)))) (q (q (q (w 0x268c1b849a782ae 0x1fda4d1c15706de 0x1fc24d4c36b047a 0x201c0b487fd1346) (w 0x11f45858ca69357 0x399460a865508a2 0x26ac1a583471af2 0x1ff43f889a700fe)) (q (w 0x35e232ac80702d2 0xd2c3d683471cca 0x1ff43f886551346 0x283232ac80702d2) (w 0x353c31580a904c2 0x1eb603f880b08b2 0x222c31986591339 0x144440988150f5a))) (q (q (w 0x1ba43cc47ad8a66 0x19a42ac8555097a 0x1e9c3b186330a86 0x156635185650f6a) (w 0x1fcc2ac82b51351 0x222c0ab88150ffe 0x201c0b487fd134e 0x32f44dd89a88ab3)) (q (w 0x156422c8b0b0c56 0x269c03f88130f5a 0x55c32a88070fe2 0x379c13881690ffa) (w 0x9c60b487fd02ae 0x55c7328da306e1 0x1fc403f827105f2 0x201c0b487fd02ae))))) (q (q (q (q (w 0x1eac0a4854484e3 0x14246a742f9849e 0x11644bb862b0a66 0x157c17c86c91116) (w 0xc843f8880b056a 0x1fc3fc83390ff6 0xd1c6bc824106e6 0x1a8c32a82710696)) (q (w 0x55c3f889a7102a 0x59c40381690ffa 0x20542a3888a82cf 0xf0c190834f0f56) (w 0x20142c787f10236 0x201c35687f902ce 0x1fdc0b487fd00fe 0x5a66aa8c4c82cf))) (q (q (w 0x88c18c82450c59 0x88e300815700d6 0xbc2fa837f0749 0x170c16f81951746) (w 0x367c354833b062a 0x1a9c69c8e7c84e3 0x1d3c3d3849911ea 0x22545bc87090e06)) (q (w 0x209403f80c510fa 0x9144d8802f071a 0xad40418271142e 0x18c433f874b00fe) (w 0x77c0e98c4d0c8e 0xcec1b68d9f0d52 0x74c111822503ea 0xdc41b682b50d52)))) (q (q (q (w 0x367c300833b0bf6 0x74e03f85ff0afe 0x77e6f08463171d 0x7d62318625150d) (w 0x7d43138631087d 0x77c0cd817d0baa 0x7c46be8ad30632 0x17fc2bf8d9f03a6)) (q (w 0x55c1b6867f00fe 0x30f20e9c33b06e2 0x8d435486510c9e 0x74e19d81d30472) (w 0x2bf20efc33b1aad 0x8e435481df043a 0x23240fb816883bf 0x1fc0ef836d0c22))) (q (q (w 0xaca0efc1d30676 0x1fc0e981df03e2 0x1ab444d41d3899a 0x7d6356880683bf) (w 0x20dc3f681611249 0x9c6356890a8447 0x257463581331bc1 0xe1c511833b172e)) (q (w 0xfa099c6af00fe 0x128c08583bb0042 0xb7e06089708217 0x222a17cc5290a15) (w 0x1ab445843bb8c5e 0x9361268306887f 0x10e42b9861b0775 0x151e356891c88c7))))))) (q (q (q (q (q (q (w 0x30408d86d91209 0x193c72345598d5e 0x7e60fc8ae68ae7 0x175651f84c91c11) (w 0x133451185fb03f9 0xc3443e461b8d5e 0x942316c4ad099e 0x2112317c6af0a7e)) (q (w 0x25746bc8e5d1676 0x18b40e98751133e 0x34d416f862f099e 0x54c445823d046a) (w 0x1abc266861b167e 0x1fc4ae877682a7 0x133430d82351a6a 0x151a0a9c1530d5e))) (q (q (w 0x133411a8d3512ba 0x54e357861b02a6 0x18542ac8611087d 0x1abc03f81df099a) (w 0x1b0c61089c88ab3 0x24141e086db0872 0x26f42888133087e 0x156444586471bc2)) (q (w 0x151c0ef81f50182 0xbac15a8d3500fe 0x55c30d836d05e6 0x1abc266815306e2) (w 0x7f60fe86ae8783 0x54c1b881770781 0x7c409941538d5e 0x10e45b64133899a)))) (q (q (q (w 0x35cc3828a570c42 0x222c31885ef049e 0x14d410a86930d2a 0x7d40608133087e) (w 0x280466e82b505e6 0x77c13883990a8e 0x34d403f815303fa 0x4ce357861b099a)) (q (w 0x5dc500407b80f6 0x1ee26686af00f6 0x4cc69a895d17e1 0x1ec35784cd0c36) (w 0x1abc1a784cd0bf6 0xdcc42884be80f7 0x5dc03d86af099a 0x4ce03d83870d5e))) (q (q (w 0x1f2c25f821b070d 0x4cc11c807b046a 0x2b8a03dc4cd0d5e 0x204a099cb710f92) (w 0x1b9c44541539ae2 0x88c0a988d283bf 0x1fb441b815f02b2 0x23544c988ce82a7)) (q (w 0x20843d8897e83eb 0x198210ac6a103fb 0xd7c16482cb1032 0x86e399867100f6) (w 0x9c60ab8851118d 0x23321afc23d18a5 0x207a1c3c7e702be 0xe6641088390f66))))) (q (q (q (q (w 0x184a1e0c07b0b41 0x1f3221fc07b11fe 0x1fc225fc7cf02b6 0x59625f816502be) (w 0x1ec22086330dd5 0x46c1938308897f 0x15665ad88b68a8f 0x73412782b71069)) (q (w 0x116622c888a8b43 0x222a137c61504dd 0x192c445426184c2 0x186e314888a8c23) (w 0x222a310c6271115 0x185432b46278c56 0x18ae4d8888a8c53 0x9b21b2c07b06c9))) (q (q (w 0x1854233426d8c2a 0x99e03d826688cf 0x19aa316c6471115 0x1ec336462f80f6) (w 0x192e03d86668c8f 0x222a327c07b0cd1 0x1154445445188a2 0x117e22f888a88ab)) (q (w 0x222a22ec45d1115 0x1ec30646258c4a 0x195603d86888c1b 0x1a12307c07b0c1d) (w 0x1ec27e465780f6 0x198603d868689fb 0x222a132c2651115 0x9a444546498c92)))) (q (q (q (w 0xd8603d836084d3 0x141a309c07b0c25 0x2a5c445450780f6 0x15f630a857c8ccf) (w 0x2b22334c61514d9 0x2bac445466b8c2a 0x1a165b8888a8cdb 0x222a2a2c07b0a89)) (q (w 0x1ec42d468796c6 0x15e62bc888a8d13 0x2fa2351c615157d 0x1ec2b246a78c2a) (w 0x156e03d855a8acb 0x157a074c0e91115 0x1ec2b0455f80f6 0x163e03d858e8ac3))) (q (q (w 0x2fba2dfc07b0b7d 0x1ec2fe46a980f6 0x1ab63df888a8bfb 0x1932357c8691115) (w 0x1ec4c1464d80f6 0x1b6e4a8888a8db3 0x222a373c6151889 0x185461446e99916)) (q (w 0x1c1630a8c388e07 0x222a384cac51115 0x185456c474b97d6 0x1dde3e4888a8ea3) (w 0x222a3cccb211115 0x1ec34147ad95ea 0x1ec64bc888a8d07 0x17da2a5c6150a95)))))) (q (q (q (q (q (w 0x1ec36f45f78c2a 0x1ece4a9888a8dbf 0x222a375c07b0dd5 0x287c44547bf981a) (w 0x1f2e63c888a8f93 0x222a3e7cd151115 0x34f444547f1916a 0x1fe669d888a8fef)) (q (w 0x222a346c07b0d19 0x351444547ff9a92 0x13c630a84f0900b 0x1d52109c6150425) (w 0x2acc445475580f6 0x1df603d877c9017 0x1e4242dca631115 0x3784445479180f6))) (q (q (w 0x22d66e4888a90d3 0x1be2321c07b0c85 0x1ec3ce46f98c2a 0x160e03d85828f3b) (w 0x2f23cfc07b0f3d 0x1ec2f840bd80f6 0x231e03d8e428be3 0x1eba3d5c07b0f55)) (q (w 0x185424947af80f6 0x1f0603d87c08927 0x1f123e1c07b0f85 0x185405f47c580f6) (w 0xb6630a82d8817f 0xf21c4c3891115 0x1ec3e3403d80f6 0x101630a84048f8f)))) (q (q (q (w 0x9e20f0c61503c1 0x124444542798c2a 0xd261a4888a8923 0x222a2e1c5c31115) (w 0x8b4445401b8036 0x106e20d888a845b 0x13b2464c6151831 0x18540d244ed80f6)) (q (w 0x220e03d8882834b 0x310a466cad11115 0x185430548cf8c2a 0x238603d88e08c17) (w 0x222a230c61508c1 0x10ec44548ff9c1e 0x24165c7888a8877 0x26024a8c6151501))) (q (q (w 0x1ec185495380f6 0x25de03d898a8617 0x252a114c07b0451 0x324c445494b80f6) (w 0xa7e03d829e92f3 0xb821d5c07b0755 0x1ec09f42e18c2a 0x3de07b888a827f)) (q (w 0x1f20cfc07b033d 0x1854039407d8c2a 0x97603d825c80e7 0x1d24bfc6151835) (w 0x185429d40758c2a 0x12e30a804a8a77 0xe520fdc1fb1115 0x1854015439580f6))))) (q (q (q (q (w 0xcae03d832a8057 0xaca0dfc1bf1115 0x2e9444542b38c2a 0x143e30a850e9303) (w 0x238a40ec81d1115 0x90c44548e380f6 0x1d863b0888a8487 0x24ca16ec2dd1115)) (q (w 0x1ec380493380f6 0x1e0e03d87828e03 0x152387c07b0e1d 0x2104445405580f6) (w 0x1cf639e888a9083 0x2ef23c9c07b0f25 0x23f4445498380f6 0x185e30b888a91fb))) (q (q (w 0x222a2e2c5c51115 0x19ec44546518ca2 0x82e03d820a8cf7 0x921dac07b0769) (w 0x1b72012c61500f6 0x185441146dd8c2a 0x1bd603d86f49047 0x222a43ac07b10e9)) (q (w 0x12844454287850e 0x262e572888a8943 0x2c21a6c34d1115 0x20a444540b18c2a) (w 0x11a603d84689053 0x24aa055c0ab1115 0x1854497492b80f6 0x24fe03d893e925f)))) (q (q (q (w 0x10420e1c6150385 0x1ec4cd441180f6 0x26564ca888a80f7 0x222a0b4c61502d1) (w 0x4cc44545738ae6 0x1856717888a8267 0x5ea445ce150fb1 0x2f0c233459b8b36)) (q (w 0x267672f89269337 0x1ed24d1c7b317f1 0x116452549a78aca 0x26ae319864e9353) (w 0x292a4d7c2bf1265 0x15d46db49b188b6 0x23bc47889b58b7e 0x26ee3888656936f))) (q (q (w 0x4b6051812d0285 0x31a20bec17d05bd 0x67433a49bd8b52 0x270612785448ceb) (w 0x1c0a439c60110e5 0xc843c8470395b6 0x272e27180c49393 0x1582439c8731129)) (q (w 0x275e18689d18e9a 0x4640a88047110d 0x12041d685150d66 0x275c06480cf0f02) (w 0x14561e087570d8e 0x1e066d385650e39 0x37124ecc23f1c91 0x270c12849e182ea)))))))) (q (q (q (q (q (q (q (w 0x10a467549c382ee 0x5dc4e187430a7a 0x14f61ed822c8853 0x21a24e1cbbf0ad5) (w 0x14ac00d49c99392 0x7060b881c093cb 0xd144c884010d29 0xb7619c82dc93cf)) (q (w 0xb04327896d06c1 0xa7400c829a92db 0xa6e3ee816a8033 0x1f7633c8033021d) (w 0x27a617482ef0015 0x3e4ef8161001d 0x16e21e1c3c30999 0x2a442d49ed896a))) (q (q (w 0x2a63cc89a10b86 0x10f621e84730dd5 0x412334c6730cd1 0x1bfc4924037806e) (w 0x1e6616083608dff 0x2a2a4f7c1f511a5 0x176c4da49a7934e 0x133430088ec93e3)) (q (w 0x67e15a819e91db 0x27d616084b506f1 0x5124fbc0e11045 0x23b44a640a5814a) (w 0x2ec4178d4c929b 0x243c1e0482f80d6 0x1fae3f5894e921f 0x1d1a16ec8ed05b9)))) (q (q (q (w 0xad4156400f801e 0x196c1358626855b 0x4f424180f1016a 0x305431340f18286) (w 0x6c371834f09f2 0x3024371426b80fe 0x23c04683ff0482 0x49402980631cc6)) (q (w 0x17ca047c8ed0246 0x1b8c205834f0696 0x393c2a689248817 0x14445eb88f709fa) (w 0x275426685fb0816 0x23b401a84350782 0x16c03184ad04d6 0x5bc0478123024a))) (q (q (w 0x135426584d109ae 0x2a01ac8ed12ea 0x4f41a3834b0d16 0x23b44ba806302de) (w 0x3d407e80fb006a 0xc07180eb093e 0xdca01ac89700fe 0x894266406383b6)) (q (w 0x3e40b78062811f 0x18e03f800301c6 0x6a07ac8ed1ce9 0x3d458940fb88ce) (w 0xc07180f900c6 0x2b1c4f4406380fe 0x38c0b78063021e 0x23b401a807f0006))))) (q (q (q (q (w 0x5bc355836a80c7 0x3e434f800a81f3 0x2d4079816f06d6 0x1fc00180e300c6) (w 0x5bc345406391da 0x1fc00180e301f3 0x23a031c06301ea 0x27a408781d503b6)) (q (w 0x5bc1a580f5026e 0x3d6476805900a6 0x5bc177869f06d5 0x8d44f48b1281fb) (w 0x23b4001807f038a 0x16407a80fd099a 0x38c01a806300a6 0x10b201ac07f0006))) (q (q (w 0x18cc3f5405991da 0xe2a031c64f0c8e 0x23b44f140f591da 0x4f6476897481fb) (w 0x2d220e2c8ed0a59 0x23b455541d591da 0x89647689c483b7 0x2a006c8ed0019)) (q (w 0x23b4003400b91da 0x9ae4768b82800f 0x1ba21c5c8ed0991 0x23b44ad440b91da) (w 0x10d6476852e885b 0x1d92241c8ed18a1 0x23b45eb44c991da 0x13f64768ac28997)))) (q (q (q (w 0x2fb2296c8ed1405 0x23b45f3452f91da 0x10be476842e8be7 0xa2313c8ed1a4d) (w 0x23b442d402991da 0x5ee476817a8d57 0x371a374c8ed1bd5 0x23b4546476591da)) (q (w 0x111e476844690b7 0x1d0a20dc8ed0835 0x23b4176474391da 0x10ee476843a85db) (w 0x175a413c8ed104d 0x23b467545d791da 0x76647681d892b7 0xf220c0c8ed0301))) (q (q (w 0x23b421343c991da 0x14c64768530884f 0x26b24bac8ed169d 0x23b429d49ad91da) (w 0x19e647686788a77 0x211a3b0c8ed0ec1 0x23b442c484791da 0x1a6e476869a90b3)) (q (w 0x24224e2c8ed1bb9 0x23b4332490991da 0x11fe476847e8ccb 0x166a13fc8ed04fd) (w 0x23b40e1459b91da 0x265647689948387 0x27824b1c8ed12c5 0x23b421449d591da)))))) (q (q (q (q (q (w 0x270e47689c28853 0x27a23eec8ed0fb9 0x23b405449e191da 0x23b64768cee8153) (w 0x36c24f1c60111d1 0x269c499879108e6 0x1ee41b149e99246 0xa409849f99042)) (q (w 0x21e2014c1a105b6 0x1f3a0d0c8d70c02 0x6dc42d47cf8afe 0x10cc2b648798052) (w 0x2b544a680fd13ce 0x5c424240fd8a7e 0x2d2a0a2c143028a 0x150434b4485885e))) (q (q (w 0x6dc003447d88fa 0x6dc3e784cc836f 0x257c1b045418ffe 0x56c15680bb029e) (w 0x149c3fa818b143a 0x1d1c4248349116a 0x49c08f811109ea 0x1504132807f0246)) (q (w 0x185c190833d0682 0x241c472418b900a 0x57c47042ad9002 0x10e425344f58466) (w 0x15062cc8623071a 0x142a30bc52b0ae1 0x199a12dc44f04b6 0x10c12b43df87be)))) (q (q (q (w 0x1f4439c82a11b3a 0x95e0d0899f0e16 0x20823e7c6cb0999 0x5943fe87d902b2) (w 0x1dde3bb88fe82cb 0xe341cf868910f9 0x249c02c87ee873f 0x1f6641c815d02b2)) (q (w 0x16bc2cc83af0c95 0xa601481b68b5f 0x191a0dbc05d0d45 0x104447a47f58b52) (w 0x5e60bc835e8fff 0xd7e0038627192d 0xa842c581ad0d79 0x20160d080d116f2))) (q (q (w 0x270c33284e10e85 0x68443244e182e2 0x1ade0d086b68ccb 0x1af2000c1a10001) (w 0x68435f46bd8342 0x21260d08c028d7f 0xdf2396c1a10e59 0x684398437d8342)) (q (w 0x21960d08a0a8e63 0x1aca399c1a10e65 0x68436c46b38342 0x20660d088188db3) (w 0x1c522b1c1a10ac5 0x68436247158342 0x235e0d08d6e8d8b 0x3762483c1a11b5d))))) (q (q (q (q (w 0x6846de495f8342 0x1ebe0d087ae9387 0xc2a41ec1a11079 0x68438c430b8342) (w 0x108e0d084228e33 0x2dd24b7c1a112dd 0x6841da49e78342 0x71e0d081c6876b)) (q (w 0x932215c1a10855 0x68410d424d8342 0x6860d085148437 0x13320c5c18b1199) (w 0x44432645159346 0x90e12184cc9347 0xd2334c28b0cd1 0x3ec61840098012))) (q (q (w 0x3ee15a8364806b 0xea61d4842d0829 0x219220ac4590a15 0x1cf405449fb8d66) (w 0x2ecc09089dc93fb 0x27fe22c86ab00a6 0x8b44ee803307f9 0x58421a81210fde)) (q (w 0x2bcc09e84d1124e 0x11644ff86ab1316 0x1f6440a883902ae 0x21c433c8e2287fb) (w 0x19c0468241047e 0x58c3f788d50066 0x20e40ab892702c2 0x9062688acc847f)))) (q (q (q (w 0x27741c180f5047e 0x1f6440a834d02ae 0x51c43f8908847f 0x15ec34243838166) (w 0xe0c00d8b170bf2 0x58c3f788d500ce 0x134426b892702c2 0x117457984a501ea)) (q (w 0x20e40ab823f0707 0xff43ec8815069a 0x20e40ab8382847f 0xd363ec8815069a) (w 0x1fbc03bc0770999 0x9c268892702c2 0xff411f834d13ba 0x8fe41c87d9102a))) (q (q (w 0x55c3ec82411029 0x58c32f88d48483 0x5843f7815d102a 0x9061208839124e) (w 0x23540b189d5124d 0x205409e88390cbe 0x128a1a6c2410fb2 0xf141dc871f08ce)) (q (w 0x258c29587430a72 0x58446a892704a2 0x4f41a687ef02be 0x8fc12087d9102a) (w 0x133211fc83902ae 0x6ec26641f783ee 0x90669b84cc8377 0x27e1d683f1013d))))))) (q (q (q (q (q (q (w 0xb0431786190539 0xc1c024830884a3 0x1df414b864c8093 0x23d41628800852f) (w 0xd3635986b8860f 0xe0e1a583471cb9 0xee64548163103d 0xf1641c816311a9)) (q (w 0xff60328353028d 0x43e17a8483021d 0x1cda22ec96b0ac1 0x26fc3cc44f789ee) (w 0x9f41b0453994f2 0x5aa163c645058e 0x7ca11bc237046a 0x57441b462f849e))) (q (q (w 0x15441e146459026 0x197e0ae88248787 0x197a38fc7cb0999 0x1a942a2465f912e) (w 0xdaa352c24f0f56 0x36ac2664737850a 0x1f6621c84ec8f97 0xf0c19c81670ff5)) (q (w 0xe0a0b3c5510cbe 0x26141b784cf0bd2 0xb142dc43c3856a 0x15fc4e08132858b) (w 0x151412287be8267 0x1f5c1b9857f1382 0xce41a782391946 0x16a421f43838706)))) (q (q (q (w 0x105c4f281c30fce 0x1fb4201895b00d2 0x8e472e82eb0512 0xe0c1b8836f044e) (w 0x21cc0ac80c10786 0x10a40ab885100fe 0x1bd21c1c05912e2 0x27940e1853f08ba)) (q (w 0x2fc4144840300d2 0xdbc11c82b519ce 0x1a6214885106e2 0x3be2a180ef1381) (w 0x15ac25685b9086d 0x54c15a80ef13ca 0x207c11c8ca306e6 0x1a419c89d319ca))) (q (q (w 0x55c02c84290706 0x25c403f887306aa 0x3a62034c16713c6 0x1332077c36b1cc6) (w 0x1c144f2406980d2 0x14ac2b784290e86 0x1a40a9c4d10ad6 0x21fc034416782ae)) (q (w 0x26e44f941c382ae 0x24c4f0867900ce 0x3fc0798be1011a 0x2361b586e3016e) (w 0x24e05983fd0019 0x17c07a83970109 0x1d4c254814300ce 0x2dc08180f3004e))))) (q (q (q (q (w 0xba404986e3011a 0x24e1a78dab06d6 0x50c174806510e1 0xd2c438428986d6) (w 0x35c11f4383868e 0x23211fc75300a6 0x21c411f80650146 0xe0c1b5828905d2)) (q (w 0x55c03481c30126 0x28c029808c8127 0x14e0328143025a 0x39ac1b582e910aa) (w 0x24741a58052811b 0x23428b80ef05d2 0x55c03481670126 0x9a029c5110386))) (q (q (w 0x51c5f080278206 0x24744ef80650066 0x65c0138146811b 0x17fc042402780ca) (w 0x3fc04a84270f82 0x21615a8147016e 0x41c05d88bf105d 0x19c0448135027a)) (q (w 0x19e442280a9010a 0xad403f80271a4a 0x4841b582e905e6 0x25d40474027824a) (w 0x21603482e910b6 0x9c042887b032d 0x484092808d0aaa 0x70c03f887302ce)))) (q (q (q (w 0xdac17480530a22 0x1f02013c06902ae 0x3d425485550736 0x2cc0798679123a) (w 0x19402f80b70206 0x9c0a18dfd00ce 0xdac15a82f305d2 0x70c0ab806902ce)) (q (w 0x150c68340278a22 0x15541b982b505e6 0xe0c692891d0152 0x9c1a783470696) (w 0x1a403f815700a6 0x1332013c1c302ce 0x2cf46b9405382f2 0x7cc3de81490e16))) (q (q (w 0x93c0298d07098a 0xe0c69288450152 0xd3c1a3834b19ca 0x1fc43980690642) (w 0x1f2c01381c302ae 0x3924034405382ae 0x1f6431783ba80bf 0xdcc69282f31a0e)) (q (w 0x13e41c188450236 0xd2c67289091cd6 0x17c190834f068e 0x21cc0ab802700a6) (w 0x30fc0e1806900fe 0x1332013c28502ae 0x135c6bf405393c6 0x19e2f6806880bf)))))) (q (q (q (q (q (w 0x36c33c8037000d 0x55c3f280d4806f 0x35c004800e810b 0x260b3802700d2) (w 0xd2c17783e119c9 0x9c04280688113 0x32042c00902ce 0x51c027800f0e0e)) (q (w 0x21417780890282 0x59c013806902ae 0x1c1c01b404f80ce 0x19c0348157009e) (w 0x484007404f899a 0x36c01c408d824a 0x8444f0403989aa 0x128c22d8371001e))) (q (q (w 0xf240838089077e 0x135401c8009011a 0x1a40ab84350a66 0x13c0338167004e) (w 0x13541df84a88073 0xbbc04284cc8113 0x9c0348089007e 0x8dc266403f8012)) (q (w 0x6c2a188f6810b 0x135411184cb112e 0x41c15a82f3095a 0x55c004803f020a) (w 0x13c0b3802700d2 0x17cc26640098072 0xdc400480670073 0x19c00480370696)))) (q (q (q (w 0x3a004c06902ae 0x20e2003c0070016 0x3e49387ef02c2 0x43425480210795) (w 0xde1ee84468043 0x1c1a5808506d5 0x24059806702ae 0xfe0b3802700d2)) (q (w 0xfc03481570d15 0x13e21a853c807f 0xbbc00387070999 0x1a400480b3007e) (w 0x260b3802700ce 0x9e0c8818f0fe1 0x22c201fc2d1123d 0x8ec26640678772))) (q (q (w 0x2161e2892680d3 0x2702044caf301e9 0x1c6a046c7ab06b2 0x2a049c00900b2) (w 0xf8a04ac35306a2 0x119a004c0090126 0x225c0044093815e 0x2de3c588d28013)) (q (w 0x1cca06ac89707c5 0x8bc26640db8d82 0x3ce43a864e81df 0x1a1a07fc54b0999) (w 0x80c32a41038bd6 0x183430781930aae 0x18f461b85630e62 0x1ca4340860c820f))))) (q (q (q (q (w 0xaec3258107083a 0x281c3c387a70586 0x12d42c785650f8a 0x4b64408d7a820f) (w 0x3aa09ac5510819 0xd1c09640238046 0x1cda096c1350696 0x55c0328d7b05d2)) (q (w 0x19609a812d0a92 0x21b2011c02309b5 0x22c41983a9073e 0x228c01181050066) (w 0x422011c3f900fe 0x398c03f87dd01d6 0x10b401188f08117 0x154c0a3808b095a))) (q (q (w 0x398c1b58d7b016a 0x4b42a4800902ae 0x35ea011c065026a 0x152401182e9113e) (w 0x35ea011c135025a 0x22e2a482e913b2 0x28414889d70c21 0xf240848d7b095a)) (q (w 0x244c068808b1cc6 0x48405680a71066 0x8c05980a30aa6 0x1544096854900ca) (w 0x228c004887d02ae 0x20ca011c13500fe 0x8e011880f02ba 0x8c3f481611065)))) (q (q (q (w 0x19644b88f08047 0x22e3268bcf09d9 0x99a050c2c30c9d 0x241c4b78499075a) (w 0x8e41b540a38a3e 0x5c36f40ad85de 0x93c15040b3802a 0x41642884cc816b)) (q (w 0x1332084c1f10999 0xad4499412d8836 0x50619389ae826b 0x245a0a1c24508c5) (w 0x19144924147861a 0x1d34128849682c3 0x22120b3c96b0d86 0x27a0c8c9550342))) (q (q (w 0x120434188eb109a 0x19342838043002e 0x27e1e0874f092e 0x12620d0c4551301) (w 0xf043a788e9013e 0x70e00b89e6813f 0x239a0f8c09f1049 0x212c40a41f393ae)) (q (w 0x6c435e86f08407 0x8464b9890a8363 0x35cc111c3570b41 0x1d340b38146845f) (w 0x2d606880b4828f 0x920b3c4b511e9 0x1a0a012c631048a 0x23440f84237883a))))))))) (q (q (q (q (q (q (q (q (w 0x122c11185a283e3 0x163c38985650e3a 0x229c27388bc8447 0x34003423b9232) (w 0x8fe3e88894800f 0x2292128c4b50f5d 0x99e450889d0f5e 0x2484142c32713d1)) (q (w 0xa2642b891b124e 0x1e42083c5a9020d 0x248c47d4291844e 0xb0e23483b48577) (w 0xd8c1b082331115 0xba614f88f485a3 0x24d200cc6ed0031 0x16443e42ef8b06))) (q (q (w 0xd1e4a687d6861b 0xc940e481eb0e31 0x101c4a984dd019a 0x24043e380550a72) (w 0x1cec47a88f1112a 0x2304475884d115a 0x23da1a5c55f0e16 0x22b447a88950f52)) (q (w 0xc944c343519182 0x1acc35e822906f6 0xb7c6a8830c8453 0x1402186c94d0ff6) (w 0x1f6a1a9c2330842 0x1d943f64359929a 0x8c400c40b7816e 0x235a1b5c3250646)))) (q (q (q (w 0xdac3cc437b8496 0x193408883aa86d7 0x14ec3698ae08707 0x49417d43978a52) (w 0x15b42b589ad0e06 0xb0410c439b8a56 0x138443b8164873f 0x27dc2d343a982ae)) (q (w 0x239a1e1c4cd0773 0x14d4286434b8696 0x374c26643c58222 0x2ec411803c8793) (w 0x1b1c4b488a5099a 0x21340c843cb8782 0x21f436e84b511ce 0xf2c1e185610f2e))) (q (q (w 0xae41a5849d0526 0x21221a5c053112e 0x23bc177897b0c6a 0x104425a83f1083a) (w 0x13341dc887d05d2 0x1e9c3b1867f11ea 0xd2c277849d0aca 0x1942ba85408697)) (q (w 0xde443e80bb095a 0x93c16089f5053a 0x23d447785a9112a 0x1dd4361834b115a) (w 0x127415c85610f2e 0x101c160836a8697 0x24a442f88a1049e 0x158436185650e3a))))) (q (q (q (q (w 0xd2e44b834a86d7 0x14a1e1c2271261 0x71c327434b8696 0x1e9c3da84bd0982) (w 0x18cc2b287270f0e 0x22ec45e88b70b52 0x21f21e5c8b31086 0x195c1dc86090ffe)) (q (w 0x159424587b5099a 0x86431983270bf2 0xd2c24e83cb012e 0x20fc26081c68773) (w 0x14741608727113a 0x24cc1b587870f6a 0x18cc1938565079a 0xf2c04b82190772))) (q (q (w 0x21f204bc34b093a 0x201c12281c79a26 0xb24166883511ae 0x1b24118846f056a) (w 0x1dac499889b0f4e 0x25b42b2855f0916 0x1c9c2d483270aba 0x249448f89270c66)) (q (w 0x25c45888571236 0x25e1a5849d0b82 0xee60f485e10b8d 0x12b43f58bf31339) (w 0xcc06c802e879b 0xb3447b881500f2 0x253c2d383cd0c8e 0x12b4253403399f6)))) (q (q (q (w 0xde403180bb0872 0x93c16085450c46 0x6a41c68033114e 0xd4c4de8b5b0fde) (w 0x253c4a4857519f6 0x1dd42b287a71286 0x241a019c5610f2e 0x18e49f85db01ce)) (q (w 0x21ac4a089471516 0x15943da8787126a 0x264c431842a80f3 0x1e4319872b0cae) (w 0xc9c24585a3039a 0x159438e87b50066 0x25c1a5849d0796 0x303c23580da8067))) (q (q (w 0x1cac2d7832b039a 0x1dd43bd89330ed6 0x1bac38e87a70f6a 0x15843b883270916) (w 0x247c49386330aca 0x22c442b891b124a 0x25c01982091242 0x245a019c49d0696)) (q (w 0xc2c088811b05f2 0x187c21c82530496 0x1e5c43589350dd6 0x8142e340798ac2) (w 0x11c35e409783d2 0x19340a8894b0026 0x3734129830105fe 0xc9436081930f46)))))) (q (q (q (q (q (w 0x1e5c1e086c70646 0xf1448b40db8ac2 0xc2c58783a3079e 0xb1c129861908e6) (w 0x25343d188131b9a 0x8cc13d87ed0ce2 0x73c06d879100f2 0x1c744a7886b126a)) (q (w 0x1dd41e087570aca 0x1e62ba85610f2e 0x24cc470823101b5 0xae44a3857500f2) (w 0x250445d87710ef6 0xcc24e893510d6 0x1fbc25689d480f3 0x184c10383f28497))) (q (q (w 0xb2416583571036 0x236c3eb42078b52 0x81c2dc84f5095a 0x22cc01985650f0e) (w 0x127445b80791086 0x8cc1a342c78b82 0xbfe49987910dca 0xd5c40d85df1abd)) (q (w 0x1e1c16082c90596 0xbfc42188b30aca 0x22bc18681ae8617 0x1f5c3708aed0dde) (w 0x8ac11886310c6e 0xc2c47088c709ea 0xfac4de8559003a 0xbfc19082c71172)))) (q (q (q (w 0xcc4598843116e 0x1d3c2b287a700f2 0x12742b087750782 0x2d6c00e8cfc835f) (w 0x138447742c78dc2 0xbfc2d4861285ff 0xd5c4b88991082e 0xc2e2b28787059a)) (q (w 0x1f9c186c17508fd 0x159c4c186988657 0x16e46f184ad0c62 0x14fc27a832b0b52) (w 0xc842b287a70f0e 0x12b42dc430b8616 0x26f404b82c68657 0x20243f9880d0aea))) (q (q (w 0x260c3a84097901e 0x26442b582ff0b52 0xb2c04b853f02e2 0x1e443cc82c9059a) (w 0x6bc15c830b1266 0x1e1c38e80790066 0x1dec2b087750aca 0x92a04bc49d0ee2)) (q (w 0x1e1c103849309ea 0x21bc49c89430aca 0x1d943f741af8b82 0xb341198207902a) (w 0xcc0d789330f22 0xce04b849d00f2 0x24e416082cb1abd 0xc94191801d10de))))) (q (q (q (q (w 0x177430641af917a 0xebc399424b87ce 0x124c6f1867108e2 0x1e9c19181af11c2) (w 0x21bc49c88bd0aca 0x25242ba8b5b137a 0x6be2b087751286 0xb24165822b1abd)) (q (w 0x6bc49987910f32 0x26f45ad801d0496 0x33ec01989490aea 0x25c4a1893910de) (w 0x1c743c387750ef6 0x12742b285610ee2 0x260c2b3401d80f2 0x191c31884ad0d1e))) (q (q (w 0x1c8c4b58a431bc6 0xce2d483610e42 0x1ccc2d5825d0b31 0x248c49f8c0f0c72) (w 0x251c2ed8575134e 0x26343bf81cd0572 0x1e2424589331486 0x21ac4a088bb064e)) (q (w 0x6a452e4079926a 0xe3421c8a2d0d6a 0x21f406e8bf3094a 0x178c2f281930cca) (w 0xad43b986e50596 0x1e5c327855d0e56 0x12b438e87a70eea 0x1c9c2b285610b52)))) (q (q (q (w 0x18cc4598843116e 0x91433281c6812f 0x181c0c988350c96 0x8142c2832710be) (w 0x91446b81c6835f 0x25ec41a895908de 0x1e9c43981af0b52 0x157c36485610eea)) (q (w 0xb2416082b5039a 0x1dac1fa85851266 0xc9c2b287b50cae 0x176c24580790c66) (w 0x1ed4166865712e2 0xc9c31985651266 0x7424e8079012e 0xc0405c401d93d6))) (q (q (w 0x18cc2a686570a22 0x258434940798222 0x1cea04bc3210d2a 0x2b545c040b9912e) (w 0x253402c8175085e 0x116433141af8a7e 0x13344a28266838f 0x2124239855b056a)) (q (w 0x142c21c8217075a 0x14441f880bb01a2 0x104414f82ef0756 0x13bc0e3887d096a) (w 0x1d3c2b287a70ec6 0x2e408882190782 0x25c20e3c49d003a 0x240c02989ad02e2))))))) (q (q (q (q (q (q (w 0x10e400e845910fa 0xf043a781110cc6 0x71e05c8219038e 0x5b433d805101e1) (w 0x199c06b803d13ba 0x1fbc22c84150d56 0x12b43f5899d1082 0x250c2a887af06a6)) (q (w 0x15a407a40519272 0x20540b888f707b2 0x10e422a887d1206 0x14ac285850d082a) (w 0x1d3c0e38051124e 0x2e410c85650782 0x146088801d093a 0x2f2a06bc0e10b4d))) (q (q (w 0x36440040e187f6 0x133415a82cd128a 0x1b043d1864281e3 0x20344a687e682db) (w 0x1b411441c7923e 0x23841e185fc80db 0x6f464182b5048a 0xca0dec5a7128a)) (q (w 0x23bc4748097033e 0x2ec0a8806b037a 0x19343c387a70d8e 0x6c26685650782) (w 0x14444c8219093a 0xad40164033803a 0x12d417489450a22 0xd62016c5650ec6)))) (q (q (q (w 0x23ac42682ad00da 0xb6266802d11d2 0x2ec06780c902a2 0xf04326871d0d8e) (w 0x864019887d0aca 0x23ba019c0511132 0x6c4398799012e 0x15943d387870e3a)) (q (w 0x6f63e88872812f 0xf04363809710fa 0x86400e849d0066 0xda2019c89700a2) (w 0xcc0f64097929a 0x91456b877c8067 0x15ec1f289a11912 0x14b402d81c50572))) (q (q (w 0x2ec355845915e6 0x23d202dc8970c9a 0x2ec2b2871d005a 0xf0436381510026) (w 0x193402d887d0192 0x127444c81ed112e 0xb60198051003a 0x34443e832b1315)) (q (w 0x22ec45b88910ee6 0x16e05d801d093a 0x8b404483db0af5 0x14d407484590152) (w 0x344060887d1026 0x222074c0bb114a 0xc841ed85d108fa 0x2bcc3cc857b0a5a))))) (q (q (q (q (w 0x116443980a91316 0x226c4a687d48113 0x227441f825100da 0x3143e887e10192) (w 0x16c074808910fa 0x159438e801d0066 0x1b1c0a880130176 0x1274016864d0782)) (q (w 0x13c09e405b80a2 0x2a44c58af30af6 0x30443e881508b2 0x2ec02d88a701a2) (w 0x7424e802d0c9a 0x24ca016c03300a2 0xc9c05c8033833e 0x22a027c02d1132))) (q (q (w 0x14628b884b095a 0x159438e889706a1 0x13c016867f00b7 0x23a407885a6809f) (w 0x86444b83271266 0x161c2c2865680db 0x15c408082248113 0x11544cb87db085e)) (q (w 0x200429581710a16 0x864166806d112e 0x4442458933044e 0xc9c027801d093a) (w 0x1bea036c02d1132 0xb2404c81ff0112 0x1df405e81cd0f6a 0x122c2b289330c9a)))) (q (q (q (w 0x1b419382930432 0x1b6016801d1132 0x2a42bd83df1159 0x1b400e804f093a) (w 0x6ac35d408b8222 0x1514361832f013a 0x21f406885611266 0x22cc00e802d0116)) (q (w 0x127445b88bb1086 0x22e03687731122 0x14cc116409d8c9a 0x262c3fd813d07b6) (w 0x15ec04e80bb0182 0x13c00e849d0152 0x193200ec06d1122 0x22c00e887d01a2))) (q (q (w 0x229200ec06d1122 0x741938933073e 0x21ca027c02d00da 0x159438e804f0f52) (w 0x76016806d003a 0x27aa016c70d12bd 0x33c0aa401d803a 0x148c3ac86b30166)) (q (w 0x1c3425f843d04a6 0x17e4490820905ae 0x1e5c44383ed07c6 0x158444186c70eae) (w 0x22c424e803f0782 0x11040b188570122 0x84400e800910fa 0x13e00e81630826)))))) (q (q (q (q (q (w 0x1b61c387651b51 0x16a42ae8c2d06f5 0x2a1447b86b50a32 0x21344a684411106) (w 0x1c6c45688e711de 0x21f439d88f5054a 0x15943d3871d009e 0x7400485610f2e)) (q (w 0x23a2027c897093a 0x15dc5b5408b82c6 0x21943b680450d66 0x12e4332848d02aa) (w 0x12e4354409d891e 0x148c3ad872f0e5a 0x148c1be875c81d3 0x4061f8860c81e3))) (q (q (w 0x11ac074813d8bba 0x1e9c3c384ff067e 0x3a61e087570aca 0x5543a080151459) (w 0x55624784b9091a 0x5544bd86310c41 0x55648d88570872 0x67e25c84b101e1)) (q (w 0x85c239838f01e1 0x554276819f12f6 0x248407483d107a6 0x246c43e85f90af6) (w 0x1b1c2b287a702c6 0x15843ba83c10e9e 0xfc04885a90012 0x206a074c01d093a)))) (q (q (q (w 0x25ec2dc868106ba 0x274211869c81e3 0x110c28d80f10972 0x21f427f833f08d6) (w 0x1e1c0b1815f0012 0x1d5c36385650f4e 0x16a42b087750782 0x269c2fc840c813b)) (q (w 0x108c34e837682ab 0x146c28c80f10972 0x2f404e804d02aa 0x22c2d480e9064e) (w 0x21f42b287870f4e 0x104c027815f0012 0x244458849d007e 0x58c108891b10ae))) (q (q (w 0x18fc079404d803a 0x57c05b404f8592 0x16e41ae8612813b 0x16342b684ad082e) (w 0x2f62d481570a7e 0x3a638d87650559 0x13405c83c10d8e 0x13644b801d0012)) (q (w 0x22e44b808b0039 0x1e1c05b80bd038d 0x56c0af82070aca 0x22c24e801d02c6) (w 0x22c04e801c816f 0x74036808a813b 0x12c440c40b9893a 0x1c9c2ae82c90972))))) (q (q (q (q (w 0x213461685a91bc6 0x21f431980b9115a 0x242b287a70e3a 0x27604e80b7003a) (w 0x125c21784ad0c2d 0x524285843908aa 0x2443e81570222 0x274074871b0a56)) (q (w 0x241e0874f0d8e 0xea4026801d0116 0x13400e808b0a56 0x1f6a00ec8971182) (w 0x15943c386130466 0xaf41188364809b 0x8c40e788e08117 0xcc2ba877501b6))) (q (q (w 0x2134478856100a2 0x46c32e88ef11d6 0x36a04ec01d115a 0xae404e40b78aea) (w 0xe3c243409d893a 0x1afc399896f11de 0x144c02380130192 0x1b5c3e380550f3e)) (q (w 0xa0c456811b0f3a 0x1d3c3ab87970dba 0x21f422083c10ac2 0x276473849d013a) (w 0x2e6081838b050d 0xb940d9849f0561 0x2f61438761120a 0x259c2a38273083d)))) (q (q (q (w 0x1c944cf86c90b46 0x1c043de82310456 0x1eec1938e331516 0x32647888eb11ee) (w 0x32405ec0bd0999 0x15ec0df82930036 0x1ddc14340c9915a 0x1e7428888f701d3)) (q (w 0x22b4064887d027e 0x7424e82b90af6 0x27647488e7013a 0xc8c19280450699) (w 0x22c53c8953018e 0x4c475884d112a 0x1c743e380550236 0x239c2af86c90aca))) (q (q (w 0x23da02ac09d115a 0x6c05c80c980a2 0x23443e340b98236 0x239c45680b910fa) (w 0x15604e801d00aa 0x23c404580b714f1 0x23bc475884d112a 0x46c11f887d00a2)) (q (w 0x1b1c2b2871d0cba 0x239c2af86c90782 0x27424e801d115a 0x3a411d40b780aa) (w 0x1e741e085110d8e 0x32205cc87d027e 0x46c2bd801b11fa 0x22b42bd80b9115a)))))))) (q (q (q (q (q (q (q (w 0x7402a80b711ce 0x156474809d093a 0x257434a85ef1b01 0xde0928036813b) (w 0xaba05bc2e5017d 0x188c1228301026a 0x54405d8a930872 0x1e5c1e086c70a0e)) (q (w 0x18405240b98ac2 0x198c25d8535012a 0x169204acd810222 0x1194712853500c2) (w 0x149c04a80330642 0x22b433a826f1b02 0x27dc427801d016e 0x44c4f340618b12))) (q (q (w 0x23dc19389970066 0x15d405c80b300c2 0x213c02085fb11e2 0x213445688ef13ee) (w 0x10602a84cd0b12 0x19d433184e504dd 0x16ac20e83b680c3 0x241c018896f071e)) (q (w 0x265c10582310a3e 0x23cc03088f70916 0x1c5440086cd05ce 0x33c06181111386) (w 0x23bc28381510176 0x158442688ad11d6 0x9da018c3c10d8e 0x27c3cd8439095e)))) (q (q (q (w 0x4440a589c30cc6 0x15843cb884d115a 0x27437340618cfe 0xcc19084650a6a) (w 0x23c42ba80b300c2 0x22b4477865d0bf6 0x10443e8031016e 0x25600e8055093a)) (q (w 0x279c05180b303dd 0x8ac08b81130296 0x122c4cb820b0066 0xc404a88f7064e) (w 0x1d8c42688eb00aa 0x1d3c45688ef0aca 0x742af86c90782 0x133424e804110fa))) (q (q (w 0xce0dc89048063 0x15ec4d0850919d1 0x142c35584350bf6 0x26ec184404188b2) (w 0x142c12286310222 0x19da04ac3bb0c42 0x27622c862d0816 0x10608880410999)) (q (w 0x144433087110611 0xeec04a8631048a 0x11642bd8e330ff2 0x10415c809d11ee) (w 0x7404e88f7064e 0xb8c2e94041915a 0xdfc27482e5006e 0x14d41438bcb0ec2))))) (q (q (q (q (w 0xcc2fd845f0af6 0x7426686750c5a 0xde15c88f08067 0x10401988f7050a) (w 0xc447588ad109a 0x7402a865d093a 0x88c4a4403191d2 0x24ac4004033925a)) (q (w 0x175415a82f51266 0x7e41c588891b02 0x1a3a020c53518ee 0x18c421c8bcb1912) (w 0x15d404ac61f0c46 0x23bc29a804111e2 0x1e5c44a88ad049e 0x15f401880550ac2))) (q (q (w 0x183a020c01d093a 0x2dcc4b7822f0bce 0x23bc47585750b2a 0x5415b86bf00c2) (w 0x10c08981830396 0x1ce43e880b512ae 0x7c4456889501a2 0x1b0c364804110fa)) (q (w 0x15842af87870d8e 0x197424e85650782 0x1060188055003a 0x624431878f10dd) (w 0x22c0314043830a 0x23dc111820b0916 0x23bc47588ad109a 0x15943c3871d112a)))) (q (q (q (w 0x1060188041093a 0x1560e581830361 0x1f5a030c1771359 0x16dc473406390b2) (w 0x2ff47328e6a813b 0x201a04fc9670fbe 0x12b426b86b10406 0x29625a83828147)) (q (w 0x35cc08980550541 0x53447a4055849e 0x2de26b8c588167 0x8f411a829b000d) (w 0x1e0ab83730472 0x2fe6b980b9856a 0x30e2b68ad50865 0x1fec30285ed1229))) (q (q (w 0x2482064c15702b2 0x14d415340238046 0x33c6cb850c819f 0x1fc43940e98a6a) (w 0x9f42d6834c81e3 0x188c30f85410136 0x15843cb87750612 0x3ce05d855f0d92)) (q (w 0x5e426b8021138d 0x1e44a0810385e6 0x250c40685db02de 0x1e5c2b287b5093a) (w 0x112203cc87d0ac2 0x496311861f08da 0x1c543a480790aea 0x2ec06880cd0182)))))) (q (q (q (q (q (w 0x44c08d85610f2e 0x26d203cc043049e 0x187c2c585df03d2 0x5435e80550aea) (w 0x1e42838d730542 0x15843cb86c30086 0x1e61278113022e 0x5bc30a8c0118a5)) (q (w 0x4d624e880d1282 0x144434684190db1 0x17242c083cf0a1a 0x1dec2b287b50f1e) (w 0x248a09fc5db0b1e 0xc1418181e9100a 0x45c2b086c3027e 0xeac25980a50226))) (q (q (w 0x10c043811101a2 0x12dc09a89e300ca 0x34405283ab095a 0x1fc03c80a910fa) (w 0x13344f180650af6 0x1e6088849d01e2 0x1a3418189650b91 0x1ed439f890706ea)) (q (w 0x24342c7877b0aca 0x28b472940878bb6 0x141c0378017013e 0x21c38a80cd035a) (w 0x39a442985db01ce 0x46c08b807912fa 0x1e1c26689e300ca 0x1dd41e086c70aca)))) (q (q (q (w 0x1be24e80f10ac2 0x1e64a08811016d 0x1e431985b50141 0xca40b786b9015a) (w 0x21f44948943101a 0x1d1409285750642 0x6140f586b30002 0x1eac12789530402)) (q (w 0x1e9c03f84ef0152 0x21f42b087970aca 0x2444028894280f3 0x16c437f8480810f) (w 0x3cc35c84ad0146 0x187c4af858704fa 0x254c2ba820103d6 0x1e5c3ba87ab049e))) (q (q (w 0x193406080cd0ac2 0x241c27d8070813f 0x1c635b86bf0da2 0x1c402380450b91) (w 0x176c02880e7121a 0x1dec2b287870ec6 0xf0436381510b1e 0x5e40108c5880e3)) (q (w 0x2ec03f80a305e6 0x112c01688648043 0x253c3d784c1097a 0x20543cf816f0042) (w 0x27c03889191272 0x278c032807f0086 0xf0436387d10eae 0x193406080cd018e))))) (q (q (q (q (w 0x3340608079010e 0x193443e80bb018e 0x1942bd806f0fa2 0xf0436384cd13c6) (w 0x66a010c49d01e2 0x1e4c1ca87c90e0e 0x26243188ccf0bea 0x2ff4286869307f6)) (q (w 0x14d406783050872 0x1fc0748663069e 0x1dec2b287870af6 0xb6088849d0b1e) (w 0x93c2ba86cf0c45 0x4f2037c5610f2e 0x11342908c0f0b26 0x279c3a4875f09f6))) (q (q (w 0x15943c387630e2a 0x163c3bd83c10e9e 0x1e608d8113022e 0xa842cf8143121d) (w 0x1dd436181ad0726 0x614074409f8ac2 0x27c25780788143 0x21f406887390756)) (q (w 0x1b1c03f806f0152 0x444050867f0782 0x15ec016858f0ef6 0x15d4143406f893a) (w 0x378c46c8917181e 0x18c42ec82b501ce 0x12b434986950f26 0x13ec1b3851108de)))) (q (q (q (w 0xd3c5fe87df0842 0x1d8c08d806f12fa 0x1dec2b287a70f0e 0x1be33f849d0b1e) (w 0x1c1c0b786051b25 0x27e40680798bda 0x257c13e87170665 0x8040c281eb0c3e)) (q (w 0x1eac12789530aea 0x28632685610f2e 0x1c1c0b786051b01 0x2842b986011002) (w 0x1bc32680c1013e 0xd5407880210cfe 0x13344f18065093a 0x1be03c80808043))) (q (q (w 0x1e624e8021099a 0x2443e80d1017d 0x1e3a040c07f10e6 0x2de46ce83050b2e) (w 0x24439887d0172 0xca4320409f80fe 0x12d43d08659134e 0x1a2439a8555095e)) (q (w 0x21f4068809f089a 0x46c1e0874f10e6 0x158436180810226 0x3a040c07f0012) (w 0x194040815d0d22 0x1e401084cd13c6 0x12740168910801f 0xfbc1ea402d8236))))))) (q (q (q (q (w 0x11342cb85c70b96 0x6b438a873f0e92 0x35cc0c38305005a 0x1c15a8b791b3a) (w 0x46c08b8113001e 0x34426689e300ca 0xf043a7887310fa 0x163c3bd85610d86)) (q (w 0x3e03f80210012 0x35e2016c0d10d49 0xbcc17882eb04e2 0x1efc03cc00706aa) (w 0x1c15a8b79048a 0x1fc439800910fa 0x1584361857b02ba 0x21cc007802d13c6))) (q (q (w 0x55c004887d00fe 0x20624e84cd0042 0x27b40b086051a0d 0x28040038079056a) (w 0x1bc01680810ae6 0x21f4439815d001e 0x278c01081570012 0x17ec24e807f099a)) (q (w 0x3e2608236800f 0x21f2003c0070999 0x22b2010c009020e 0x1e2668601000e) (w 0x5f4037c15310f9 0x20600380d105be 0x23d418380b30fe9 0x3243eb409f91de)))) (w 0x2404f887c8143 0x28e2b287a7013f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,123158255845407),(4,1761313),(5,98967590600843),(6,98967590600851),(7,66526963638304),(12,51509653890049997393332488773183012898),(13,995415378846400626),(14,136352328269855),(15,1121499123834839191),(16,309521583627868103734225813537),(17,128657893703713),(18,74055340563570306096980055),(19,76171477031510404481728626),(20,1121499123834781831),(21,1103501769634365555),(22,477893216440084353838112563226),(24,554659404363948011002140033055),(25,623992506203507668607664840736),(26,8154442781860782784658),(27,1687658),(28,106114953126023),(30,1117019163707097185),(31,1035951072483262497),(32,4543769840549461799902350890237983),(33,16913350691),(36,1414163272303001611),(37,70730646814484620961529886),(38,927820695055499329),(39,940948080690412007718107185205),(40,64984374927203939310100506),(41,1835104),(42,51509917566327511716459643920892116998),(44,15101255825),(45,9298276011422801903648),(46,130305953980587),(47,1139547609352282265),(48,123709756547226),(49,9187491960888834342928),(50,1917034),(51,1008911882129981473),(52,11879653521),(54,69521536527421554754330655),(55,1013416029769113686),(56,2431073890246747836517838835175131028788494342),(57,70730646814484620961644594),(58,981904029939548275),(59,9731956871),(60,75263897281646625569366040),(61,7708108006276379231926934898696224),(62,916146359718113035518802288690),(63,1581239),(64,869296986355130391),(65,117659959230615),(66,1135030264285593633),(67,5111736738432681950130636503375898),(68,208915598712892),(69,1441187618577784864),(70,34759015656392787813941270),(71,96768433111182),(72,1117015865776078881),(73,981901281160552563),(74,916152102263339167538985320498),(75,76473708689101336727396409),(78,106393515834313753963986976),(79,113648177664776876553855009),(80,58337533773410381152395295),(81,9150621001734131474465),(82,66193153172863779785138198),(84,8338914727845095194738),(85,8338910223695779127410),(88,950359589014364275),(89,1117005967486820439),(90,93695994163116321102151711),(94,626472923849592661209603539058),(97,8302025738350708916368),(98,117659959230487),(106,15033958433),(107,8486470648441726771297),(109,11327975890574078690025982299762274319761003511839),(111,64986515114354248252702858),(112,9335151509913944686795),(114,76170960747855221330026544),(115,1657384043413250121),(119,842274847090614411),(122,14228750536),(123,12550856818),(124,12953395353),(125,1441253589946597408),(126,1139534413333528729),(127,842273196212314227),(128,1657384043480326221),(129,75263565240253307321262230),(130,12953428128),(132,12550774955),(133,4381532852081048213366829793575056),(135,75263159303789047847223432),(150,846779545558401138),(151,70726772624412777812230184),(152,1121499123901980838),(153,41875712461943049495532673795904430102),(160,4611978784842451255321),(162,606658629444603825720178917516),(163,8539508527287539113596986302324758),(167,1288047087694594070),(168,1288047087694594062),(178,105563317993505),(179,1117005963795832919),(180,76473708729631534552023155),(181,123158188392481),(182,511805285337479959051515517612377982173218),(189,123709823328401),(190,8301904116411758010391),(191,1013416031379906705),(192,75264118786712700137881800),(197,102816619511922),(198,94018043199622),(199,98416089710726),(200,164715775270654772721044123430213499748383),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(208,1121520566727778418),(209,1139534413333717165),(210,1135043459364593779),(211,37783396502000237560561704),(215,1139547060267810961),(219,626472621396740794924316057715),(221,12282290311),(222,10552357313124948500506),(223,9187496482082192269426),(224,123709823836313),(225,2619590790750765441034),(231,1612345298024603689),(232,9298212923639857995875),(233,139102583791803),(234,9187577553475373555912),(235,123158188458017),(236,869298094256513184),(237,136904298930380),(239,842266599142613106),(240,981902925864427635),(246,2064508),(249,8043708220888427716630),(250,76170960576705790703304764),(251,15772115115),(253,102816619323506),(254,864770297050693662),(261,4612122918173140279328),(262,7261360160768999016161786257309768),(265,76473708729631534216519795),(266,9150449851753614802974),(268,2031736),(269,34714767659307675242650105332763147167250766004258),(271,12282306727),(285,5801393134317497750423480742182943),(287,86445796980707317411733530),(288,1917155),(289,139100771369074),(294,52174227224088951577941800193437548550),(298,1139544861848338609),(299,71946777681972486200700469567958466566),(301,8486488680436583743642),(304,102816485367922),(306,102816619585650),(308,102816350888050),(309,1139544861982859464),(310,819754100241612915),(316,569518312461471699435135221875),(319,869298094189404320),(321,203417369329699),(322,2535598340524221206903788348391456),(323,1139547609688113266),(324,5111746643762880135263422631075872),(328,97311141625888),(331,18136064266755552825303066),(338,113262583808033),(340,227),(342,86446092236734624163946522),(345,9334894774494520754291),(348,235),(349,70729244645767184791339057),(353,170161124192868127677012247563640565563426),(354,544992185666691097),(359,139101174431920),(360,792356585627828941550120304672),(361,614054529363309102598229131288),(362,2434136759790973803798492227059736),(364,103370758153573153605607446),(366,869297543158382706),(367,83566574952471),(368,8744810645413869043827),(372,106394622638942783038742560),(374,1121498023584948377),(375,206724829847640),(379,8486475169637500330190),(380,1139534415481421978),(381,1053957225595887754),(390,1139539363686219921),(406,869297544232247449),(408,307039355139028688265558687778),(420,623996740100554288130782445682),(425,15200662105622258647057),(431,76471457997162163891142791),(432,1441187618913452064),(433,1441187618913386528),(434,1441187618644951072),(436,1116998272919207993),(437,569507428660697427955360948256),(444,4464548963384440586272),(452,9187514500331140194418),(453,136903762043084),(458,63779392602162),(459,9335106467319594090611),(460,96723363592976870385516574),(461,70730462468694955982585971),(463,136343804387383),(464,986391134678147211),(467,1121502422638174368),(468,1013430876330524705),(472,12550758539),(474,20771621588241142665477075745131331618),(476,13356005718149585920045),(477,124258908258418),(480,428),(483,102815814008966),(484,96768432914471),(491,37782879826512643830841361),(497,123159128309793),(514,1067473522573025395),(515,544971292731113504),(518,1053965470992777249),(519,8634112154473641828406),(521,1008926176184057889),(522,990912328974418034),(530,940945658153457411926331719760),(535,123709286916241),(541,616562451916671906465533198450),(547,120410080870554),(552,118211795902578),(553,1053963273782313099),(554,120410819158130),(556,120410953375858),(559,120410684416114),(560,569518312498392242719450267763),(563,981901281160478835),(564,20771621605574722358410737808524582946),(571,563003285842821152),(573,74961887327300491655905336),(577,136903761952921),(578,9187491979584224264337),(581,562985691509030944),(584,76171477238698530349047922),(586,12765664863547799822362),(587,1540279456911474710),(589,1540278906820018198),(590,231),(592,71031291772857637833588850),(609,6936818045462168944774),(611,1711436585663037532),(612,123709555343560),(614,174),(617,76473708774692820130160792),(622,11437499272096421175334),(624,15101190297),(632,76473708729631534216478835),(634,35737886253073),(635,111832242766699426004688923),(638,98968060395688),(642,30),(643,17594266599438),(647,8080637785666051260531),(650,846779544618713202),(663,7121253958802984001682),(664,136904298791057),(667,1135035763991093344),(674,30790016974870),(679,1121530463070650568),(685,66528238829624),(686,4612231017761222754369),(687,432),(688,420),(689,37783396502004084039286818),(690,413),(697,1139539361538678898),(700,1139539363686424690),(701,15705358563),(711,416),(717,123709756219537),(721,11806479192865622130720),(731,12987070831177367224352),(732,66527366414392),(734,128108541313192),(735,424),(737,124255217016946),(738,869297544567668850),(742,8634062628076712550547),(743,12618500788002036047954),(745,828762946549137542),(747,136904298856641),(758,12953493657),(760,436899197472727065),(762,130307833036972),(763,9298280537015010918515),(769,32040223802813787805122570),(770,869290946692645017),(773,5132029053672416166341365542256755),(781,134155586650226),(784,134155586912370),(786,134704335839346),(787,842273747646120104),(788,1117027411990839411),(789,842271545871089778),(790,139104933027954),(804,136905641074802),(806,17594266632214),(807,1693419988130267192),(808,869297544567799922),(809,14020660531782042222652),(810,1711436585126035516),(812,68727262240860),(813,1135043461982617780),(818,14942407690241203429452),(820,134704738541683),(821,9298280537014675341427),(822,1017933926604423282),(823,199018853261347),(824,15089887047994768236578),(826,1139547610358931637),(827,75264635318065312367788238),(834,9298276030116244635762),(837,106114214789273),(845,869297544366342297),(847,12953460905),(848,1116998272918429726),(849,9335169523761758765171),(851,8043753311868605218931),(853,986406526230118514),(854,124259646742642),(855,124259109585010),(858,13651153631026661179442),(866,2140020494574620327942),(867,3514655),(868,3547451),(869,1121502421832769696),(876,63140865398124028221031242144504447048),(877,986407080079966322),(884,136904298856608),(889,30225285546889652440727562),(891,1121530463070388391),(892,76171514150199426742018163),(894,120960977576075),(898,981902930294153331),(900,9003029041347177382002),(901,3547447),(902,12765628834200420605963),(903,544999332492271641),(908,1115125743146102711470055765401584230054576134),(909,113262583742497),(911,16376021106),(914,3547457),(921,1837523629186318408),(924,10551929453568162258958),(925,119860593377307),(926,1017931725836279922),(931,80273610948638),(933,986399381619105906),(935,3514711),(936,9335169523761758806131),(938,68727262249052),(939,3514715),(946,15100747921),(947,102816485294234),(948,1058466323049701515),(952,3408064),(953,9150449853955188408377),(954,3449191),(956,916146359718112981084990226462),(957,3416427),(958,32989308665882),(959,3481963),(960,35738154893360),(961,13873068562588792979486),(962,544988887400448032),(964,3473533),(966,68726658039856),(968,35738154827808),(970,139104597278913),(971,3449203),(972,11806461178467179749408),(978,136355885244595),(982,1017933926738862194),(984,1121520564580032626),(985,846779544618819698),(987,120409476784298),(988,105562780344350),(989,1135026966690013277),(993,871585959134110393705593315360),(994,66527433523256),(996,1139547610090455154),(997,106115489857681),(999,136902151053472),(1000,10551929453568162258970),(1001,981904030141407378),(1016,9298276030114096889970),(1019,986407080079450226),(1020,1099002568590942322),(1025,940943845724080294949532033122),(1026,421969577030705656456758333513648002187274),(1029,8338874179505261527154),(1032,1049465171444301974),(1038,1139547605325471858),(1043,986391135013650600),(1044,76171477238713925323776114),(1053,7969961829221534875678),(1054,309521583517151596751725486114),(1059,123709756498080),(1064,106114617548960),(1068,136904298463377),(1069,98967590625448),(1070,139103321595993),(1072,6899911046515867697290),(1075,9298023770806375309376),(1076,1139547609687883890),(1081,1490998),(1084,9187320822454533054599),(1086,1753174),(1089,517964540790104090),(1094,9335043406478376927403),(1095,9150638968851158327395),(1099,207),(1100,1523770),(1109,138554170261613),(1114,8338910223695174844530),(1121,9187469458836703805521),(1123,113648177664765879021682744),(1124,851280397144834163),(1125,1139513521673158810),(1126,842273747041992818),(1127,579422134970316159343226077299),(1131,62476251402708054862894843430483329058),(1134,139103322177569),(1135,123709823844505),(1136,35737886392352),(1137,7600878261331420241946),(1142,1013431426891849943),(1148,8043744286519219970071),(1149,1053947875585507377),(1151,76473745587107379573063794),(1152,1117005970171936825),(1154,1139547610090717298),(1159,47834259308566),(1169,68727262240828),(1173,18438295717155610491609113),(1175,9335065914029274144883),(1177,35738154893344),(1179,106115422830746),(1181,6752269527285920596103),(1189,58830449360938),(1190,139103321661585),(1192,1103481976277581939),(1196,196819561537571),(1198,1139547610627408053),(1208,1245208),(1211,3357573164031870754841),(1212,846779546565034098),(1215,6899902032168378056819),(1222,3481959),(1223,139102919409851),(1225,563016481593188412),(1226,8302030246898474532978),(1227,562985691508891665),(1228,100617260548153),(1229,68010121084111809313636467),(1231,3547423),(1232,1017933926738837618),(1233,85214298890262),(1234,101167352135703),(1235,68726658138172),(1236,70730241089747271422132338),(1237,13872514559911175979064),(1239,292766964819165209),(1240,70730241089747271422206090),(1241,11437526296992653131814),(1242,517973337956999210),(1243,8634112167667781435434),(1246,13208413755560050876454),(1249,14351832620417824284678),(1250,1013430876934668495),(1252,76473745560028597203632160),(1253,9187491977934889467927),(1254,139100771729562),(1255,963850593868234838),(1256,343),(1258,15101264017),(1261,9150548930945954291766),(1267,1254459670602641915910),(1268,2535598340524221206903788415500320),(1269,1572928),(1270,544992186270933048),(1271,76171477274730071583096892),(1272,563013182521401386),(1276,11806780977471432163358),(1277,247613398103517339262421909510),(1278,8338914727844826472562),(1283,3416445),(1291,1139516821147631770),(1304,103366643761299),(1305,1053905541636317214),(1313,3481969),(1317,8634062630277010899082),(1322,1135043453391888414),(1325,9150639008432972570679),(1335,13651113095330338922551),(1346,1135020363916157043),(1349,1711436585058926652),(1367,120410617782426),(1371,8634112159971199967296),(1382,123709555318944),(1385,869297544030929050),(1386,123709823721632),(1434,118761685926023),(1445,1121520017039089872),(1450,130307229155533),(1453,1612355193965133894),(1460,15101173905),(1468,11437373169657520209951),(1501,1121530462131069129),(1504,139104597278907),(1509,1139544861848600780),(1518,13651113095330943262770),(1522,13873608934620693921833),(1528,98967590600734),(1539,824256600088977543),(1543,1630361895557636173),(1546,1135043461982617789),(1558,11806479223652350386217),(1560,995415378779332754),(1562,1013428676367556761),(1567,106115422879904),(1574,1139544861848338604),(1578,1139544861848338603),(1582,130307833036971),(1599,1139547610023649488),(1601,968374537145409671),(1604,130306826453197),(1613,123709756735696),(1620,1139547610359202005),(1621,788223404620783751),(1624,139102919286954),(1625,1139516821147680944),(1627,1139547610761617589),(1635,1117015863091470423),(1640,117112015798416),(1652,1121514518809747640),(1658,136903225057464),(1661,1135043460975263849),(1664,1117021365884239977),(1673,968375087236792473),(1676,1139540463198101692),(1713,120410617364555),(1720,1013416030842986649),(1723,1139513522210095258),(1724,810742502202212376),(1726,846779546028318867),(1728,113261778665640),(1729,828762948898177171),(1731,1139516821147631786),(1744,11806208974138932191257),(1749,869298093920878737),(1765,1396207697397170198),(1766,921139219441970303187357696050),(1775,950361788171845811),(1777,1693419988130259000),(1778,108211921663782136115421222),(1780,1396217593001820182),(1793,101167352037399),(1804,136904768684089),(1817,128656685899885),(1820,111829881506892948957519927),(1863,981868291314892833),(1877,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc03080811345 0x173a040c07f000e 0x484256880b0872 0x14ac030839b0ad6) (w 0x12742bd83c10e9e 0x225c003807f0572 0x204004887d02ae 0x1fec16288ba8103)) (q (w 0x34403740ad916e 0x5dc03f887305be 0x1cec0a7406f800e 0x1b1c44b808100de) (w 0xd3c099406f8782 0x5fc6d58439056a 0x12b426685cf015a 0x225c3b2885913aa))) (q (q (w 0x12741e0874f02ee 0x1bc004887d01a2 0x2b6003807f10e6 0x3602050c0a10999) (w 0x2de42886050bda 0xb466886cb0875 0x3a3c051811b0bae 0x2842668851016e)) (q (w 0x1bc004887d015a 0x1fc2bd887302ee 0xae424e8081000e 0x1eec1744007912e) (w 0x1e0038504805b 0x23bc47a8a8517b9 0x1f246ef890480df 0x10e46b1894a8103)))) (q (q (q (w 0x2862b087970c46 0x20c45198a5514dd 0x6d426640a3903e 0x2de11084cc815b) (w 0x133205cc21d0999 0x32ac26640bf8a5e 0x33e60384cc8193 0x1332074cc830999)) (q (w 0x130c26640f19afa 0x37e06f84cc81e7 0x1332083c8610999 0x128426641138742) (w 0x48649784cc8237 0x1332081c1030999 0x2443e407980f2 0x8ac191816c824b))) (q (q (w 0x101c49987a70462 0x7f2099c2c10aca 0x86a09ac5b910ba 0x1e0c02785630202) (w 0x1c743d38231107a 0x12c425c8a43140e 0x1e243b885650f02 0x20b440b85a90b72)) (q (w 0x40641083271062 0x4f645e8633118d 0x4fe2c385810c3d 0x138c0ed8b6902c9) (w 0x5d442c414391ba 0x207c0af80628293 0x18e00388a902ae 0x205415f892b1b41))))) (q (q (q (q (w 0x5362b2871d1072 0x34c08e80010da9 0x15143be80490196 0x20e2000c55f0d92) (w 0x60c00c40cb8476 0x137419283230392 0x157c385893311c2 0x93c2b08797027e)) (q (w 0x19e00380668033 0x1c642ba83b91b99 0x45c02a82b70f36 0x1ce43e88b791386) (w 0x157c385899f01a2 0x93c09f858f0ef6 0x23a202ac5610f2e 0x230441280070082))) (q (q (w 0x232020c007112e 0x72c40282d5022e 0x34405a8b790306 0x4fc092855f0e16) (w 0x2362b08797049e 0xc9c1da835d0001 0x18ec0468821102e 0x163c3bd86330772)) (q (w 0x111409f861f1c72 0x15843cb85750c46 0x252046c125049e 0x104c04680850a6a) (w 0x15d412780ed1c72 0x103401f806703ae 0x1e5c0038041024a 0x250201fc2b90ac2)))) (q (q (q (w 0x5c4406404186d6 0x23c42ba8019057e 0x225c15c8007156e 0x1e5c1cb8529012a) (w 0x93c01f82b90ac2 0x5044b840199132 0x7452a4067829a 0x15d44774095800e)) (q (w 0x20e419389f881a7 0x2d400a8054823b 0x19dc43e811d0e72 0x22c033859b09c6) (w 0x267c2b2871d0086 0x188c21c855f0e16 0xcc069861f0c62 0x93c2b087971182))) (q (q (w 0x34c30f80950cba 0x1e5c00388c10066 0x93c01f82b90ac2 0x5644b80191132) (w 0x4d200cc4cf0ced 0x1c00e88370d42 0x93c03e40558526 0x102033c5610f2e)) (q (w 0x19a020c29300aa 0x10e431880410032 0x23c406986230c3e 0x23042b08797049e) (w 0xfc00a8899112e 0x252020c0070572 0x187c21c86310032 0x1e5c06980670c46)))))) (q (q (q (q (q (w 0xcc127803f0ac2 0x1c00a88971182 0x5644c82b90082 0x494003801d0ef1) (w 0x93c15c85610f2e 0xe5c44b88ad0286 0x55c01f82b9000e 0x1dcc09e4019802a)) (q (w 0xa4c03180071176 0x5401f85650f4e 0x7405140338032 0xae400c85610f2e) (w 0x21643f44041800e 0x1560ab883302be 0x20940ad808d11ed 0x18c036883080c7))) (q (q (w 0x225c02088c100aa 0x5400c8033007e 0x1fba00ac0070572 0x55c41c815f10b2) (w 0x5624e80148033 0x1f24040828112b9 0xce00a82b90526 0x904019403f8552)) (q (w 0x20b42d481328067 0x20844188837102e 0x7400a867f1132 0x1a844f64041800e) (w 0x49441588310122 0x74033c29300c7 0xfc24e8041000e 0x24e467d81328083)))) (q (q (q (w 0x541cf82190b46 0xae42b2871d0086 0xa4c02d406d9132 0x7403380070082) (w 0x27aa02dc49d000e 0x1040f64067800e 0x6b41c8859c8103 0x9340978607127a)) (q (w 0x11a4142851d0c06 0x1b24021820b0456 0x122c2b087750abe 0xadc3da83270112) (w 0x159438e85a3057a 0x168c14b8117011b 0x226400a8081064e 0x1c74033805b0cba))) (q (q (w 0x20615c80410aca 0x20604080411071 0x1dbc49e82951bc9 0x19c414280490c0e) (w 0x1b24021808d08d2 0x122c2b087750abe 0xadc3da83270112 0x2042b2871d0b46)) (q (w 0xae40208899002a 0x1274033805b0cba 0x10444c80150512 0x19c02d865d0572) (w 0x11a412380008093 0x155c28b878d06ba 0x58c02185db134e 0x15943da83270112))))) (q (q (q (q (w 0x60118085024a 0xadc1238b791055 0x246c29b89270586 0x157c385800110ae) (w 0x19c02481250046 0x1c020805b0cba 0x644c80150572 0x1c00084e11181)) (q (w 0x230425689c48083 0x142c43e8439092e 0x44429580a90cda 0xb7c4bb864d118a) (w 0x226400a82931042 0x15ec1e0874f0002 0x10400387fd0572 0x6bc10a4041893a))) (q (q (w 0x542bc8007003a 0xcc00082930572 0x127403640338572 0x21f2024c0330082) (w 0x2654295807b0196 0x5c4374856b0a22 0x5414984e309c2 0x12402080011132)) (q (w 0x267c2b287b50e3a 0xa1202dc0330abe 0x504044880f0fe6 0x1ed402d814d064e) (w 0xcc024865d0aca 0xae400a88990082 0x18c4200826a8067 0xea456a856d0186)))) (q (q (q (w 0x12b429f81af0ab6 0x55c46e86a1106e 0xae400a85790066 0xfc00e80010526) (w 0x16cc3e2403f800e 0x69c60786650e66 0x248c338819308e6 0x13c54585910456)) (q (w 0x4041cc8c2d064e 0x20cc40b882d1072 0x7435088371042 0x281c3bd88990526) (w 0x1e9c38e80070ee2 0xae401981250aca 0x15ac4e585448083 0xb0c288827b048e))) (q (q (w 0x176c04486551246 0x230400c8055064e 0x10432e88970086 0xa4c0038771140e) (w 0x55c0008899002a 0xae401f80330012 0x234c43380728003 0xce0e780da802b)) (q (w 0xfe4a488fb0915 0x1063e98c31050d 0x12644b80011129 0x1c44b80311181) (w 0xc644b88250092 0x76003801d0a09 0x69447b8e330ab9 0x2cc16c404f8b52))))))) (q (q (q (q (q (q (w 0xcc3c8405b91ce 0x265c11984f50aea 0x213447587db11e2 0x225c32e85bf131a) (w 0x19c44c81490a0a 0x23bc018801d0572 0x5240184033912e 0x23da039c01d00db)) (q (w 0xa14119852b1392 0x213447587db11e2 0x1b444c865d112e 0x7415c803100ce) (w 0x6c242406d8066 0xf5c478407b8712 0x23dc03388990fb6 0x6c03d80bd1186))) (q (q (w 0xae42bd81bf112e 0x12403680330062 0x1ee2bc88fe8093 0x23dc4cb87e30509) (w 0x22b401f811d0086 0x1c94033807b00e6 0x225c00380490abe 0xae42bd865d00da)) (q (w 0xc60198031003a 0x133c22c82f71695 0xc624e80308067 0xfe018800701a9) (w 0x10e06c81bb0561 0x740ab8859007d 0x2b3407a403f8062 0x138c1738cd119ea)))) (q (q (q (w 0x1c0b581650dd2 0x21cc00e8157112e 0x601f80010062 0x2e4659400785fa) (w 0x419d810902d2 0xc64a88c4c803b 0x741598d871462 0x201fc0010676)) (q (w 0x27c44a740499962 0x296c4d540679282 0x228c4a389491a02 0x26d2036c5650f4e) (w 0x2039c91f0a6e 0x1e6445340818f6e 0x1e2044c99303ea 0x2c4525407982ba))) (q (q (w 0x43b3831f01fe 0x2562ba8942811b 0x2039c0731241 0x97c00040a384b2) (w 0x2ce13080008153 0x205ac3350001 0x7dc00040bd867a 0x32e31580008187)) (q (w 0x206cc12b0001 0x49c00040db8252 0x45e18a80008203 0x208ec3110001) (w 0xce400041238246 0x47e08f8000824f 0x2094c3190001 0xc6c000412b863a))))) (q (q (q (q (w 0x4ce1a28000825f 0x209ac31f0001 0x994000413d862e 0x4260848000827f) (w 0x20a0c3b10001 0xcdc000414d8676 0x556134800082a7 0x20acc2630001)) (q (w 0xd0c000415d861e 0x5b61a0800082c3 0x20bac3130001 0x1d2c000417995a6) (w 0x6260ef800082ff 0x20c9ca310001 0x3fc000419b8f62 0x67e00386c481ff))) (q (q (w 0x20d2c7b30001 0x189c00041a7996e 0x6b63b480008357 0x20d7c0070de5) (w 0x3c400041b19aee 0x6ce6c3800081e3 0x20dac0070661 0xd2400041b98922)) (q (w 0x3ce0798000837f 0x20e2c4d30001 0xcb4000412d825a 0x7264668000838f) (w 0x2083c1070001 0x209c00041cb8b9a 0x73e49b8000839b 0x20efc9790001)))) (q (q (q (w 0xb8400040ef81de 0x3de07b800083d3 0x2089c1130001 0x7c00041318262) (w 0x7ae4bf8000803f 0x20f6c2b30001 0x211c00041a38346 0x7c639e800083df)) (q (w 0x20facbc10001 0x194400041f78b8a 0x80e34d800083f3 0x2102ca170001) (w 0x2ac000411b8236 0x74e0e980008157 0x2090c1210001 0xe9c00042079006))) (q (q (w 0x82e3b380008413 0x2108c2430001 0xb740004215878e 0x86e28a8000842f) (w 0x210ecc3f0001 0x21e400042219d56 0x3f607e80008447 0x2014c0290001)) (q (w 0x263c000418b8316 0x1e0038256844b 0x2114c8cb0001 0x7ec000422d86be) (w 0x64e6800083f7 0x223201bc897006d 0x225c09982250a6a 0x23dc2ed89b6844b)))))) (q (q (q (q (q (w 0x79c15c8037044a 0x103c3114037912e 0x26606380990136 0x23204dc045033d) (w 0xae401b88970202 0x32c22f83ba806f 0x45c4d44225842a 0x29447a422f9342)) (q (w 0x2254474882501a2 0x15ec0a0822f10fa 0x29615c8037112e 0x18b43e4815d1899) (w 0x81c2cb88ee8463 0x23dc00b800711e2 0x4445258439121e 0x1ed406887d10e72))) (q (q (w 0x1dfc2af899f0aca 0x21f444a88250b7e 0x4241188141045e 0xae444b80a50af6) (w 0x20a40134007806e 0x5e22c89fd0f5a 0xad448080bf059d 0x9e47788f51bc6)) (q (w 0x9a052c0070091 0x38428642078f4e 0x474281886881c3 0x8d603583c8845f) (w 0x5c32d86ad08a5 0x5e3d687f908b2 0x1b6c27e83bf021d 0xe2c07a816d0272)))) (q (q (q (w 0x2abc00180e30276 0x4ac4d486ab082a 0x5c0d0810108b2 0x15ec4fe89a10f5a) (w 0x225c00380370572 0x49c4604017814a 0x86409583210f32 0x225408085650e3a)) (q (w 0x1ce411a82a081c7 0x43e385899f01a2 0xc8411383631181 0x20cc4f488208277) (w 0x8d640b882d1072 0x229c45189e91125 0x8d4087883f113a 0xc8412280810276))) (q (q (w 0x40432e812b026a 0x157c2b2871d10fa 0x225c052801701c6 0x1e01b82b9000e) (w 0x173c34f81c7198d 0x292c0fb843910b6 0x49408081410212 0x1c44b82b913a2)) (q (w 0x225c00383e3006e 0x23041608544802f 0x141409a80d1048a 0x5c04080910202) (w 0x1c4398125112e 0x16ec05681e4802f 0xf3c0bf8447031a 0x176c2df877f0b92))))) (q (q (q (q (w 0x40417680690076 0x1f3c04281d702d6 0x4240a0885b0462 0x66c011815703ce) (w 0x141403c805280d3 0x1bf4241810c8103 0x32428880cb01d6 0x13f44d382f50076)) (q (w 0x4d40c4832102da 0x40402480850256 0x1a404081d702d6 0x2401180170336) (w 0x15ec01b800702ae 0x34c31140078572 0x292c0748439048a 0xf40028141119e))) (q (q (w 0xaaa00bc5610f2e 0x5c478403b82d2 0x225c47480f70202 0x8b200bc0070572) (w 0x40409a404982c2 0xad44998ab680d3 0x35c21c82b10c46 0x4ac4678a4b0642)) (q (w 0x15843cb807f0432 0x216109808e8103 0x1ac03b815103f9 0x5203bc55f133e) (w 0x23c042822706ca 0x1de2b2871d00ee 0x1a412281010101 0xf400180050376)))) (q (q (q (w 0x5c44b80f711d2 0x4c200bc2b9000e 0x1bda034c2e5043e 0x216c16d8d83051a) (w 0x88c10a80db01e6 0x1c00b80690212 0x21637c81308103 0x5c03480810399)) (q (w 0x1c03f80d5000e 0x21f40b385ce800f 0x2064478940802f 0x20431981d11285) (w 0x29619081288123 0x574054c0a909e1 0x4240548214815b 0x2a615c8133025e))) (q (q (w 0x42405480050061 0x2a615c8133025e 0x2a4069c1330255 0x15843cb806e8153) (w 0x38e0b787c280df 0x1bc12282030f85 0x7ca075c5650ec6 0x12d4220882511f2)) (q (w 0x5e0048125002e 0x1d3c032806701d6 0x3ae15c80730782 0x177c453808b0369) (w 0x1bc13a81870bb6 0x23042af87250112 0x1b44db858500ce 0x18e0b180628117)))))))) (q (q (q (q (q (q (q (w 0x225c07588c10116 0x2a415c81e700e6 0x89c0724073800e 0x49c07183710f96) (w 0xae4072c5650ec6 0x1d3c02980170432 0x5e44b82190782 0x224075c3210255)) (q (w 0x8642af8725021b 0x230403182b900da 0x225c4748897002e 0x5e00380a900e6) (w 0x67462a8631040d 0x4cc0d2812d025e 0x225c00b85650186 0x38c1b8406381a6))) (q (q (w 0x7dc01c87f102ba 0x30c2b287630af6 0x57460a871e8073 0x1c341f489fa80e7) (w 0xe7447380f511e2 0x12f405d80c70952 0xde42a28183095a 0x157c38582c11366)) (q (w 0x23ac00883c10eae 0x91444a88f5001e 0xe44608073025e 0x854414843908a2) (w 0xb4412887d03e2 0x15943b1857b002e 0x225c00380630186 0x4604f8872801f)))) (q (q (q (w 0x4240fb868b10b5 0x3c0ab801107c6 0x225c00b85650f4e 0x24ca008c1cf001f) (w 0x4400bc8c10582 0xc8410c8897112a 0xf8a008c00f0256 0x225c0078011039e)) (q (w 0x26f2007c89711d2 0x21f403780870532 0x19c44a802d0c9a 0x44400e8065104a) (w 0x26342b28763001e 0x79c44b80070b7e 0x144434b40118186 0x182432787850c62))) (q (q (w 0x17642b287a70c0e 0x23d400ec4070582 0x22c4db88c1112a 0x79c06181750022) (w 0x23d2008c897001e 0x225c15c803f01ca 0xc40944039800e 0x18e099803f8326)) (q (w 0x4615c801103da 0x67c0ff820106c5 0x54406680450132 0x225404588c10c9a) (w 0xae401c8011104a 0x1584392899f0f2e 0x225c00781110abe 0x3e415a847a8023))))) (q (q (q (q (w 0x216c0ec82cf02e6 0xe60a681090172 0x15cc01c82070365 0xae42b2857b03e2) (w 0x74c00d87950c62 0x4644b8011000e 0x19bc2e4804713cd 0x16fc3bf801d018e)) (q (w 0x76009856506a6 0x31c00e822b0135 0x54444a8013080e 0x20942af899f0c9a) (w 0x23d447881331182 0x44415c88970022 0x1c447b4011801e 0x16fc4c685a912b2))) (q (q (w 0x4e32680cd018e 0x4c4358071129d 0x23c432680cd018e 0x2254016887d010e) (w 0x15943b18011104a 0x3c08880070572 0x1104473400f912e 0x19bc01088ee8023)) (q (w 0x16fc3bf88f70bb6 0x8c47a84b505de 0x4942b287a70572 0x2443983e303a6) (w 0x3e0298897001e 0x15d400084f71295 0x79c2b0879711e2 0x239c099812b11de)))) (q (q (q (w 0x200ec2b90027 0x135c02f84a50162 0x267c0a780bb1002 0x30444a40218abe) (w 0x740a780210047 0x8fa00ec55f133e 0x267c00e887d0026 0x4e44b82b90abe)) (q (w 0x554020801b03e9 0x4c3e4862d120a 0x209444b82b90af6 0x4e003800f112e) (w 0x762528ca90125 0x8c00e84d71001 0x53c11f80bb10fa 0x20942af899f0222))) (q (q (w 0x6c4344021912e 0x241440e811d0082 0x15ec00980210f92 0x3c00388970572) (w 0x8645589b68027 0x18e40d785ad0419 0x1d542ba820104fa 0x23bc45588f10ca6)) (q (w 0x1ed415c88eb0832 0x11dc2df898d0aca 0x144011c1190a2e 0x70c24d402d8912) (w 0x34439c81150232 0xb443e823f0882 0x10841d98021030a 0x23dc04e88e708ee)))))) (q (q (q (q (q (w 0x22544cf87630e9e 0xae42af85650782 0x22ac36c402d904a 0x11dc28b83b30832) (w 0x23ac47388f70b6e 0x15943da87630cba 0x4c44b802d0572 0x352009c00f000e)) (q (w 0x3c009850500f2 0x1d4255400f80a6 0x642009c0d70952 0x4c46088e502ce) (w 0x15d44268b5b071a 0x23ac2df898d00fe 0x23d4477803d000a 0xf8c478882511ce))) (q (q (w 0xae4007800700fe 0x3dc44b88e9112e 0x44409e4013801e 0x35e2016c1e70642) (w 0x6640cb82e70be2 0x1a43a385d3139e 0x42411182148073 0x19340888134807b)) (q (w 0x952020c0bb003e 0x8a4047801d0cd2 0x6ec0f08049020e 0x10413c80030052) (w 0x11615c8069007a 0x36006816101e1 0x19d400680451049 0x91403e404580d2)))) (q (q (q (w 0x2c0b08129008f 0x2302024c5610f2e 0xb9c1148111055a 0x12401c81070052) (w 0x1042af899f00fe 0xae4034800d007a 0x2094022867511ce 0x1440738022801b)) (q (w 0x122447b88ab0042 0x23bc47385650f0e 0xb424a4023904a 0x1eec01082450ca6) (w 0x1d5c3cb88e500fa 0x158401188e70f6a 0x1c00685650782 0x3c00982b9112e))) (q (q (w 0x1fc44b83e311d2 0x1e00780f7001e 0x216a006c1090461 0x3e0e680bd02da) (w 0x4e06189b10429 0x4c011c2b90119 0x2d54351402981fe 0x12b401085290c16)) (q (w 0x10e422b874f0b9e 0x30c10a8a4b0782 0xa443e80ff03ce 0x225c0118007112e) (w 0x14a40db850c8047 0x28435a80948053 0x224190812f048a 0x159438e806d00ce))))) (q (q (q (q (w 0xa403085610f2e 0x292c4678439089e 0x140f581e70186 0x1c07f88970046) (w 0x149422a850a8047 0x15ec0d6811a805b 0xbe44768b350d0a 0x1c0168459082a)) (q (w 0x1160a082248073 0xbe437e87a51795 0x276c2e740498a52 0x157c412874f021e) (w 0x2c6b8887d0782 0xe444b8179017e 0x63c21c82450416 0x15ec02281350312))) (q (q (w 0x2e00380230572 0x5c41b480c50a89 0xe4005887303de 0x15ec0228135048a) (w 0x188400380230572 0x4d40c78049182a 0xb410d80450312 0x8c15c857b000e)) (q (w 0x143417d85668017 0x173c256852b005b 0x10e443e83c10e9e 0xe400380031496) (w 0x8c44b82b90016 0x14a4070868e8007 0x8e0ae84f08017 0x126168809706c1)))) (q (q (q (w 0x4bc10283211182 0x2b4028c5650e3a 0x42400382b9042a 0x144464803080a7) (w 0xae444b8053000a 0x82018c109000e 0xae444b803103ce 0x122028c1cf0063)) (q (w 0x2304024c5650e3a 0xc409580538642 0x17e44b8051000e 0x14402f810d00d9) (w 0x86415c85650e3a 0x18c401340318062 0x8140e2889703e2 0x15943d3857b03a6))) (q (q (w 0x216c34f8d710186 0x9e003810903ee 0xad444a817d0a89 0x9140ae827f06da) (w 0x9c44b88250fe2 0x1c0fb885b0d3e 0x30c2bd81090062 0x14605981b0804f)) (q (w 0x51202fc73910e5 0x315434a8c5d0812 0x14e002801b00a6 0x21f41e086c700bd) (w 0x22544808b7880bf 0x91443e855f0e16 0x225c0298061916a 0x15ec0138211000a))))))) (q (q (q (q (q (q (w 0x14400380030186 0x14644b88250062 0x32c029c6af00e5 0x186a032c1410436) (w 0x1b60ae8067982a 0x132037c1c105bd 0x105c46088ef0b52 0x13440bd856711ea)) (q (w 0xda416f8544809b 0x91444a8007009a 0x20a4228806d025e 0x14444b80650036) (w 0xc4061857b004e 0x15ec030404d8006 0x19402680050186 0x144013857b0062))) (q (q (w 0x20940618003112e 0x1e644604003912e 0x21cc0e78016804f 0x86444b812b0642) (w 0x1c3c04040038006 0x21cc268861d12e2 0x32245aa8439095a 0x1a5431881e9080a)) (q (w 0x15843cb8529189a 0x4240f380070042 0x30c44b800302ea 0xae057802a802f) (w 0xa3c015819d0215 0x31340b484f1129a 0x8fc43e802109a2 0xb7c05d83c10d8e)))) (q (q (q (w 0x2094088864d112a 0x4240ba8897002e 0xc00381e70186 0xae0248892802f) (w 0x3602018c1010005 0x1e644f78c35016a 0xaa024c32111ea 0x1c190814d004e)) (q (w 0xfc47a85650e3a 0xae400b80070242 0x54c4f74027912e 0x23d419080490f32) (w 0x64c4cd84a48057 0xb7c26880590056 0x21cc326887d0176 0xc0888007047e))) (q (q (w 0x1b1c2b2871d002e 0xc444b82b90782 0x5e44b8825004e 0x6f2013c8e310f9) (w 0xae43e83c10d8e 0x21ca01fc0670251 0x444003864d00de 0x225c018801b0006)) (q (w 0x5e44b8825002e 0x5c018c02b1049 0xe0018111112e 0x5e00481570735) (w 0x41410185ed09f9 0x34400b805b0d16 0x4940ab8007104a 0xf043a7800310e6))))) (q (q (q (q (w 0x1a024c2b9112e 0xae444b8003002e 0x12b446e8020802f 0x230441280d1028e) (w 0xc4398125000e 0x12415c88970ac2 0x484031404d802e 0x1340f382b9000e)) (q (w 0x230402788ee809b 0x225c15c804d009f 0x235a024c0490432 0x105c2638be50492) (w 0x15bc31986b50a22 0x12b425888f70ad6 0x23d400881f30506 0x74c41280d1002e))) (q (q (w 0x4940048157000e 0x1e9c3c3800310e6 0x15843cb85650f6a 0x23740274017912e) (w 0x4447a85cf095a 0x1d3c02480170202 0xc09280070782 0x85a008c2b9112e)) (q (w 0xc340b2401782ae 0x1260ab80fd0266 0x13638d87650549 0x225c0018007002e) (w 0xa2c30d40178022 0x45c0ba81d906de 0x2fc094404f82ae 0x7e408f8127043a)))) (q (q (q (w 0x15ec0018157009e 0x13400b80110572 0xe0038003112e 0x42410487cf10b5) (w 0xc00381770023 0x372c0474017839e 0x1c2c283806b112a 0x13643982df0abe)) (q (w 0x13e32682df1129 0x2ec16f817d0205 0x2094439864d0056 0x5c0888007112e) (w 0x8bc48240178006 0x133c3fb40518f92 0x133c2e7887c80b3 0x118417b405b895a))) (q (q (w 0x32a463f80618e0a 0x2d540f44063899e 0x4bc0128c4c80cb 0xc031887d0266) (w 0x48444b80370572 0x11e40ea4025800e 0x133c38282f700c2 0x17dc1de86a680c3)) (q (w 0x1840c08b4b0702 0xa440874063899e 0x4d409582450642 0x21cc01081e70abe) (w 0x94031887d1182 0xae40038003112e 0x225c4128037002e 0x2fc4077883a804b)))))) (q (q (q (q (q (w 0x1934233826d19d2 0x2ec0538181034e 0x7403080651952 0xc40908111099e) (w 0xae40018007112e 0x760128111006e 0x7444b80630061 0xc00380250222)) (q (w 0x144005401d806e 0x9615482b90c5a 0x44c21986251775 0x142c286802d07ee) (w 0x10bc29582b9112e 0x7464d82a90342 0x16a01bc0070006 0x76c557843913a2))) (q (q (w 0x1c0018897006e 0x20e43dc878c806f 0x105c21788e31066 0xce019856710fa) (w 0xeec0658059004d 0x9408880330a06 0x5c44b82b90342 0x7401b80d90552)) (q (w 0x20e2013c0070006 0x18c401388330cb2 0xcc28885030c42 0x68415c8897002e) (w 0xc00e80250552 0x9601b8111000e 0x44401284cf0061 0xc0038897006e)))) (q (q (q (w 0xa1c0c48034804b 0x225c00689050af2 0x2302006c2a90572 0xc840b88971135e) (w 0x2eec0ea4027825e 0x189401388728063 0x15ac5a582f70062 0x19242a740278036)) (q (w 0x1e42018c42f0862 0xc8446088f70576 0xbc10a4033825e 0xe940ee8083009a) (w 0x33d42de81e302e2 0xa740d482b50cfa 0xcc12281550542 0xc466887090c62))) (q (q (w 0x1c2c035856b0ace 0xac0a588730abe 0xae4006802700be 0x7444b82a9004a) (w 0xbe0038003002e 0x10cc1228de919e9 0x1c2c01883ff0066 0x1ab438486310abe)) (q (w 0x16ec70c829c806b 0x4e4019812d048a 0xd42b781490992 0xbc35687090c62) (w 0x157c0a5870b10e6 0x5c013805f0056 0x3415c82a9112e 0x1c001801d004a))))) (q (q (q (q (w 0x203a006c897104a 0x13cc14e8659057e 0xac43988e7048a 0x10e441288f70776) (w 0x23043a7870b00b6 0x3141e0855f0c62 0x1364271807b0e12 0x6c46f4027899e)) (q (w 0x2094088802b009e 0xaa40128027001a 0x5c00e88970572 0x7ba006c0070006) (w 0x440e7401782ae 0x1e341ad89a68023 0x50c46080550032 0x23dc21289128033))) (q (q (w 0x74c00881111106 0x105c09280090032 0x55c2b585110ade 0x462b287b50f0e) (w 0x3400b88970572 0x7ca00cc0070006 0x12b427180c5112e 0x1c0018019002e)) (q (w 0x660068009024a 0x1c6c3e781050875 0x15bc2b580310d5a 0x5c004889702ae) (w 0xdca00dc0070552 0x5240b2401d817e 0x19cc1dd8155003a 0x138c02d87090872)))) (q (q (q (w 0xf043a7801b09b2 0x225c154819b002e 0x340ab80090032 0x25c2001c0070006) (w 0x24cc15a82cd1a26 0x1fc09e832113de 0x6615186f8801b 0x91431180910729)) (q (w 0xa452580e90872 0x96c00381410026 0xc01c85610f2e 0x3e10f800e8027) (w 0xb344b880dd0562 0x2c00a8933056a 0x4d41908629048a 0x4c10c812b0416))) (q (q (w 0x1c004803904b6 0x13aa009c00300fe 0x5740228015819e 0x11d434a875106fe) (w 0x1434016805d07ca 0x15ec00180070a52 0x6e0a08a4b0026 0xb4c3f789930fd1)) (q (w 0xaaa00ec0ed0b36 0x88449982b5001e 0x27bc0a082150396 0xc03f80f30642) (w 0x5c2bd80450036 0x3e15c8897000e 0x3c00288cf0371 0x15ec00181410036))))))))) (q (q (q (q (q (w 0x1615c88970026 0x2e17c87a50015 0x7440a8993101d 0xb34164822b0466) (w 0x5c49987910596 0x4d4190800b13de 0x140e482190256 0xae403f8293000e)) (q (w 0x8c09f40058006 0xae400180010146 0x225c01040018212 0x4005c1e70572) (w 0x4fc02981de801f 0xae42bd8003001e 0x3e06980018002 0x25c402180dd04f1))) (q (q (w 0x24ca009c2b5059a 0x564009801b81d6 0x230410c8009001a 0x4d2006c07f0392) (w 0x1e5c007800d008e 0x1400081c90ac2 0x600182b9112e 0x216c0fd86750041)) (q (w 0xae40f38109007a 0x19aa002c00300d2 0x36267825b1022 0x233c02b8019011d) (w 0x68c107800d0a1e 0x4d40ac801f0356 0x360e480690256 0x3e0d181ab0269)))) (q (q (q (w 0x137c27185310f99 0x1c008815b02be 0xad400d40118572 0x23040088135010a) (w 0x724006800f104a 0x1c0008069000a 0xae444b800300fe 0xe1400a8b548003)) (q (w 0x8542fa80e906fe 0xae400180db1a32 0x40ba81170212 0x124326400d800e) (w 0xea007c1110176 0x225c412800f016e 0xae4001811700fe 0x1c00081750212))) (q (q (w 0x2ac05b80de801f 0x15ec001800d001e 0x408b81410572 0x3e0808000801b) (w 0x2a009c22701f5 0x170c0df400b801a 0xc006800b0372 0x40a082b90af6)) (q (w 0x28c08e84f08017 0x340998128801b 0x68c15c800b0002 0x2c0c580070006) (w 0x2694326400d8006 0x1c941b082b5104a 0x408880a50abe 0x1fc44b88c10016))))) (q (q (q (q (w 0x24ec0b240158006 0x5b46c081950192 0xc03f8137017a 0x4091811f02ae) (w 0x2c44b80150252 0x66701864c802b 0x6200dca550095 0x1fc0dd8077056a)) (q (w 0x64009808e803b 0x544035855f0e4a 0x882009c3c10d8e 0x2c088801d0246) (w 0x6c000811d0146 0xae40068015048a 0x1f200cc00300fe 0x225c00c80090202))) (q (q (w 0x15843cb8015048a 0xfa004c2b90002 0x34004813f0d5e 0x2c15c857b0006) (w 0x2444b80048013 0x24cc0208998800b 0x1fc19088c1104a 0x225c0018009000a)) (q (w 0x2302005c0050252 0x225c00b88250022 0xc03f80070016 0x14001818b0012) (w 0x230400880128017 0x214151800f104a 0x4fc0d588970346 0x44403f80050016)))) (q (w 0x2403480070002 0x49d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h39 h56 h59 h61 h78 h79 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3928 u39 39),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z350 u79 79),(R Z4025 u23 23),(R Z350 u79 79),(R Z350 u79 79)⟩,(R u82 Z1319 82),(R u98 Z2160 98),Z3194⟩,⟨⟨Z606,Z4118,Z606,Z606⟩,Z1453,Z2307,Z3561⟩,⟨Z830,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3809⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3966 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1168 119),(R u56 Z2031 56),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u78 Z651 78),Z4136,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1500,(R Z2354 u14 14),Z3616⟩,⟨(R u82 Z910 82),Z1790,Z2623,Z3848⟩⟩,⟨⟨⟨Z194,Z3984,Z194,Z194⟩,Z1225,Z2076,Z2989⟩,⟨⟨Z518,(R Z4067 u39 39),Z518,Z518⟩,Z1401,Z2240,Z3328⟩,⟨⟨(R u78 Z720 78),Z4156,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u78 Z1534 78),(R u78 Z2374 78),Z3691⟩,⟨Z964,(R u98 Z1836 98),Z2700,Z3881⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4006,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1268,(R Z2111 u97 97),Z3086⟩,⟨⟨Z558,Z4099,Z558,Z558⟩,Z1427,Z2267,Z3488⟩,⟨Z786,(R Z1629 u31 31),Z2460,Z3756⟩,⟨(R u82 Z1011 82),Z1893,Z2762,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R u56 Z2875 56)⟩,⟨⟨Z380,(R Z4029 u23 23),Z380,Z380⟩,(R u82 Z1328 82),Z2170,(R Z3201 u61 61)⟩,⟨⟨Z614,Z4123,Z614,Z614⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98),Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3971 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2042,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,(R (R Z2221 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨⟨Z663,Z4141,Z663,Z663⟩,Z1507,Z2358,Z3632⟩,⟨Z917,(R Z1796 u97 97),(R u56 Z2652 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3988,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,Z2086,Z2994⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1407,Z2252,Z3339⟩,⟨⟨Z725,Z4161,Z725,Z725⟩,Z1539,(R u63 Z2392 63),Z3706⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4012,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1280,(R u34 Z2119 34),(R Z3093 u59 59)⟩,⟨⟨(R Z563 u79 79),(R Z4105 u39 39),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1432,Z2271,Z3495⟩,⟨Z796,Z1649,(R Z2483 u111 111),Z3763⟩,⟨Z1032,Z1905,Z2778,Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R u82 Z1114 82),(R u119 Z1990 119),(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,Z1337,Z2175,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1479,Z2329,Z3589⟩,⟨(R u82 (R u65 Z866 65) 82),Z1756,Z2594,Z3831⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z3975 u79 79),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u56 Z1200 56),Z2055,Z2965⟩,⟨⟨(R u65 Z452 65),Z4056,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1392 u95 95) u123 123),Z2226,(R u63 Z3274 63)⟩,⟨⟨(R u78 Z700 78),Z4147,(R u78 Z700 78),(R u78 Z700 78)⟩,(R Z1525 u14 14),Z2363,Z3639⟩,⟨(R Z940 u23 23),(R u34 Z1802 34),Z2656,Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3996,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1251,Z2093,Z3003⟩,⟨⟨Z531,Z4076,Z531,Z531⟩,Z1415,Z2256,Z3385⟩,⟨(R Z748 u31 31),(R u78 Z1545 78),Z2435,Z3724⟩,⟨(R u82 Z997 82),Z1860,Z2732,Z3899⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4016,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1288,(R u34 Z2131 34),Z3112⟩,⟨⟨Z593,(R Z4109 u39 39),Z593,Z593⟩,Z1438,Z2281,Z3505⟩,⟨(R u78 Z816 78),(R (R Z1656 u95 95) u128 128),(R Z2487 u128 128),Z3784⟩,⟨Z1051,(R u34 Z1916 34),(R Z2800 u120 120),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3962 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,(R u56 Z2025 56),Z2922⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1355,(R Z2195 u59 59),(R Z3229 u128 128)⟩,⟨⟨Z633,Z4132,Z633,Z633⟩,(R (R Z1495 u95 95) u125 125),Z2335,Z3602⟩,⟨(R u82 Z903 82),Z1779,(R (R Z2615 u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨Z176,(R Z3980 u79 79),Z176,Z176⟩,Z1213,Z2064,Z2971⟩,⟨⟨(R Z509 u66 66),Z4060,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1397,Z2231,Z3323⟩,⟨⟨(R u78 Z713 78),Z4151,(R u78 Z713 78),(R u78 Z713 78)⟩,(R u78 Z1529 78),(R u78 Z2368 78),Z3651⟩,⟨Z952,(R u98 Z1826 98),Z2682,Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,Z2102,Z3016⟩,⟨⟨Z546,Z4083,Z546,Z546⟩,Z1423,Z2261,Z3462⟩,⟨Z782,Z1618,Z2453,Z3742⟩,⟨(R u82 Z1007 82),Z1880,Z2753,Z3903⟩⟩,⟨⟨⟨Z333,(R Z4020 u23 23),Z333,Z333⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,Z1444,(R Z2297 u61 61),Z3525⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),Z2513,Z3801⟩,⟨Z1070,(R u98 Z1936 98),(R u127 (R u119 Z2846 119) 127),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),(R u98 Z1944 98),(R (R u119 Z2855 119) u120 120)⟩,⟨⟨(R Z351 u79 79),(R Z4026 u23 23),(R Z351 u79 79),(R Z351 u79 79)⟩,(R u82 Z1322 82),(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨⟨Z607,Z4119,Z607,Z607⟩,Z1455,Z2309,Z3572⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3967 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1171 119),(R Z2033 u39 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4045,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1369,(R Z2218 u111 111),(R u63 Z3267 63)⟩,⟨⟨(R u78 Z652 78),Z4138,(R u78 Z652 78),(R u78 Z652 78)⟩,Z1501,(R Z2355 u14 14),Z3617⟩,⟨(R u82 Z912 82),Z1792,(R u119 Z2633 119),Z3849⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3985,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1231 u120 120),Z2077,Z2990⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,Z1403,Z2242,Z3333⟩,⟨⟨(R u78 Z721 78),Z4157,(R u78 Z721 78),(R u78 Z721 78)⟩,Z1535,(R u78 Z2375 78),Z3697⟩,⟨Z966,(R u98 Z1837 98),Z2706,Z3882⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4007,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1273,(R Z2112 u97 97),Z3087⟩,⟨⟨(R Z559 u79 79),Z4101,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1428,Z2268,Z3489⟩,⟨Z787,(R Z1630 u31 31),Z2476,Z3758⟩,⟨(R u82 Z1012 82),Z1898,(R u56 Z2767 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3933,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),Z1955,(R u56 Z2878 56)⟩,⟨⟨Z385,(R Z4031 u23 23),Z385,Z385⟩,(R u82 Z1329 82),Z2171,Z3222⟩,⟨⟨Z615,Z4124,Z615,Z615⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2583 82) 98),Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3972 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1197 56),Z2044,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1388 u95 95),(R (R Z2222 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨⟨Z664,Z4142,Z664,Z664⟩,Z1509,(R u78 Z2359 78),Z3633⟩,⟨Z926,Z1799,(R u56 Z2653 56),Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3991,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,Z2088,Z2995⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,Z1412,Z2253,Z3341⟩,⟨⟨Z735,Z4165,Z735,Z735⟩,(R u78 Z1540 78),(R u63 Z2394 63),Z3716⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z300,Z4013,Z300,Z300⟩,Z1282,(R u34 Z2122 34),(R Z3094 u59 59)⟩,⟨⟨(R Z564 u79 79),(R Z4106 u39 39),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1433,Z2273,Z3496⟩,⟨Z797,(R Z1653 u95 95),(R (R Z2484 u111 111) u128 128),Z3765⟩,⟨Z1043,(R u34 Z1906 34),Z2787,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),(R u119 Z1996 119),(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1341,Z2181,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z630,Z4128,Z630,Z630⟩,Z1481,Z2330,Z3591⟩,⟨(R u18 (R Z900 u2 2) 18),Z1766,Z2597,Z3833⟩⟩,⟨⟨⟨Z172,(R Z3976 u79 79),Z172,Z172⟩,(R u56 Z1202 56),(R Z2060 u120 120),Z2966⟩,⟨⟨(R u78 Z486 78),Z4057,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R Z1393 u95 95) u123 123),Z2228,Z3317⟩,⟨⟨(R u78 Z701 78),Z4148,(R u78 Z701 78),(R u78 Z701 78)⟩,(R Z1526 u14 14),(R u78 Z2364 78),Z3641⟩,⟨Z948,(R u34 Z1810 34),(R u56 Z2664 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3997,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,Z2094,Z3004⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,Z1418,Z2257,Z3390⟩,⟨(R Z749 u31 31),(R u78 Z1546 78),Z2446,Z3726⟩,⟨(R u82 Z998 82),Z1872,Z2736,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z329,(R Z4017 u23 23),Z329,Z329⟩,(R u18 Z1290 18),(R u34 Z2134 34),Z3113⟩,⟨⟨Z594,(R Z4111 u39 39),Z594,Z594⟩,Z1439,Z2283,Z3517⟩,⟨(R u78 Z817 78),(R (R Z1657 u95 95) u128 128),Z2488,Z3786⟩,⟨Z1058,(R u34 Z1917 34),(R Z2801 u120 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3963 u23 23) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1156,Z2026,Z2932⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1363 u31 31) u59 59),(R Z2196 u59 59),(R u63 Z3235 63)⟩,⟨⟨Z634,Z4133,Z634,Z634⟩,(R (R Z1496 u95 95) u125 125),Z2337,Z3613⟩,⟨(R u82 Z906 82),Z1780,(R (R Z2616 u55 55) u59 59),Z3842⟩⟩,⟨⟨⟨Z184,(R Z3981 u23 23),Z184,Z184⟩,Z1214,Z2065,Z2972⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1398,Z2233,Z3324⟩,⟨⟨(R u78 Z716 78),Z4152,(R u78 Z716 78),(R u78 Z716 78)⟩,Z1530,Z2369,Z3654⟩,⟨Z960,(R u98 Z1827 98),Z2693,Z3876⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4003,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1264,Z2103,Z3017⟩,⟨⟨Z547,Z4091,Z547,Z547⟩,Z1424,Z2262,Z3463⟩,⟨Z783,Z1620,Z2456,Z3745⟩,⟨(R u82 Z1008 82),Z1886,(R u56 Z2755 56),(R Z3906 u39 39)⟩⟩,⟨⟨⟨Z342,(R (R Z4022 u23 23) u39 39),Z342,Z342⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z600,Z4115,Z600,Z600⟩,Z1446,(R Z2299 u61 61),Z3553⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),(R Z2537 u97 97),Z3803⟩,⟨Z1072,(R u98 Z1937 98),(R u127 (R u119 Z2847 119) 127),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u98 Z1948 98),(R u56 Z2871 56)⟩,⟨⟨(R Z352 u79 79),(R Z4027 u23 23),(R Z352 u79 79),(R Z352 u79 79)⟩,(R u82 Z1323 82),(R u98 Z2163 98),(R Z3199 u61 61)⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1464,Z2311,Z3574⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3969 u39 39) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),Z2039,Z2948⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1370,(R (R Z2219 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨⟨(R u78 Z653 78),Z4139,(R u78 Z653 78),(R u78 Z653 78)⟩,Z1502,Z2356,Z3619⟩,⟨(R u82 Z914 82),(R Z1793 u97 97),(R Z2644 u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3986,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,Z2080,Z2991⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,Z1404,Z2247,Z3335⟩,⟨⟨(R u78 Z722 78),Z4159,(R u78 Z722 78),(R u78 Z722 78)⟩,(R u78 Z1536 78),Z2376,Z3703⟩,⟨Z967,(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4008,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1274,(R Z2114 u97 97),Z3091⟩,⟨⟨(R Z560 u79 79),(R Z4103 u39 39),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1429,Z2269,Z3491⟩,⟨Z794,(R Z1631 u31 31),Z2479,Z3760⟩,⟨Z1021,(R Z1901 u97 97),(R u56 Z2768 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),Z1985,(R u56 (R Z2880 u55 55) 56)⟩,⟨⟨Z400,(R Z4032 u23 23),Z400,Z400⟩,(R u82 Z1332 82),Z2172,Z3223⟩,⟨⟨Z616,Z4125,Z616,Z616⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u98 (R u82 Z2586 82) 98),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3973 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1198 56),Z2046,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z4053 u39 39),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1389 u95 95) u123 123),Z2223,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R Z670 u79 79),Z4143,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1513,Z2361,Z3635⟩,⟨Z937,(R u34 Z1800 34),(R u56 Z2654 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3993 u39 39),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,Z2089,Z2997⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,Z1413,Z2254,Z3351⟩,⟨⟨(R Z745 u31 31),Z4166,(R Z745 u31 31),(R Z745 u31 31)⟩,Z1541,(R u63 Z2398 63),Z3719⟩,⟨(R u18 Z981 18),Z1850,(R u119 Z2729 119),Z3895⟩⟩,⟨⟨⟨Z302,Z4014,Z302,Z302⟩,Z1285,(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨⟨Z565,(R Z4107 u39 39),Z565,Z565⟩,Z1436,Z2275,Z3498⟩,⟨(R u78 Z814 78),(R (R Z1654 u95 95) u128 128),(R (R Z2485 u111 111) u128 128),Z3773⟩,⟨(R Z1044 u23 23),(R u34 Z1910 34),Z2788,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3939,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z2912⟩,⟨⟨Z405,(R Z4038 u39 39),Z405,Z405⟩,Z1343,(R Z2191 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z631,Z4130,Z631,Z631⟩,Z1490,Z2331,Z3596⟩,⟨(R u82 Z901 82),(R Z1768 u39 39),Z2598,Z3835⟩⟩,⟨⟨⟨Z174,(R Z3978 u79 79),Z174,Z174⟩,Z1210,(R Z2061 u120 120),Z2968⟩,⟨⟨(R u78 Z497 78),Z4058,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1394,Z2229,Z3318⟩,⟨⟨(R u78 Z702 78),Z4149,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1527,(R u78 Z2365 78),Z3642⟩,⟨Z949,(R u34 Z1811 34),(R u56 Z2665 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1259,Z2096,Z3013⟩,⟨⟨Z541,Z4078,Z541,Z541⟩,Z1420,Z2258,Z3446⟩,⟨(R Z750 u31 31),Z1606,Z2448,Z3735⟩,⟨(R u82 Z999 82),(R Z1874 u39 39),(R u119 Z2739 119),Z3901⟩⟩,⟨⟨⟨Z330,(R Z4018 u23 23),Z330,Z330⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3117⟩,⟨⟨Z595,(R Z4112 u39 39),Z595,Z595⟩,Z1440,Z2285,Z3521⟩,⟨(R u78 Z818 78),(R u34 (R u1 Z1663 1) 34),Z2499,Z3787⟩,⟨Z1063,(R u34 Z1922 34),(R Z2802 u120 120),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3964 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u119 Z1159 119),(R u56 Z2028 56),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1364 u31 31) u59 59),Z2198,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z640 u14 14),Z4134,(R Z640 u14 14),(R Z640 u14 14)⟩,(R (R Z1497 u95 95) u125 125),Z2341,Z3614⟩,⟨(R u82 Z907 82),Z1781,(R (R Z2619 u55 55) u59 59),Z3845⟩⟩,⟨⟨⟨Z185,(R Z3982 u23 23),Z185,Z185⟩,Z1216,Z2067,Z2977⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,Z1399,Z2235,Z3325⟩,⟨⟨(R u78 Z718 78),Z4153,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u78 Z1532 78),(R u78 Z2370 78),Z3661⟩,⟨Z961,(R u98 Z1828 98),(R Z2696 u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,Z2106,Z3071⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1425,Z2265,Z3465⟩,⟨Z784,Z1623,Z2458,Z3746⟩,⟨(R u82 Z1009 82),Z1887,(R u56 Z2756 56),Z3907⟩⟩,⟨⟨⟨(R Z347 u79 79),(R Z4023 u23 23),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1306 18),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z601,Z4116,Z601,Z601⟩,Z1447,(R Z2300 u61 61),Z3559⟩,⟨Z822,(R u34 (R Z1729 u2 2) 34),(R Z2538 u97 97),Z3805⟩,⟨Z1076,(R u98 Z1938 98),(R u127 (R u119 Z2849 119) 127),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R u98 Z1949 98),(R u56 Z2872 56)⟩,⟨⟨Z363,(R Z4028 u23 23),Z363,Z363⟩,(R u82 Z1325 82),Z2166,(R Z3200 u61 61)⟩,⟨⟨Z613,Z4122,Z613,Z613⟩,(R (R Z1469 u31 31) u61 61),Z2320,Z3575⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R u34 (R u18 Z2561 18) 34),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3970 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2041,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1375,(R Z2220 u123 123),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R u78 Z654 78),Z4140,(R u78 Z654 78),(R u78 Z654 78)⟩,Z1504,Z2357,Z3620⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1795 u97 97),Z2647,Z3858⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3987,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1236,Z2083,Z2992⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,Z1406,Z2250,Z3337⟩,⟨⟨(R u78 Z723 78),Z4160,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u78 Z1538 78),(R u63 Z2385 63),Z3704⟩,⟨Z970,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4011,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1277,(R Z2115 u97 97),(R Z3092 u59 59)⟩,⟨⟨(R Z561 u79 79),(R Z4104 u39 39),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1430,Z2270,Z3493⟩,⟨Z795,Z1643,(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨Z1023,(R Z1903 u97 97),(R u56 Z2769 56),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3935,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1113 82),(R u119 Z1987 119),(R u56 (R Z2881 u55 55) 56)⟩,⟨⟨Z401,(R Z4033 u23 23),Z401,Z401⟩,(R u82 Z1334 82),Z2174,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z617,Z4126,Z617,Z617⟩,Z1478,(R (R Z2328 u111 111) u125 125),Z3585⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,(R u98 (R u82 Z2587 82) 98),Z3830⟩⟩,⟨⟨⟨Z139,(R Z3974 u79 79),Z139,Z139⟩,Z1199,Z2052,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1390 u95 95) u123 123),Z2224,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨(R u78 Z699 78),Z4144,(R u78 Z699 78),(R u78 Z699 78)⟩,Z1515,(R u78 Z2362 78),Z3637⟩,⟨(R Z938 u23 23),(R u34 Z1801 34),Z2655,Z3862⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3994 u39 39),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,Z2091,Z2998⟩,⟨⟨Z530,Z4074,Z530,Z530⟩,Z1414,Z2255,Z3382⟩,⟨⟨(R Z747 u31 31),Z4167,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u78 Z1542 78),(R u63 Z2401 63),Z3722⟩,⟨(R u18 Z985 18),Z1852,(R u119 Z2730 119),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z305,Z4015,Z305,Z305⟩,Z1286,(R u34 Z2128 34),Z3111⟩,⟨⟨Z572,(R Z4108 u39 39),Z572,Z572⟩,Z1437,Z2276,Z3500⟩,⟨(R u78 Z815 78),(R (R Z1655 u95 95) u128 128),(R (R Z2486 u111 111) u128 128),Z3774⟩,⟨(R Z1046 u23 23),(R u34 Z1911 34),Z2799,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3961 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2011,Z2921⟩,⟨⟨(R u1 Z417 1),Z4039,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1344,(R Z2193 u59 59),(R Z3228 u125 125)⟩,⟨⟨Z632,Z4131,Z632,Z632⟩,(R Z1494 u95 95),Z2332,Z3598⟩,⟨(R u82 Z902 82),Z1777,Z2610,Z3837⟩⟩,⟨⟨⟨Z175,(R Z3979 u79 79),Z175,Z175⟩,Z1211,(R Z2062 u120 120),Z2969⟩,⟨⟨(R u78 Z498 78),Z4059,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1395,Z2230,Z3321⟩,⟨⟨(R u78 Z703 78),Z4150,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1528,Z2367,Z3644⟩,⟨Z951,Z1824,Z2681,Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3999,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1260,Z2097,Z3015⟩,⟨⟨Z542,(R Z4079 u39 39),Z542,Z542⟩,Z1421,Z2259,Z3460⟩,⟨Z777,Z1617,Z2450,Z3739⟩,⟨(R u82 Z1000 82),(R Z1875 u39 39),(R Z2751 u125 125),Z3902⟩⟩,⟨⟨⟨Z332,(R Z4019 u23 23),Z332,Z332⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z597,(R Z4113 u39 39),Z597,Z597⟩,Z1441,Z2294,Z3524⟩,⟨(R u78 Z819 78),(R u34 (R u1 Z1666 1) 34),Z2512,Z3789⟩,⟨Z1064,(R u98 Z1932 98),(R u127 (R u119 Z2843 119) 127),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3965 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u119 Z1162 119),(R u56 Z2030 56),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4043,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1366 u31 31) u59 59),Z2200,(R u63 Z3265 63)⟩,⟨⟨(R u78 Z650 78),Z4135,(R u78 Z650 78),(R u78 Z650 78)⟩,(R (R Z1499 u95 95) u125 125),Z2343,Z3615⟩,⟨(R u82 Z909 82),Z1789,(R (R Z2620 u55 55) u59 59),Z3847⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,Z2070,Z2978⟩,⟨⟨Z517,Z4065,Z517,Z517⟩,Z1400,Z2239,Z3327⟩,⟨⟨(R u78 Z719 78),Z4155,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1533,(R u78 Z2371 78),Z3670⟩,⟨Z963,(R u98 Z1829 98),(R Z2699 u120 120),Z3880⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4005,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1267,Z2109,Z3085⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,Z1426,Z2266,Z3467⟩,⟨Z785,(R Z1628 u31 31),Z2459,Z3749⟩,⟨(R u82 Z1010 82),Z1892,(R u56 Z2757 56),Z3908⟩⟩,⟨⟨⟨(R Z348 u79 79),(R Z4024 u23 23),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1316 82),(R u98 Z2158 98),Z3177⟩,⟨⟨Z605,Z4117,Z605,Z605⟩,Z1452,(R Z2302 u61 61),Z3560⟩,⟨Z823,(R u98 Z1735 98),(R Z2539 u97 97),Z3806⟩,⟨(R u18 Z1077 18),(R u98 Z1942 98),(R u127 (R u119 Z2850 119) 127),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
