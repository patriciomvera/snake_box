import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2504811 : Store4 := (node (node (node (node (node (lf 90119) (lf 1414163272303001626) (lf 958565) (lf 3424633)) (node (lf 10671595675) (lf 58829979623499) (lf 16175177905) (lf 126454441230366)) (node (lf 100067236446375) (lf 14832804051) (lf 3350935) (lf 15704342595)) (node (lf 11289920815357093109794) (lf 1810525) (lf 3457359) (lf 11289920815357093109794))) (node (node (lf 1269909) (lf 68723570860061) (lf 127558852591782) (lf 3441023)) (node (lf 8117414157133615939732) (lf 893005) (lf 134156727763122) (lf 16241279011)) (node (lf 58827026571307) (lf 47834326425623) (lf 3178789) (lf 14362124374)) (node (lf 7852204085) (lf 105181121517887267174711324) (lf 3244381) (lf 7852204085))) (node (node (lf 47830836387863) (lf 2621500) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 87421510402190) (lf 6510207053) (lf 7852597305) (lf 102266795671606)) (node (lf 7315234859) (lf 6510288983) (lf 3162419) (lf 15369764960)) (node (lf 1396146124410372118) (lf 9298167940976408625308) (lf 3424615) (lf 1396146124410372118))) (node (node (lf 119307817394325) (lf 1630279) (lf 110016382146554406048989228) (lf 126454307012636)) (node (lf 1482925) (lf 133605092925651) (lf 16980549853) (lf 119859250413626)) (node (lf 97318524510375) (lf 52233044189259) (lf 3408193) (lf 131956831289446)) (node (lf 3825541145) (lf 15101305049) (lf 3342701) (lf 3825541145)))) (node (node (node (lf 2617434119) (lf 102816351084699) (lf 2007269) (lf 3187075)) (node (lf 14698127515) (lf 99740291179273090748661770) (lf 64329148555315) (lf 138549069316126)) (node (lf 1384489) (lf 14564368533) (lf 3514795) (lf 117661569302606)) (node (lf 12550840499) (lf 53332555816989) (lf 3195219) (lf 12550840499))) (node (node (lf 1466519) (lf 8389107741) (lf 7047274537) (lf 85772107743256)) (node (lf 1288081172555055126) (lf 13758980237) (lf 8389566579) (lf 11677491246)) (node (lf 58827831861259) (lf 12617996332616565440534) (lf 3309861) (lf 131955757547606)) (node (lf 16443154611) (lf 123709890977949) (lf 3375457) (lf 16443154611))) (node (node (lf 47832447049751) (lf 614467) (lf 130307900137643) (lf 86871887822876)) (node (lf 123705863938201) (lf 7584096333) (lf 206715971502136) (lf 119858981978166)) (node (lf 11611234445) (lf 5973385241) (lf 3359031) (lf 133055940280416)) (node (lf 101167352135830) (lf 6510338079) (lf 3178857) (lf 101167352135830))) (node (node (lf 972865490711134356) (lf 12027736546106338197510) (lf 132507057873101) (lf 138548935098396)) (node (lf 1368103) (lf 16309199059) (lf 139104664395965) (lf 126456320278586)) (node (lf 96768768688270) (lf 12765570287955625000986) (lf 3522881) (lf 133056611369066)) (node (lf 101717107974297) (lf 1859683) (lf 3441009) (lf 101717107974297)))) (node (node (node (lf 2885902347) (lf 102816283967642) (lf 1612345848116297798) (lf 3416479)) (node (lf 120409073901723) (lf 129207314800843) (lf 1666395641519685682) (lf 548899)) (node (lf 11879653543) (lf 52232775721043) (lf 3490077) (lf 15369617486)) (node (lf 133603213631667) (lf 68725987057749) (lf 3490135) (lf 133603213631667))) (node (node (lf 1728691) (lf 139100906021037) (lf 132506789404841) (lf 102264782405656)) (node (lf 88521357615255) (lf 5302214727) (lf 8389566517) (lf 123156980039726)) (node (lf 129204361732267) (lf 118761685926086) (lf 3162411) (lf 14630559834)) (node (lf 12685058197) (lf 121510733389981) (lf 3514795) (lf 12685058197))) (node (node (lf 100615985504407) (lf 1459221260487196738) (lf 129758144315562) (lf 102265050841116)) (node (lf 352291) (lf 1728595) (lf 2072701) (lf 126456051843126)) (node (lf 12684992653) (lf 123709622509769) (lf 3522871) (lf 15705350250)) (node (lf 3825655861) (lf 6376054863) (lf 3359083) (lf 3825655861))) (node (node (lf 1269787) (lf 127008023109831) (lf 130307900154029) (lf 102265185058846)) (node (lf 30239724199943) (lf 16309248211) (lf 2072801) (lf 138550948364346)) (node (lf 132503030849705) (lf 121510733439131) (lf 3227973) (lf 138554706460786)) (node (lf 101717040758936) (lf 106994141370980030466244642) (lf 3359091) (lf 101717040758936)))) (node (node (node (lf 113811198828687) (lf 4094124061) (lf 127008828350631) (lf 3539325)) (node (lf 1279072875734867994) (lf 1679437) (lf 134706483585203) (lf 15033172003)) (node (lf 15637815465) (lf 52232775720983) (lf 3440927) (lf 133054732320846)) (node (lf 1482805) (lf 68725987057693) (lf 3440987) (lf 1482805))) (node (node (lf 12147990677) (lf 1135011022027194524) (lf 59930565173323) (lf 119856968712216)) (node (lf 720663361889681550) (lf 113813078204559) (lf 134706483601589) (lf 128654538260526)) (node (lf 128654538801323) (lf 118211594469526) (lf 3440943) (lf 131956025983066)) (node (lf 30239992635415) (lf 139103322218701) (lf 3309923) (lf 30239992635415))) (node (node (lf 14429708439) (lf 1745101) (lf 68726792478797) (lf 119857237147676)) (node (lf 10773348927599370633250) (lf 63228026216531) (lf 1711436585663037500) (lf 138550679928886)) (node (lf 166029410254886) (lf 123709622395033) (lf 3506491) (lf 16242221170)) (node (lf 3825655849) (lf 1843297) (lf 3539307) (lf 3825655849))) (node (node (lf 32437673615371) (lf 14564270279) (lf 9298240007367613317292) (lf 119857371365406)) (node (lf 100617059377319) (lf 5704933397) (lf 3187075) (lf 15033172035)) (node (lf 63225610018867) (lf 990912328639266970) (lf 3162439) (lf 63225610018867)) (node (lf 33539064487963) (lf 133056612303075) (lf 3309941) (lf 33539064487963))))) (node (node (node (node (lf 548871) (lf 1414163272302936090) (lf 1876195) (lf 3449251)) (node (lf 102815008792731) (lf 58829979639883) (lf 16175145137) (lf 128653464518686)) (node (lf 126455515512999) (lf 16443416787) (lf 3416479) (lf 16107044931)) (node (lf 102816619602099) (lf 53332555817045) (lf 3490127) (lf 102816619602099))) (node (node (lf 1466517) (lf 8389107765) (lf 127008761233574) (lf 3473791)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 1099011914909499570) (lf 16912449571)) (node (lf 58827831877675) (lf 12617996333166656897094) (lf 3195173) (lf 15369683030)) (node (lf 93091568025198314593337364) (lf 123709890978005) (lf 3293533) (lf 93091568025198314593337364))) (node (node (lf 47832447000599) (lf 2621496) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 88521357631641) (lf 7584096335) (lf 7852466233) (lf 12214362166)) (node (lf 7315365933) (lf 53332287348761) (lf 3277107) (lf 126458870415456)) (node (lf 100617327796375) (lf 6510338139) (lf 3457383) (lf 100617327796375))) (node (node (lf 119309428007061) (lf 56630687948871) (lf 110016824868412175078228012) (lf 128653330300956)) (node (lf 1876141) (lf 14430150867) (lf 16980549821) (lf 123157785346106)) (node (lf 97318524510351) (lf 51133398278219) (lf 3440961) (lf 133056342933606)) (node (lf 466985) (lf 15101304993) (lf 3285391) (lf 466985)))) (node (node (node (lf 4764917767) (lf 103366643826858) (lf 1892455) (lf 3219847)) (node (lf 120409073885339) (lf 120410416455883) (lf 64329148424243) (lf 11677319203)) (node (lf 3825541159) (lf 16443482325) (lf 3547567) (lf 119860592590926)) (node (lf 133603213615283) (lf 68725718605909) (lf 3359063) (lf 133603213615283))) (node (node (lf 1728663) (lf 103916399665309) (lf 7584161833) (lf 86871619387416)) (node (lf 157236471259162) (lf 15906611405) (lf 7852679253) (lf 113261375242286)) (node (lf 90067113590792198824411146) (lf 119311441748167) (lf 3326245) (lf 133055269191766)) (node (lf 12685090997) (lf 139103053766869) (lf 3408225) (lf 12685090997))) (node (node (lf 10671562903) (lf 680003) (lf 129207851638955) (lf 10469269532)) (node (lf 123156108132508) (lf 794701) (lf 206715971371064) (lf 123157516910646)) (node (lf 15906218155) (lf 6510288921) (lf 3408183) (lf 138553498501216)) (node (lf 101167352037526) (lf 6376087639) (lf 3211625) (lf 101167352037526))) (node (node (lf 7969822190145161576596) (lf 118211393167559) (lf 132507057873069) (lf 10603487262)) (node (lf 30239724216359) (lf 133605361377491) (lf 1139544861982818492) (lf 128655343566906)) (node (lf 96768768655502) (lf 12765570287955624935450) (lf 3547567) (lf 138554169589866)) (node (lf 101717107875993) (lf 63229100089443) (lf 3457393) (lf 101717107875993)))) (node (node (node (lf 5033385995) (lf 1548349) (lf 1612345848116297766) (lf 3441021)) (node (lf 14698373275) (lf 119860593524939) (lf 1666395090623021106) (lf 13825064995)) (node (lf 12416524455) (lf 48934106587207) (lf 3522845) (lf 126457662455886)) (node (lf 16308953267) (lf 53332555767837) (lf 3539287) (lf 16308953267))) (node (node (lf 945853788618670228) (lf 139100906021021) (lf 1049465172316979368) (lf 10201096216)) (node (lf 88521357615247) (lf 6375989323) (lf 112434676543674628493180980) (lf 11677769774)) (node (lf 129205167038635) (lf 972895731106496662) (lf 3326251) (lf 15369715802)) (node (lf 16443220149) (lf 139103053766813) (lf 3539297) (lf 16443220149))) (node (node (lf 118208171548823) (lf 1679561) (lf 129207784521898) (lf 10469531676)) (node (lf 417827) (lf 50033618231379) (lf 68727329366109) (lf 128655075131446)) (node (lf 15906349229) (lf 123709622509721) (lf 3359035) (lf 16107044965)) (node (lf 3825655849) (lf 6376054815) (lf 3391851) (lf 3825655849))) (node (node (lf 32437673631771) (lf 117661570236615) (lf 9298240007368016167116) (lf 10603749406)) (node (lf 56628540203047) (lf 1744981) (lf 1974497) (lf 13825065027)) (node (lf 131953275011240) (lf 121510733373595) (lf 3260741) (lf 131953275011240)) (node (lf 101716906541208) (lf 133606435250403) (lf 3391859) (lf 101716906541208)))) (node (node (node (lf 11678236815) (lf 8389107771) (lf 127558852821190) (lf 3359103)) (node (lf 103914654638229) (lf 630859) (lf 133605898215603) (lf 1876003)) (node (lf 15637881001) (lf 48934106488855) (lf 3473695) (lf 138552290541646)) (node (lf 4094074931) (lf 68725718556701) (lf 3473755) (lf 4094074931))) (node (node (lf 954862087519273109) (lf 21475328056) (lf 59930565173291) (lf 123155503644696)) (node (lf 87971601793174) (lf 13893189830) (lf 1103514964915290292) (lf 131953073193006)) (node (lf 128655344107691) (lf 1777753) (lf 3457327) (lf 133055537627226)) (node (lf 1396146674501828646) (lf 123709890863261) (lf 3342691) (lf 1396146674501828646))) (node (node (lf 14429905047) (lf 1876173) (lf 68726792478765) (lf 123155772080156)) (node (lf 1417385) (lf 12470404365078758056002) (lf 1711436585662906428) (lf 12482797626)) (node (lf 20267261994) (lf 1008925627771322520) (lf 3522875) (lf 16912449637)) (node (lf 3825655833) (lf 53332690051161) (lf 3178861) (lf 3825655833))) (node (node (lf 50029859659787) (lf 15638012103) (lf 1974385) (lf 123155906297886)) (node (lf 127005338443943) (lf 6241853525) (lf 3227907) (lf 827459)) (node (lf 63225878454323) (lf 120960977617050) (lf 3211591) (lf 63225878454323)) (node (lf 33539064422427) (lf 827491) (lf 3252619) (lf 33539064422427))))) (node (node (node (node (lf 548875) (lf 1414162721943142426) (lf 1908965) (lf 3473785)) (node (lf 120407194837147) (lf 58829979607051) (lf 132506990739632) (lf 131951999451166)) (node (lf 126456052383911) (lf 14832836821) (lf 3449251) (lf 16241279043)) (node (lf 12282405043) (lf 53332555817037) (lf 3539279) (lf 12282405043))) (node (node (lf 1728661) (lf 4094009373) (lf 1908841) (lf 3506559)) (node (lf 1302559) (lf 14832738507) (lf 133605831098546) (lf 100067235512366)) (node (lf 58827831894059) (lf 12617996333166656897046) (lf 3227941) (lf 126458199326806)) (node (lf 12416622771) (lf 123709890977997) (lf 3211615) (lf 12416622771))) (node (node (lf 30238650327047) (lf 21475328056) (lf 130307900334283) (lf 133051108442136)) (node (lf 123705863954589) (lf 794703) (lf 7047159865) (lf 113261912113206)) (node (lf 11879686315) (lf 5973401625) (lf 3326259) (lf 128657893703776)) (node (lf 828762948696850582) (lf 6510338135) (lf 3506535) (lf 828762948696850582))) (node (node (lf 119309428072601) (lf 56630151012359) (lf 110016824881924623227781164) (lf 131951865233436)) (node (lf 1876149) (lf 133605361361107) (lf 16980484285) (lf 12483076154)) (node (lf 96218744414351) (lf 52232909905995) (lf 3473729) (lf 138553901154406)) (node (lf 466969) (lf 15101272225) (lf 3375473) (lf 466969)))) (node (node (node (lf 4765048839) (lf 103366643826842) (lf 57731273482311) (lf 3375485)) (node (lf 12550660251) (lf 129206509478091) (lf 1666395641519816786) (lf 12214255651)) (node (lf 7046766631) (lf 16443416725) (lf 3383707) (lf 123159127523406)) (node (lf 16308936883) (lf 68725718605901) (lf 3408215) (lf 16308936883))) (node (node (lf 1466523) (lf 139100906021045) (lf 13282160193960349040680) (lf 95667712540696)) (node (lf 157236471259158) (lf 15906480269) (lf 7852679221) (lf 117659421818926)) (node (lf 90068884478223274941366282) (lf 119311441649815) (lf 3211559) (lf 138552827412566)) (node (lf 12416622741) (lf 121510733455517) (lf 3440993) (lf 12416622741))) (node (node (lf 12282175639) (lf 811075) (lf 129758144512202) (lf 95667980976156)) (node (lf 123156108116120) (lf 925773) (lf 206715166064696) (lf 12214640694)) (node (lf 12685025453) (lf 123709622509781) (lf 3424567) (lf 15436914790)) (node (lf 100617260679318) (lf 6376087631) (lf 3260777) (lf 100617260679318))) (node (node (lf 972878684850667668) (lf 127007486189767) (lf 139104127639757) (lf 95668115193886)) (node (lf 56628003282983) (lf 14698602707) (lf 3129438) (lf 131953878499386)) (node (lf 96218677297294) (lf 12765570287405265141786) (lf 3178821) (lf 133057014022256)) (node (lf 101717040857256) (lf 106993846205060452603936802) (lf 3482023) (lf 101717040857256)))) (node (node (node (lf 5033517067) (lf 4094124085) (lf 1612345848116068390) (lf 3473789)) (node (lf 1286173) (lf 128656686547147) (lf 134706483716307) (lf 14362001443)) (node (lf 15637749927) (lf 48934106587159) (lf 3359007) (lf 128656685744206)) (node (lf 16308986035) (lf 68725987057741) (lf 3359067) (lf 16308986035))) (node (node (lf 29139004497941) (lf 139100905906333) (lf 1080992018976014504) (lf 113259898847256)) (node (lf 88521357582479) (lf 6375989319) (lf 139104664576213) (lf 15369355310)) (node (lf 129205167055019) (lf 118761685926038) (lf 3359023) (lf 126458467762266)) (node (lf 16443154581) (lf 139103322218709) (lf 3162467) (lf 16443154581))) (node (node (lf 118209782161559) (lf 1745097) (lf 1941613) (lf 113260167282716)) (node (lf 811043) (lf 63227757764691) (lf 68727329366077) (lf 131953610063926)) (node (lf 15906218125) (lf 119311441666201) (lf 3391803) (lf 16108003440)) (node (lf 3825655833) (lf 6375989279) (lf 3441003) (lf 3825655833))) (node (node (lf 50029859676187) (lf 126457663258823) (lf 8855504637150434525356) (lf 113260301500446)) (node (lf 56628003266567) (lf 5973385299) (lf 16913400032) (lf 14362001475)) (node (lf 1466419) (lf 120410684874907) (lf 3293509) (lf 1466419)) (node (lf 1531963) (lf 128658297356515) (lf 3424627) (lf 1531963)))) (node (node (node (lf 13825720463) (lf 68723570860085) (lf 127558852821158) (lf 3383707)) (node (lf 121508719763613) (lf 6241755211) (lf 134156727894226) (lf 15704342563)) (node (lf 1400875) (lf 52232641470535) (lf 3490079) (lf 119861129461846)) (node (lf 7852171315) (lf 68725718491165) (lf 3490139) (lf 7852171315))) (node (node (lf 1237015) (lf 21475328056) (lf 1630362445917470794) (lf 15369175064)) (node (lf 87971601793166) (lf 13893189774) (lf 1135041811574325428) (lf 133052584837166)) (node (lf 1417261) (lf 53332287348821) (lf 3506479) (lf 138553095848026)) (node (lf 1396146674501828630) (lf 139103322218653) (lf 3359079) (lf 1396146674501828630))) (node (node (lf 118209782210711) (lf 1876181) (lf 68727060930637) (lf 10469810204)) (node (lf 1482921) (lf 12470512453668838203458) (lf 1711436585126035516) (lf 113262180548666)) (node (lf 20267261990) (lf 1794139) (lf 3350935) (lf 16913309820)) (node (lf 3825639449) (lf 6510321753) (lf 3244397) (lf 3825639449))) (node (node (lf 50031738740763) (lf 15638143177) (lf 7584194665) (lf 10604027934)) (node (lf 127005875314855) (lf 7852499029) (lf 3285391) (lf 1876035)) (node (lf 63225878470707) (lf 120960977551514) (lf 3162443) (lf 63225878470707)) (node (lf 32439015923739) (lf 860261) (lf 3375481) (lf 32439015923739))))) (node (node (node (node (lf 1161964990027087878) (lf 103916399648939) (lf 1941733) (lf 3539321)) (node (lf 12550643867) (lf 99739700883462732043010058) (lf 1990771) (lf 133051511095326)) (node (lf 126456052433063) (lf 16443449557) (lf 3482023) (lf 16912449603)) (node (lf 133602945179827) (lf 68725987057755) (lf 3162451) (lf 133602945179827))) (node (node (lf 1269911) (lf 8389107757) (lf 7584161895) (lf 3539327)) (node (lf 157232243359766) (lf 15906480331) (lf 2007157) (lf 102266258800686)) (node (lf 58827026554891) (lf 12617996333166656798742) (lf 3260709) (lf 128657222615126)) (node (lf 12685058227) (lf 139103322218715) (lf 3318163) (lf 12685058227))) (node (node (lf 47830836371463) (lf 581699) (lf 130307900334251) (lf 138548666662936)) (node (lf 123705863954585) (lf 925775) (lf 206715971502168) (lf 117659958689846)) (node (lf 12684992683) (lf 6510288981) (lf 3391797) (lf 131956428636256)) (node (lf 101167352135846) (lf 6510338127) (lf 3539303) (lf 101167352135846))) (node (node (lf 828750302635278484) (lf 12027664488512300269574) (lf 139104396091627) (lf 133051376877596)) (node (lf 125356406571176) (lf 14698586323) (lf 16980353213) (lf 15369453626)) (node (lf 96768768688294) (lf 12765570287955625001034) (lf 3506497) (lf 131957099724906)) (node (lf 3825541145) (lf 123709823844512) (lf 3408241) (lf 3825541145)))) (node (node (node (lf 335897) (lf 103366643761306) (lf 57731273482279) (lf 3391869)) (node (lf 14698143899) (lf 129207314784459) (lf 1666395641519816754) (lf 12482723875)) (node (lf 7046897705) (lf 1761367) (lf 3244315) (lf 13825253454)) (node (lf 12550856883) (lf 68725718605853) (lf 3424599) (lf 12550856883))) (node (node (lf 1728667) (lf 103916399599773) (lf 132506789404873) (lf 100065759117336)) (node (lf 1288081172555055126) (lf 1695823) (lf 8389566549) (lf 119858445107246)) (node (lf 102816082665643) (lf 118211661586583) (lf 3326247) (lf 123159932829786)) (node (lf 16443187381) (lf 139103053766861) (lf 3490145) (lf 16443187381))) (node (node (lf 14429659287) (lf 630851) (lf 129758144512170) (lf 100066027552796)) (node (lf 319523) (lf 925793) (lf 1693417238545760312) (lf 15369420854)) (node (lf 15906250925) (lf 119311441764505) (lf 3473719) (lf 15704342629)) (node (lf 1515577) (lf 6376087583) (lf 3309929) (lf 1515577))) (node (node (lf 972878685320454294) (lf 127008023060679) (lf 139104127639725) (lf 100066161770526)) (node (lf 56628540153895) (lf 16309215443) (lf 2072817) (lf 133053390143546)) (node (lf 132503030849709) (lf 121510733439179) (lf 3195205) (lf 138554572243056)) (node (lf 101717040857240) (lf 106994141352965631956762658) (lf 3539313) (lf 101717040857240)))) (node (node (node (lf 13691617421) (lf 4094124077) (lf 1612345298024710182) (lf 3506557)) (node (lf 10478164998020038606868) (lf 128657491853515) (lf 134706483716275) (lf 14630469667)) (node (lf 12416589993) (lf 52232775721031) (lf 3408159) (lf 131955220676686)) (node (lf 1089973376620331187) (lf 53332555702301) (lf 3391835) (lf 1089973376620331187))) (node (node (lf 10537345173) (lf 1135011022429913260) (lf 1925227) (lf 117657945423896)) (node (lf 87421577519247) (lf 1504253957890457670) (lf 139104664576181) (lf 126455514972206)) (node (lf 102266259734699) (lf 118761685827734) (lf 3408175) (lf 128657491050586)) (node (lf 1499191) (lf 123709890928797) (lf 3260771) (lf 1499191))) (node (node (lf 12282224791) (lf 1876169) (lf 68727060930667) (lf 117658213859356)) (node (lf 434217) (lf 63228026200147) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 1433647) (lf 123709622493337) (lf 3473723) (lf 16241279077)) (node (lf 466999) (lf 105784551419033653416149022) (lf 3457387) (lf 466999))) (node (node (lf 50031738724379) (lf 126458200129735) (lf 9298226494919463764140) (lf 117658348077086)) (node (lf 88858040197222780681601030) (lf 6241820755) (lf 3162371) (lf 14630469699)) (node (lf 32439284441139) (lf 120960977617098) (lf 3342661) (lf 32439284441139)) (node (lf 33539064487979) (lf 133056343867619) (lf 3539315) (lf 33539064487979)))) (node (node (node (lf 13825851535) (lf 68723570860077) (lf 1044962122311188646) (lf 3408255)) (node (lf 8117288054694580748428) (lf 761933) (lf 134156727894194) (lf 16107044899)) (node (lf 32438747504683) (lf 52232641470487) (lf 3522847) (lf 123159664394326)) (node (lf 4094107701) (lf 105180088500219139439820828) (lf 3539291) (lf 4094107701))) (node (node (lf 30238650343447) (lf 21475328056) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 87971601760398) (lf 13893157006) (lf 7852597337) (lf 138550143057966)) (node (lf 4094009387) (lf 5973401685) (lf 3522863) (lf 15033213024)) (node (lf 1396146674501730326) (lf 9298154428528259072156) (lf 3408231) (lf 1396146674501730326))) (node (node (lf 1253401) (lf 125358554317000) (lf 68727060930605) (lf 15369207836)) (node (lf 1876137) (lf 120410953392339) (lf 16980549869) (lf 117660227125306)) (node (lf 166029410254886) (lf 52233044189267) (lf 3375425) (lf 128658296356966)) (node (lf 466997) (lf 1585320401457348696) (lf 3309933) (lf 466997))) (node (node (lf 10404369013426366930954) (lf 1663051) (lf 202317723697256) (lf 15369224222)) (node (lf 127005875364007) (lf 14564368595) (lf 3326211) (lf 15435874371)) (node (lf 11289668611578937106466) (lf 120410617757850) (lf 3244363) (lf 11289668611578937106466)) (node (lf 1414163272303001642) (lf 893029) (lf 3408249) (lf 1414163272303001642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a3b9c2eb0661 0xbbc198477587fe 0x97c3bcc26b0eef 0x18742de477b851a) (w 0x1dfe30e85148efb 0x1e0e05487818abe 0x12543c2c04f0669 0x9ac12f828d089a)) (q (w 0xcec26f8409096a 0x1e2621387428f0f 0x157a3c5c34b0c7d 0xd2c321478d8c3a) (w 0x1f4054478f8e8e 0x132428386048f23 0x10440eb86058b86 0x15a23c9c7430d96))) (q (q (w 0x1e5612185698a16 0x10440eb87978b8e 0x1e4c1a5863f0c5e 0x1e2e3c587428f27) (w 0x147412185090acd 0x1e2c21387928f33 0xcd43c3878f00b6 0xa3422683e9092a)) (q (w 0x984138826b04be 0x13c427784a70812 0x1e1e19d84b509be 0x18023c9c0710419) (w 0x1e762b1879b8c06 0x1e86121879f8992 0x17a630086030bd1 0x1dde19d87870eed)))) (q (q (q (w 0x2a43c3c07d0dc5 0x9c33d820d079e 0xf4148872f00b2 0x1e9628586068f47) (w 0xa43d1851f0996 0x106a3d1c1e5094e 0xbbc19c47a787e6 0x18ec27187a30f53)) (q (w 0x1e8e15d84f10eee 0x97a3d5c04f0671 0xa343bd87ad86aa 0x10243d58495089a) (w 0x14d23bdc4b509be 0x1dfc2fe47ab8c3a 0x180430185ac8f5f 0x109c0f284ce8f63))) (q (q (w 0x131a3d9c6810c56 0xa425247b5884e 0x1ee617783390f6f 0x14243ddc62509d9) (w 0x1efe05687bd8a3a 0x186c27647c18792 0x1f162fe87c38a1a 0x19e434287b30786)) (q (w 0x18742fe47b38f82 0xf402c87b28f83 0x1ee41f984950672 0x1dec15d87a30522) (w 0x1dee3bb84ef094e 0x186a3d1c61d0b51 0x13b42d487b38c3a 0x1f1e3be85fc8f73))))) (q (q (q (q (w 0x1f2621387b50822 0x1d823e5c61d0aa5 0xb3c34247cd859e 0x14142b182428f9f) (w 0x1f4e26587d18c02 0x129c3e486d503ae 0x9c413084ef0f9a 0xa3426f844d07d2)) (q (w 0x1f36204826b04be 0x170a3eac6030ac5 0x1f6620b87d78a0e 0x44c07381310205) (w 0x16c3edc1cd0392 0x137c22882710f9a 0x1024135825f051a 0x1d1c3e487428f9b))) (q (q (w 0x11341f484970f9a 0x9c4135825f051a 0x10243bb877b04c2 0x137c27884ef094e) (w 0x1ed23bbc4b7096a 0x64c080477b8f8a 0x45407381310f9b 0x1f7613684230836)) (q (w 0x12dc253877b0e4a 0xf0c22784ef0e52 0x1ddc38f82910e3a 0x1134146825f09e2) (w 0x1f7e20484b509be 0x73c29f87a5099d 0x1ab408081c902be 0x45421280e70262)))) (q (q (q (w 0x9b4211841b01d2 0x133e08e84a70812 0x1c923d2c7b30bf9 0x129401584cf0ef6) (w 0x1ca425b84a70fbe 0xa3412f844f09de 0x1c741e18409096a 0x1ddc38f844d0522)) (q (w 0x1322267c4f109be 0x186c0eb850d0bfa 0x1f6c3d9c4ed0d8e 0x129c204840b084e) (w 0x14d63c685348fbf 0x73c356815f0486 0x454073806d0262 0x9b4211841b01d2))) (q (q (w 0x9401587df0e4a 0x13bc39484b70932 0xa3412f844f023a 0x1c741e18409096a) (w 0x1ddc38f844d0522 0x1eca24cc4f109be 0x1f042a447b38326 0x1c9421387b28f83)) (q (w 0x18dc24c84a50fba 0xf0c267833b0696 0xa44146871d04be 0x129c204844d089e) (w 0x13c438f84b7096a 0x13bc26f87770e52 0x133e14883768933 0x1ece0eb87c50991)))))) (q (q (q (q (q (w 0x1ebe26487af0151 0x19dc0f286df00fa 0x9c02b8637041a 0x1f7e1e1803d009a) (w 0x73c3f0c6050825 0x1f7c0e681c901d2 0x1c741e187b30d8e 0x125c3928427099e)) (q (w 0x12641f483f3092a 0x129c3bb871f0e52 0x138c27084f109de 0x1dde13082ba8933) (w 0xaea3d9c1cf0391 0x45421a47df84e2 0x13c416787448fc7 0x126627784990ece))) (q (q (w 0x1f9602681930391 0x1d1427782cf0ecd 0x10640e647e789e2 0x147a3f4c193094a) (w 0x17ec2ee47eb8a16 0x5b2231c4630a4a 0x3cc0ac4525826a 0x1fbe0c881c88fdb)) (q (w 0xa441bb84950899 0x1ce224ac4e109be 0x1eac2f247f1859e 0x1ce41c486648fe7) (w 0x7240e787a08feb 0xac07381310202 0x108c2528425022a 0x97c13687dd0836)))) (q (q (q (w 0x10241f9844d051a 0x137c25b84b5094e 0x1fde0c987da8fbb 0x18fc36887f9809a) (w 0xd043e981e503ae 0x13c425384090e86 0x1f6a3fdc7dd096e 0x1fe432147fd809a)) (q (w 0x7940eb82cf0daa 0x1f7425b84ef0812 0x14ec2f6851a8ff3 0x200610c86648fff) (w 0xc8a401c3c509d9 0x9c05e480584c2 0x186c4014807817e 0xd0426585fd0a1a))) (q (q (w 0x1fe625387f91007 0x20260ca808d0419 0x18ec365804b0fed 0x1ed4264834503ae) (w 0x13b430d850d0bfa 0x1e2425b84a70812 0xf2c27784f10e8e 0x18ec3fe86ca8fef)) (q (w 0x8141a281d702ea 0x17f42aa87b50992 0x186c30f850d0a06 0x129c204807d09da) (w 0x1eba3fec3cb023a 0x1f6c36581d70092 0x6541068071004e 0x1fdc33d87fd0dc6))))) (q (q (q (q (w 0x1d1c3c4872f0796 0x13bc25384090ff2 0x125425b84e309e2 0x19c23d7c7fb0fba) (w 0x1bb23edc66d026a 0x1fde37187dd859e 0x73c3e947f989de 0x132a3fdc0570392)) (q (w 0x1b540eb87c58f8a 0xf1416783410ff6 0x71c36547fb894e 0x104c0e781d701d2) (w 0x14142fe85c10992 0x13b430d86210a1a 0x1d0c3c4872f0796 0x13bc25387fb0e8e))) (q (q (w 0x137c22783e909e2 0xdb418984108ff7 0x17f42cb85c10f6a 0x188428685030a0a) (w 0x1f4276861b0c3e 0x1e24397867b0796 0x722189c7470e86 0x3a40e647fd809a)) (q (w 0xf14055480b882e 0x1ff436a480d80fa 0x73c0f281d70c86 0x145428685fd0996) (w 0x1ce43428341101a 0x13c42778313059e 0x9fc10587fb0fee 0x11441f483f3092e)))) (q (q (q (w 0x13bc25387af089e 0x137c24c84e309e2 0x5aa189c7e7092a 0xf1438e44958032) (w 0x23c1bd44978786 0x1c7c1e5872e8933 0x1f40554497892e 0x108408d81c68a2b)) (q (w 0xf2433c47af81fa 0xf3c33d47e78786 0x56a3fbc7e70e5e 0x18242a047fb824a) (w 0x1ff602e80c08a83 0x1272406c1d70375 0x203e1708335060e 0x12f2408c21b0479))) (q (q (w 0x14d44084813835e 0x87426c481582b2 0x10ac23f48178962 0x17a62f4847e9033) (w 0x115c213881b899a 0x1e4e1098792903b 0x15c240fc7cb0abd 0xe7c12885a10bf6)) (q (w 0x208607f841c873f 0x208e12087810159 0x209630786110b55 0x1b12413c0c90cf5) (w 0x1832414c6a50032 0x16c42d7482b8a1a 0x1602417c567105b 0x16c42c145818bda))))))) (q (q (q (q (q (q (w 0x1416282854c8b07 0x153630786110ac1 0xf2c33c48318482 0x20d630e85949067) (w 0x18442aa48378b52 0x1b8241dc5171073 0x183241ec0870112 0xf2c396483f906a)) (q (w 0x14042bb48418e7a 0x211629582511087 0x97a423c62109d9 0xdf21dcc3b9076a) (w 0x1eb2424c3af0516 0x6438547ad869e 0xf4438e484b8d5e 0x141c29d484d879a))) (q (q (w 0x21462b2815d109f 0x214e1e383d10e3d 0x1ac242ac04b0175 0x1ab242bc70d0032) (w 0x215c1e287090032 0x1ab41e286b090af 0x1a241e9872c90b3 0x19d41e9870890b7)) (q (w 0xf541e8867690bb 0xf2c364485d90ba 0xf0c399485f8d8e 0xf0c39e48618e82) (w 0x18742a448638e96 0x219e3e081be90cb 0x157a434c79d0995 0x21b60df886b90ca)))) (q (q (q (w 0x1464437c6030b1d 0x21ce30e858a90e3 0x141428c48758bfa 0x21e62f6862290ef) (w 0x14fa29dc4ed0a76 0x21ee0ae853f8a16 0x73243ec1d70d8d 0xebc12f487f81fe)) (q (w 0x1b2c1a086c6875f 0x220e43985a89103 0x1472442c6110c1d 0x75c36545098a12) (w 0x60427e8542910f 0x1c8c07341818a4e 0x22262b6825089fb 0x14aa445c75d01cd))) (q (q (w 0x82a280c0d90a02 0x4bc295c20f005a 0x223e0468854911b 0x22461e983c50cf5) (w 0x100c449c409093d 0x225e4178240912b 0x226637183c50dbd 0x91244dc2ed0669)) (q (w 0x64060486d90da 0x227e01681c8913b 0x118c06c48a18176 0x228e02c80ba88c7) (w 0x902452c3f3089d 0x23c05d48a790a2 0x22ae30885969153 0xfcc252458d8b1a))))) (q (q (q (q (w 0x22be13882be915b 0x108228dc5810a35 0x1b2a458c0fb0862 0xf4c35648b390da) (w 0x6c15f48b58cda 0x19fc1e98722916f 0x1aac1ea866c9173 0x20ce41986769177)) (q (w 0x20cc1e983cf0e39 0x22f607f816c9067 0x22fe10d82190cd1 0x13b4120878d0c35) (w 0x1982460c2290f1b 0x1bba461c6e90432 0x1afa462c6670432 0x1052463c64d0452))) (q (q (w 0x1e6405648c9884e 0x1c7c1e486769197 0xf2434048919122 0xfac34148cd8e86) (w 0xfac3a248cf8d0e 0x233c1e4874911a3 0x19fc1e4874091a7 0x196c03a872e91ab)) (q (w 0x100c204849c91af 0xd3c171833491b3 0x18962d8862491b7 0x63c0e448dd8a3a) (w 0x17aa470c04d11bf 0xd0435645eb8a0e 0x1d2c1c7872e91c7 0x54c22848e58cb6)))) (q (q (q (w 0x18742e848e7828e 0x7ba474c5fd0ba3 0x90a0f7c1f101ba 0xb441bf41f190a2) (w 0x3cc0f848eb84fe 0x23be2af824291db 0x1fcc23f48f18a1a 0x17d630185f48fe7)) (q (w 0x2ea479c61d0be1 0x23de02988f58186 0xf1c1e188ed1095 0x23ee2a6823e91f3) (w 0x23fe11488fd89b6 0x174430649018732 0x152a482c43d1207 0x17c2483c5f30c22))) (q (q (w 0x88424784db1056 0x17f4266482b82fa 0x242e3e585fc9213 0x83223bc40708ed) (w 0x17fa486c1a50356 0x132426b890f910a 0x8fc40f82009223 0x245610886de9227)) (q (w 0x245e38683cd0e5d 0x148448cc60909ed 0x49c48dc0d9000e 0xd2c26541218242) (w 0x2476109820c824f 0x6f248fc6110be5 0x6f2483c48f120e 0x17f42a584cb0632)))))) (q (q (q (q (q (w 0x17c42f9850d0a06 0x6f43e084ca8a07 0x140c248831f0622 0x140e092815e863f) (w 0x17c62f986110b7d 0x902010c02100cd 0x12a434445f38abe 0x248e11482409243)) (q (w 0x24960ad85350481 0x5d40e249278436 0x13e427b80069253 0x13e641c85be89ef) (w 0x1242495c8850bcd 0x1f04266492d8952 0x23c42a4492f837e 0x4ea498c1bf11e3))) (q (q (w 0x86c1204933828a 0x24de41884da926b 0x6f21e0c3010781 0x274066493991e2) (w 0x207e40f82029277 0x240249ec1d70d49 0x12a41e3865503ae 0x1d241e38718927f)) (q (w 0x1b2c1e386c49283 0x1c6c1e3874a9287 0xf0c1e3870a928b 0x5f41024917922e) (w 0x142e285855a928f 0x25261cc822109b5 0x49a4a5c1d50c6d 0x100c1fb412783b6)))) (q (q (q (w 0x25363e5860c87ef 0x141c2a7494f8402 0x8844a784da8a0f 0x5f404088e50cb6) (w 0x1fdc3a5808d0dc6 0x474101454f80e2 0x1436286816d0aa6 0xc7a2a9c2c70e8d)) (q (w 0xf14384431f8952 0x125c148894f8e1a 0x75c121495190a6 0x2556167871692a7) (w 0x13324abc1d703e1 0xf2433a4959884e 0xf5433d495b878e 0xa444adc95b0e1a))) (q (q (w 0x864489495d8fee 0xf2431d495f82fa 0x2cc15e49618c56 0x1b2c1e4866e92c7) (w 0xebe1d583ae92cb 0x23c1bf496786ee 0x25ae4aa870c92d3 0x56a4a7c853129d)) (q (w 0xbb41bf47f38fe6 0xac05d496d8126 0x8fc43581bc92df 0x1eb4027833292e3) (w 0x1ac41e4866c8667 0x25d6049837a92e7 0x25de3a283c90d05 0x155c2ebc5ed0bad))))) (q (q (q (q (w 0x4944a384430aaf 0x5a24bcc7490dc6 0x5a24bdc147029a 0x141c2e1497d8222) (w 0x25fe20b81bb0a0f 0x13e620b84f9128d 0x155e22085570405 0xafa2e9c6110ba5)) (q (w 0x142c0ff498184da 0x26161d7837c9307 0x8fa4c3c0cd0175 0xf0c37147d58faa) (w 0x23c04689898dc2 0x2636167876c9317 0x263e3a183c30e69 0x26463a283c30e6d))) (q (q (w 0x15b42c3c6090b0d 0x265612882db1327 0x15b42bec6090af9 0x1c6a4cbc251050e) (w 0xa441bf49998952 0x26761a284cc9337 0xdf24cfc45709b9 0x268e1bb89a1805e)) (q (w 0xdf41bf83e312dd 0x97a4d3c08f134b 0xce419a826b069a 0xcd413c82749353) (w 0x9ac19b49ab8672 0x7ca4d7c351135b 0xbac1bf49b1835e 0x26d630185c09367)))) (q (q (q (w 0x7224dbc3e50175 0x97a4dcc1030226 0xe941bb49bb874a 0x26fe182825e937b) (w 0xcd24e0c0190579 0x27161bd89c3804e 0x1644e3c08f0181 0x272e13c83349393)) (q (w 0x97a4e6c2a50931 0xcd24e7c34d06a2 0x36c0f949d1805e 0x2756180825e93a7) (w 0x2ea4ebc3a31375 0xbc05d49d987c6 0x276e1f083e3066a 0x2f24eec3450995))) (q (q (w 0x141c0df49df87c6 0x241426e4507882a 0x27862eb8440920b 0x40a4f1c1010839) (w 0x26e40e649e58226 0x1cca4f4c02d13cf 0x15b24f5c711079a 0x246612880071232)) (q (w 0x13a627481b30979 0x27b636483cd0d89 0x27be31a83cd0c71 0x1c224f8c1910399) (w 0x27ce426870b0796 0x27d639183d10e21 0x3624fbc1910421 0x242c4ac4845908a)))))))) (q (q (q (q (q (q (q (w 0x1c541e8872693f3 0x1aac1e886ac93f7 0x1ca41e8871693fb 0x1b7c1e586e093ff) (w 0x1c941e587349403 0x1ab41e586ae9407 0x18dc1e58638940b 0x1a940ea862c940f)) (q (w 0x754079863e9413 0x28260de81c11412 0x282e39483cb0e71 0x1ac21fac40307e9) (w 0xf7a506c6ab078e 0x44c0734897912e 0x7240e681ab0266 0x283e0c8820d0422))) (q (q (w 0x1aea508c2eb0669 0x28563558a13858e 0xdec50bc30b0939 0x31c4474a1985ca) (w 0x286e14882ba911f 0xfcc35b82630d56 0x272c19c4a1d84c2 0x6060c080d89397)) (q (w 0x128419a83070979 0xdfc152837a943f 0xf4c02080a89443 0x28960c884a49447) (w 0x722513c41907ed 0x184428b4185830a 0x1f1625487c49453 0x187a3dcc7b907bd)))) (q (q (q (w 0x13b41b38a2b9156 0x28be1e18387145b 0x2b2518c29506ed 0x8fa519c1bd10ee) (w 0x21a411f4a358452 0x28de048820c90d3 0x7f622181fd0925 0x165a51cc4570879)) (q (w 0xb4c48c45979452 0xd641ab825e85a7 0x28a60f282429233 0x28ee141807506d5) (w 0x28f630e85e508fd 0xce251fc0730151 0xc4c2504a4184e2 0x25f64be816c8627))) (q (q (w 0xf7a521c4f10471 0x23740554837906e 0x11b422648dd89da 0x127a523c28d148b) (w 0x68411f4a498322 0x292e11184d90446 0x12e4073846b0869 0x293e16186b0949b)) (q (w 0x294625381750941 0x6f2529c213041d 0xe1c35f487790ee 0x119c16186ba94ab) (w 0x14740574a578d7e 0x10c420e40af8b62 0x15dc128451d81fa 0x1ee41c38a568aef))))) (q (q (q (q (w 0x119c52a83de94af 0xb0c30e86bb0b52 0x18942c84a558b16 0x1ef43c8462589da) (w 0x18442d583de8f7b 0x16ae1c384d70c1e 0x1ee252cc61f09d9 0x16ac35f4a5b8732)) (q (w 0x1ee22d5c4a7096a 0x184430f4a5d870e 0x297e276861f8c1e 0x1afc1c38a6189ae) (w 0xcd2531c4a7096a 0x299e1838a6580b6 0x21e627688790b85 0x1aec2138a698822))) (q (q (w 0x29b602a862c94d7 0x299e53381930941 0x1284537c0290669 0x11541e18a6294e3) (w 0x29ce49e84c894c7 0x10442de861d0bfa 0x109c0a5845307d2 0x1ac427986bb08f2)) (q (w 0x12d4198826114c6 0x96435a84a7060e 0x1f1c2664a638d6e 0x1adc35d84270822) (w 0x15263d1854894eb 0x8fc3d1c54d09b9 0xe1c0ca86a70436 0x98453a84670d7e)))) (q (q (q (w 0xa40ed84550672 0x1a9419d834f0c5a 0x298c24e83e90942 0x29e631184ec94ef) (w 0x29ba535ca6b0d6d 0x299c53184a114ee 0x13c435f4a778d5e 0x29f601489a894f7)) (q (w 0x298c2508a770d62 0x1abc12c86b514ce 0x299e10d86a694c7 0x298c53bc2770575) (w 0x295e1e68a5694c7 0xcc419d89cf0d62 0x1aea53fc2590d6a 0x16c42c84a81859e))) (q (q (w 0x13b430f84dc8b23 0x295e4718a569507 0x109c2088a3d0b79 0xb1c27986ba950b) (w 0x29fc52b86b1150f 0x1abc53186ab04ea 0x814285862694af 0xb4250420589da)) (q (w 0xdfc1bb830b14c7 0x11542d54a5794ae 0x1aea53fc445093a 0x1adc2798a898ef6) (w 0x1abc2538a7f0d62 0x135a53fc445093a 0x186c1c7861d0c1a 0x55405184ed0c9a)))))) (q (q (q (q (q (w 0x13cc23c802d02a6 0x1ac435f84550d6a 0x1abc5028a7f11c6 0xc3425384a504b2) (w 0x111424e84b50616 0x29fc016837a94ff 0x1294183830b14de 0x111652b8445093a)) (q (w 0x295e2d985691469 0x30c1ef893d0c9a 0xb0c3554a7f8176 0x2a362b585509517) (w 0x76c27681bd0c4e 0x2a1c3554a8f8086 0x13b451e861a9523 0x293e52786aa947b))) (q (q (w 0x109c2f4c5e90f69 0x13b430f84d89527 0x16c430b84dc8c3f 0x88410045af8b5e) (w 0x13343ea86008c2f 0x3f40e086a48fab 0x39c218841d01d2 0x152c16186bb08d6)) (q (w 0xe1c26b860f0c22 0x152e01e84550d6a 0x293420e81c30201 0x13cc23c41c387e6) (w 0x152c35881c301b6 0xcc419a82710d56 0x12e425386b504b2 0x1afc2528175060e)))) (q (q (q (w 0x11141f9849d096a 0x29343e6841c8387 0x16aa2a5c3f301b6 0x11e427986b111c6) (w 0x1abc0e18a050a96 0x129435a825908aa 0x11141f9849d096a 0x152e0168a188387)) (q (w 0x11141f984a50386 0x9d613a83308387 0x2a2a222c33b0661 0x65409b45ab94ee) (w 0x114c1f48a848c1f 0x1f3635b86bb0c1e 0x18742fe81c714e5 0x37420881030b7a))) (q (q (w 0xfa440984bd084e 0x1f3425084a5094e 0x1aec35a82bb04c2 0x11a42388a150d6e) (w 0x1ad412f82a708da 0x1aaa2dec4550386 0xddc35747cd858e 0x12943078452942b)) (q (w 0xa9c23885bd07e6 0x70e35a81c304be 0x1aec2dec2cf0d61 0x98c52a83228c1f) (w 0x1ab44718a770d56 0x183c234825f05c2 0x1adc0e182d10d6a 0xf7a526c6b10786))))) (q (q (q (q (w 0x187452ac5a911c6 0x1afc1c383670b2a 0x97c1708a8108ce 0xf0c526827f054e) (w 0x1ac40e182d10d6a 0x2a602480a888cf 0x11a435d82eb0b55 0x1abc172825f054e)) (q (w 0x1ac435a81c308ce 0x16d4304856c88cf 0x29dc3e6459584a2 0x1aec0e182a705de) (w 0x1f36174825e8b57 0x13cc35a85ab0386 0x169c2fc446788ce 0x16ae12884b30aea))) (q (q (w 0xc92526c4270821 0x114a539c5ad10de 0x97c1538471026e 0x15c62b8825088e3) (w 0xf7a542c61114b1 0x20dc1b34a958b52 0x2a5e139841a906f 0x1f8e20d87e30845)) (q (w 0x8322aaca850aa9 0x127c25e8a858366 0x11c4236802f0062 0x1ad41f981c304be) (w 0x70e0e182e908ce 0x29da233ca8b0d75 0x26f2238c25f051a 0x2a6e3578a99851e)))) (q (q (q (w 0x104254eca77149d 0x1541ad4a9f8eee 0x942550c3310672 0x79431645758aea) (w 0xcec1a98a751547 0x2a963368059066a 0x1aba553c3cf09d9 0x188c5528aa7137a)) (q (w 0x98420885c30bda 0xa3422682bb07d2 0x170e35b86bb084e 0x76c55387a50999) (w 0x12940d484bc8bdb 0x79453a4623893a 0x1ad4268862307d2 0x944421852e8f4b))) (q (q (w 0x104c25781e701ee 0x17f42e087b5099a 0x186c310861d0c06 0x1aa433685ed154e) (w 0xfa421386b30d16 0x16435a84d10c46 0x1e9413082650672 0x18b454d86b70d76)) (q (w 0x1aac13a833b06a6 0xa640e1860f0b86 0x29a20f3c6b504be 0xf2c23886ab04c6) (w 0xfa435b86bb084e 0x1ab435a84d10c46 0xe9454e426583ce 0x994357828f06ee))))))) (q (q (q (q (q (q (w 0x1aec35a825f03ce 0xfa443c8a9e83cf 0x97c0e1828d089a 0x2a2c35883c30d6a) (w 0x1adc35d84270d62 0x14be0f2823e84cb 0x79c35f84f104c9 0x170e147896684cb)) (q (w 0x1afc2e182650d5d 0x79e35a825f03ce 0xcd4132c04f0c59 0x287a2f6c33b0696) (w 0x654019864d0072 0x1a9c0388075007a 0x1ad428a80ab015a 0x283c53f40398786))) (q (q (w 0x12123d2c6b5011a 0x4dc06d81450866 0x16419a835b0f4a 0x15ac28f80390cda) (w 0x29dc2f683df0b66 0x97c0e1828d08a2 0xf0c26881e70d6a 0x1ee201cc6b1070e)) (q (w 0x147e35882750676 0x147c47183c30f71 0x1ac41e183870072 0x1afa01cc1e709e6) (w 0xe60f3803909de 0x9c09b80e1143d 0x28842e18093005a 0x97c14781c308a2)))) (q (q (q (w 0x79e01c86af0d6a 0xb7428fc99304a1 0x25c19182f905bb 0x15ac30e85130b16) (w 0xf7c13185b30b52 0x29dc4fe88e30d56 0x1ac411481e70d5a 0xec41d286bf0c9a)) (q (w 0xddc2e180710702 0x121c35986a91442 0xe4357828f0532 0xe635b86b504be) (w 0x167204bc1bd0d49 0x81435341e78b62 0xdfc08e80710412 0x6f2102c17508a2))) (q (q (w 0x2a2435b42f98092 0x27f41a682748a27 0x13cc535458b941a 0x6f418d84cc8b3b) (w 0x2ea18dc6a5127a 0x19b406285c380ae 0x1c403b807d0c9a 0x644353821b0402)) (q (w 0x17f42a8855b0636 0x186c313861d0ad6 0x167435d842709da 0xc6e0ba86b709e6) (w 0xf7a2a8c44b14ed 0x238c52e455b94ae 0x1ab418d856b8d62 0x1e9624e83e90942))))) (q (q (q (q (w 0x13bc35d84f10b79 0x11322dec7a50d7e 0xe3426b47a58526 0x18342b6825108ba) (w 0x186c2da861d0c12 0x1aa418d84ed07e2 0x10dc24386b30d16 0x71a18dc4f30d76)) (q (w 0x104c0e7893d01d2 0x180c2fe85c10992 0x13b430d86210c3a 0x109c18d84a507d2) (w 0x1adc17984f30d76 0xe425a86bf094e 0xe1c2d683de8637 0x132c0c9893c8adb))) (q (q (w 0x17062b686030c02 0x12d435f831b0ad5 0xc6e35680390b7a 0x16722aac5550401) (w 0x167624e856b87d2 0x29bc25283e914d5 0x13cc1a6833104c2 0xcec52e45bd8072)) (q (w 0xc6c2de86b114e2 0x24f40f28a6c9087 0x1804301856c90f3 0xcd42f688790996) (w 0x1ac442184a7060e 0x15b618d80390b7a 0xc6c198826114d5 0x12d424e83e909de)))) (q (q (q (w 0x16f601c856d0d7e 0x18b410981e50fa9 0xcec18287ad09d6 0x12d435d84270b7a) (w 0xc6c2b686bf09de 0xe412c81c30d6a 0x98c2ce431b8d6e 0x1adc1d184cf0d56)) (q (w 0x1aac1488a768adb 0xc8c16082dc8b3b 0x98c31086030b1e 0x121c35986a909da) (w 0x238c2ce82dd85e6 0x1adc01c856d0d62 0x15b6356831b0d5e 0xc6c35b82dd0071))) (q (q (w 0x1aac54386b111c6 0xe42b6830b099e 0xb76356831b0d5e 0xe8c2b6c4cf04e9) (w 0xb74527858f869a 0x1aec01c831b0d5e 0x167414882048b3b 0x128418d86af0386)) (q (w 0x22c533823e840b 0xe6430e864d0abe 0x79427687b90c36 0xc143d6837b0c5a) (w 0x96435a82750676 0xc14538459d8d7e 0x814277859d099e 0x1abc16e858f0d62)))))) (q (q (q (q (q (w 0x15b2102c0390636 0xb7410283070616 0x81601c831b0d5e 0xf1426783a30d61) (w 0x29f216ec6ad140a 0x162c16e82590d6a 0x1abc14889688637 0x15b635889730786)) (q (w 0x129c1f486050821 0x129421382610b1f 0x1aec19888790942 0x13cc1a689a90636) (w 0x8142c582dd0ada 0x1adc01c82590d6a 0x13b451583688073 0x36c21a89e2840b))) (q (q (w 0x12940ca81370326 0x81c0a381368637 0x1ad4279831a8adb 0x70c01c88a507e6) (w 0x152e2a584a48637 0x17022cec2590526 0x127425384a511c6 0x9c419845bd8786)) (q (w 0xa4435785bd0b83 0xc1c25a86bf0b3a 0x70c1f9844d093a 0x167618d86b10072) (w 0xa3423384ef0c45 0xc6c358859d04be 0xe41f9844d0d6a 0x79443440398386)))) (q (q (q (w 0x119e0ea82428637 0x167601c86b50f99 0x204a25dc4090975 0x102425e45bd8812) (w 0x11d62038474897b 0x11e221ac4050869 0x101c2394479880e 0x10ce202843288e7)) (q (w 0x4b2274c30b09d1 0xff4216412d81a2 0x12ce20084b2885b 0xa1a144c2490511) (w 0x34c0bf42878492 0x3de06780f681a7 0x11820bfc3ff08c9 0x92c16d446187fe))) (q (q (w 0x4ae068812a85b7 0x99a134c24704d1 0x3541f74267848e 0xfb606a83ec87df) (w 0x22421f8c0d507e1 0x13c46d446590ae 0x18061e787908bdb 0x1f9a301c3c90a29)) (q (w 0x344090461b91f2 0x18761e18a5c8243 0x1a169c24b05a5 0x13ec00344ff89fe) (w 0x13ee29080d8800f 0x362290c52301b1 0x14a406c45238a4e 0x68e2a381a281b3))))) (q (q (q (q (w 0x942293c56f04a1 0x16941eb42518ae6 0x13b631384ec87af 0x14420d1c6110345) (w 0x18242da45118b62 0x151e30485788a53 0x1622298c6090a61 0x182c290456f8c16)) (q (w 0x149e30585268a43 0x15c2003c5fb000d 0x178c2db45718bf6 0x15e62f185cc8ae7) (w 0x942291c5e30a45 0x169c2d142518bc6 0x15d62d385748b13 0x1512299c55d0a65))) (q (q (w 0x157427f45458aba 0xfbe12683ee89ff 0xfc21f6c24d07d9 0xfec1f743f1849a) (w 0xfb61fd83ec87df 0xfe21f8c3fb07e1 0x102427443f98806 0x1196429846489d3)) (q (w 0x15d2054c3d30151 0x16e4191855d867e 0x29ac42383f110de 0x121c35486b309e6) (w 0x167414c82d1086e 0x11c435582630072 0x1adc35a8a050d5a 0xe22d1c59d04b2)))) (q (q (q (w 0x11322d1c5a305de 0x28744fe828f0ad6 0xa3c3568471089a 0x70c35a85a305d6) (w 0x11c62ce82590072 0x6cc09b802f0419 0xc424f84bd01c2 0x1ad43e6825909e2)) (q (w 0x70c1f988a50072 0x1dc30b447188e2 0x16762f5847e8ad7 0x1a943038a8d1411) (w 0x21e402e80530992 0xf3c407866d007a 0x109c22b8a3d140a 0x1afc35d8175094e))) (q (q (w 0x13c427984a5093a 0x1ad412f86b707ea 0x168e23886b90d5e 0x115c2d2c4271479) (w 0x13c427986bf0d76 0x1adc2d182e1140a 0x1ad412f84710d72 0x169e01684a48b47)) (q (w 0x168c2a5c2e50a95 0x11c41fa86b504be 0x16c610c823e8b47 0x279a2dac4291089) (w 0x51c09c45b78056 0x178e108820d0b9b 0x1f0c2af45fb805e 0x136c3c983688c13))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c52c860d1156 0x16941778a048c17 0x1afc35d862308ae 0xfd435a84f109e6) (w 0x96423886b90d6e 0x21d419245a58b46 0x10405646118996 0x18861458a768c2f)) (q (w 0x109c31089fd1479 0x188c35d845705d6 0x169427884f30d7e 0xfd435a85a304b2) (w 0x168e23886b90d6e 0x12922d2c301142d 0x2aa310c49f0606 0x19b2313c2b70a36))) (q (q (w 0xa5c15d47918156 0x1f362e086aa8f27 0x1aec51c85d714f1 0x28c435747e78d72) (w 0x1aac4fe83cd05c2 0xb941708a04901f 0x13744818a389027 0x1abc46383e90506)) (q (w 0xe041d183b70b4a 0x1afa421c6bf08ae 0x231c54148538fce 0x1afc1c083b710af) (w 0x13fe02384fe90eb 0x24f451a48db815a 0x31405a864d0fd2 0xaf42bb88db0cda)))) (q (q (q (w 0x9fc14082850576 0xbcc34586a90d66 0x1f0c3dd85090abe 0x1402140c4f10d7e) (w 0x13642158285844e 0x292c2dd84a7147a 0x1acc1f483ef093a 0x18342af84870d16)) (q (w 0xa0450a42f38f86 0xf9c179885304fe 0x21d420585c10d5a 0x1ae435f86bb08ae) (w 0x1a92140c4f109e6 0x12840ba8a8f0326 0xd5c18386ad0c5a 0xa061748281069a))) (q (q (w 0x324429c8c70481 0xa0454848758c5a 0x11c435a825f0b46 0x1aac421880e8503) (w 0x1704502480f8d72 0x22d2421c3050746 0x170246dca050932 0x203c42188db069a)) (q (w 0x13cc35d82811026 0x97c2d1847109e2 0x20fc1b542818d6a 0x8841c7807709ba) (w 0x203e215884486d7 0x18b2409c38f1475 0x1282421c0c91452 0xeec42b48f98bf6))))) (q (q (q (q (w 0x2a0a42bc4d10702 0x134432688c7071e 0x24f630482429207 0x3244c9c62d03ca) (w 0x215c1f38903137b 0xa0427986bb08ae 0x136242bc4710d72 0x65425049039256)) (q (w 0x135c10d84a70d4e 0xc8c168836309ba 0xa0c35582bb04c2 0xb44402492b84fe) (w 0x28261f486230fc6 0x22142c8892b1472 0x1ab452c87bb0ba6 0x1aec22b84d10d6a))) (q (q (w 0xa0c3ef86aa9257 0xcac3f14a0d84fe 0x1ad43f383e905e6 0x1ae435d84570816) (w 0x168c49586b9141a 0x215c19d828104b2 0x1eea179c4710d72 0x1e7426640af815e)) (q (w 0xb44250479d8486 0x24ae074842090af 0xbce53d84f305e5 0x1ae435d84571505) (w 0x25364a68202941f 0x28560c980570391 0xa1a50bc1750f65 0x10f2143c43f002a)))) (q (q (q (w 0x1f8c35583e90562 0xb4419182610576 0x1aec22b86b506ee 0x9fc50487e68563) (w 0x174c35686b50562 0x1afc3dd859114b2 0x21d41f342b18d72 0x157c158833b068a)) (q (w 0x9642d186ad0f86 0xa0417986af074a 0xac623884f109e6 0x193410d808b0d4d) (w 0x21d60f28a35047e 0x188c13f83e90fcd 0x1afc15882eb06ee 0x11c435a84f109e6))) (q (q (w 0xbcc35783a504b2 0xb441bd42b18502 0x9c402c87a885e7 0xf341e786ab0cda) (w 0xdda238c6af140a 0x28264fe828b05e2 0xddc145808f1175 0xe9450482eb1442)) (q (w 0x168c14082b108e2 0xac644285be8503 0xe044638a5f09b5 0x1af425483b70d7e) (w 0x1ad412f83b50d7e 0x16433643b58502 0x28141e789a908e3 0x1abc18083b50b16)))))) (q (q (q (q (q (w 0x162e35a825f0746 0xda22d1c569047d 0x153451a45bf907e 0x28141e687cc8a9b) (w 0x10c30847cd8d5e 0x162c3e683b48c23 0x97c1d18301060a 0x79c2e243b58d6a)) (q (w 0x1716304823e8b17 0x88403b85bf09b5 0x247c0ba84908b7f 0xf9a305ca590c16) (w 0x8a449b47cd876a 0x11e241fc4a9071e 0x287e2298a098296 0x26f43264a2b889a))) (q (q (w 0x13c435f87cd107e 0xc9251dc2810d7a 0x1f8c4f24a4b8086 0xfa435281c9039a) (w 0xf4021826102ea 0xc941918491091a 0x132c2fe887311e6 0x13c435f81e50952)) (q (w 0xb641ab862d0676 0x97c51d834d0d5a 0x279614086bd0d6a 0x177a308c1db0c21) (w 0x11860a184610aea 0x27922efc5cb0859 0xb9c1bd49e589e6 0x293e148837c9477)))) (q (q (q (w 0xfac3da88e91471 0x182443a48e98952 0x31c46e866c94af 0x299e16f89c494bb) (w 0x1c452b8a5d0c59 0x115c30f4a5d86f6 0xb9c52e461f8d72 0x97c27886bf0f9a)) (q (w 0x279435783b50d6a 0xdec52b8a7a8f9b 0x1f3417f83570c5a 0x1ad412f89e50d5e) (w 0x16419a4357876a 0x1abc1e7866d140a 0xf9a3e6ca0505c6 0x15a443a862d018e))) (q (q (w 0x231c22b84d90c32 0xdec16e80850d72 0xb9c4fe88b50d7e 0x299c35f86bb0952) (w 0x1af43e684f109e6 0xd3417f88da85bb 0x97c140835705ba 0x16fa16ec3b50d6a)) (q (w 0x11744224357871e 0x86c43443b588be 0x1f36114831a8b7f 0x2a243ac2911455) (w 0xe3c1b448db80e2 0xc42db49e580ea 0x27f603a88dc8b6f 0x1c4515c1750419))))) (q (q (q (q (w 0x28b61418a2c94af 0xcd252ec10f0859 0xb441b3405380a6 0x29a628085e094cf) (w 0x135a536c4a914c1 0xac1984a7188ae 0x106a53dc33714eb 0xfcc53ec26f085e)) (q (w 0x2a0e1f9862294ff 0x12ca543c3f30899 0x12720d0c4cd0342 0x131a544c4b505c2) (w 0x16541f741a18342 0x2a3e02a83369517 0x132a548c2271089 0x172c52ec4c714ba))) (q (q (w 0x2a6e2fe85270b97 0x16862b885a10741 0x23cc16dc2db0919 0x11a4147844c953b) (w 0x2a961308336953f 0x2a9e151829d0879 0x2aa611f882f07bd 0x29c228fc51f05b5)) (q (w 0x6a425d4a718952 0x52c12984788977 0xfcc54384530386 0x108c13d841c8387) (w 0x2ab602480ac9557 0x225a539ca7307bd 0x6cc25e4aaf8432 0x19341cc83de9563)))) (q (q (q (w 0x268454c4ab38116 0xf9a55ac3a5051e 0x7e426d4ab78676 0x22ac442849106d2) (w 0x2ae64238a590bea 0x1e3255dc1e31021 0x98c1914abd8436 0x2b0626184da957f)) (q (w 0x2b0e16284f30d61 0x1f12562c0310bf5 0x2b0c5094aa39546 0x2b0e463852e9427) (w 0x12bc1da81e30479 0x2b1e26e84db0962 0x182a429c84310a5 0x2a0a305c4a905b2))) (q (q (w 0x70e35a81c306de 0x2a8a564c27d07cd 0xf9a551c33b06a6 0x29ea565c56910a6) (w 0x9fc1be4acd84de 0x2b460c881c6959f 0x97a569c1cf047d 0x282256ac3b1075a)) (q (w 0x282622684530556 0x9fc24684d30879 0x2141bd837d05a2 0x90a56bc3990c9a) (w 0x98c15b4ad9839e 0x2b76234844c95b7 0x291256fc08906f5 0x14c40954a45851e))))))) (q (q (q (q (q (q (w 0x17d4246412b89f6 0x63c0e64531908e 0x95412c82dc95c3 0x189416c8abe95c7) (w 0x2b9617884a4957f 0xdda573c7950b65 0x832574c2ab054e 0x88c11f4aeb8322)) (q (w 0x16562ca83f095db 0x2bbe24e8031093d 0x2bc61f8852909f5 0x1dda579c28d0575) (w 0x28244d1477784fe 0x2bde138841a95eb 0x133a57cc015132d 0xa2c3ef4afb85fe))) (q (q (w 0x2bfe14589a295fb 0xdfc038808f0f21 0xaec130832305a2 0x2c060a581368f23) (w 0xa22581c5ed04bd 0x292a144c8890afa 0x4c144457d8686 0x292e1488af48513)) (q (w 0x11c257acad506f9 0xb4419c803d015a 0x16a43f5883506ce 0x1f7c13f83df0b66) (w 0xcec50986ab04e2 0xc8c005826888e3 0xac19b400b864a 0x2c1e2e08271160b)))) (q (q (q (w 0x11c650986ab08e2 0x2bea584c26b14f5 0x9b415d4afb860a 0x2c3614887de9617) (w 0xcec1a58265066d 0x1abc23886b084cb 0xed40858414961f 0xd1c132819f04c2)) (q (w 0x144c26d84c909ae 0x1a2c35486b30952 0x17f435d86b7084e 0x211c4da87c30c1a) (w 0x2c24581862c9623 0x291c1ef833b0696 0x1aac35a8b110d7e 0x1eec41683f71426))) (q (q (w 0x2c3e3588b0f0d7a 0x2c0c56ec28d15b9 0xcec1a58b090c5a 0x2c3c23883f70f72) (w 0x284c35586b50d5e 0x1aac58684718d62 0x25b409b4b039426 0xa4422684530296)) (q (w 0x1aac2388b0307ee 0x268426744719426 0x209426d49a18522 0x2c0e47187b8904b) (w 0x2902238c6b108e2 0x97c08082df00b6 0x2c1c3ef827d0516 0x136a587c1150d6a))))) (q (q (q (q (w 0x20d45334b118952 0x40454a82591542 0x1f7c506827d052e 0x45413286b9160e) (w 0x1ac4138842315ee 0x2bdc2118b0f0d5e 0x1ec41ef426584e2 0x1aac1328b028f63)) (q (w 0x11c41fc86b11426 0x15ec164852684cb 0x15ee293857a941b 0x104c0068a0d04cd) (w 0x1acc35d8a6b084e 0x26d435b8a130d52 0x1e12506c347108e 0x1afc254848d05a2))) (q (q (w 0xd2c3168a0d09de 0x17d418787b90676 0xfac3e18a55108e 0x11c435c82650d6e) (w 0x104a132c6bd0d62 0x2aa238c42901de 0x9ac01c478580e2 0x283613084108073)) (q (w 0x28e252ac2a5137d 0xbbc5324287850e 0xe601c833094cb 0x299e178809306fd) (w 0xcd254ac32b0575 0xa5c3ef4aa185de 0xcec3dc86b09627 0x2c5e0248600962b)))) (q (q (q (w 0x2c66129826b0f25 0x25a01cc2ef0071 0xf402a887902ea 0x18b41778335094a) (w 0x14141fa83df0696 0xe43e185a9108e 0xe650986ab160e 0x128204bc0510391)) (q (w 0x6541084879894e 0x2c5401c8b029637 0x275201cc2650d62 0x2ae43534265854a) (w 0x15d42fc460b8c16 0x27560ba849e8bf3 0x9c457b8b0f0845 0x174c57c843e9573))) (q (q (w 0x1acc1f58a590fce 0x1aec22b8a130d52 0x1e405547e78d72 0x15dc27f87be95f3) (w 0x268227fc3950722 0xe1c3578b038702 0x284c35586b10072 0x1f9c55c86b6961f)) (q (w 0x284c3558b0f07f2 0xe1c35783950722 0x1afc35e86b10072 0xc8c55982f2962b) (w 0x2be42a382690d4e 0x1acc27f88890002 0xe441c0868b0d52 0xe41c386af072a)))))) (q (q (q (q (q (w 0x1f0c2d48a130d62 0xf743dd85910a12 0x2c5435689a10fce 0xe441c08a130d56) (w 0xe41c386af072a 0x635f86bd0d62 0x296448f84a90a3d 0x1acc55c86b707d6)) (q (w 0x1abc1ca83910d52 0x1afc3588039070e 0x284c35586ad0d72 0x2ac0388a3a84d3) (w 0x1ad420d842f04be 0xc8c1688ade85e7 0x1e4414582f304c2 0x1abc1cc864d0702))) (q (q (w 0x1dfc50986ab070e 0x102c2548a9b10e6 0xe41c8839508f6 0x9a435986a90d62) (w 0x435f8b0f07f2 0x1e141bd40018d7a 0x10f4269848d05a2 0x174c48f879104fe)) (q (w 0x1eec52c85090b22 0xe0400086b707d6 0x1ac401c83870d5e 0x9a435c8a130d56) (w 0x1af435f8b0f07f2 0xfe4134830f11c6 0x1afc35e86b1161e 0x9a60be89708003)))) (q (q (q (w 0x19b404282ed06f5 0xe041cc864d0002 0xe435f83870d5e 0x16fc35342f38d62) (w 0x30c31685fb03ca 0x124401e81750176 0x2a6c43988f3064a 0x1aa4359840b0952)) (q (w 0xbcc3568a8108f6 0xdf4148837b05a2 0x1aac3578381010a 0x1af4000866d1426) (w 0xe441ca83990c9a 0x1ac435f8039070e 0x174c48f8ad685e7 0xa4435c83eb14b2))) (q (q (w 0xe64326808506fa 0xe41c386af0702 0x13fe50986ab0d62 0x13fc35b83dd05e5) (w 0x1afc35e80010cda 0x2b7a000c6b10072 0x193400082f385e2 0x1afc1c386af0732)) (q (w 0x601c83810d62 0x600084ef0c1d 0xe601780271481 0x13fe20d827d0fc5) (w 0xc8a28fc2d90649 0x12a443445bf85b2 0x183e0ca820c8bf7 0x86c3538785810e))))) (q (q (q (q (w 0x2a8c00046a78426 0xaec14683f88f23 0x16fa3f3c2530fc6 0x121c3f382610c4a) (w 0x18b40f287d28c4b 0x1e4435686251232 0x284c355833b0a26 0x425484f30d6a)) (q (w 0xb64254860a8a27 0xeec16e8b090d5a 0x1aac28983e70702 0x144e35780011426) (w 0xa04305c3591325 0x1a9c56346258002 0x1acc3e1855f0c1a 0xe0435d868b0d52))) (q (q (w 0x1af4279862507ce 0x26f400086bf0a26 0x201435645138002 0x1e4420d833b05ee) (w 0x1adc1f3829f073e 0x1094213884314e2 0x28f42af860d0b22 0x121c1fc87c30f76)) (q (w 0x2541ec86a90d66 0x13cc35d86b908ae 0x182c00046258002 0x182c4de83e68c17) (w 0x268431286bd0502 0x4289835d0752 0x144e35f8a130d56 0x144c326883f0d5d)))) (q (q (q (w 0x187c35d460b8d7e 0xb7413683f68c3f 0xa441d282bb1412 0x12a4305861f1342) (w 0x424384f3118e 0x144c35f8a130d56 0xfa450e8a6a85bb 0x2b0a0e1c1c310ea)) (q (w 0x144c1ac862d0c12 0x416e86bd0502 0xf9c30488528c17 0xa041298ae3077e) (w 0x144c00082dd0d7a 0x9ac3b943bf8c16 0x2b8c0e189a08c3f 0x187c35684f304a6))) (q (q (w 0x4140860b077e 0x284c35582dd0d7a 0x13b41c08aca8387 0x1afc30581c3141e) (w 0x144c00088c709e6 0xb760ba81c68387 0xefe06985450aed 0x600084f10385)) (q (w 0xed20e1ca8d037d 0x5a289c4b1095e 0x1dc1b440178552 0x15161f987e28553) (w 0x11e2305c8870991 0x137e26f84bd01c2 0x189636582c50d89 0x1b02345c2cf0d95)))))))) (q (q (q (q (q (q (q (w 0x1b52353c213041e 0x1ace27786ab859e 0x14c44046b58db2 0xcec41a836905a2) (w 0x1a9a35bc0770be6 0x1b52353c241126a 0xb1436584f3058e 0x56a3c8c6c50d73)) (q (w 0xb1c3624805823a 0x14fc40286a69087 0x157c49a46a78ad2 0x217c3e186c110a7) (w 0xdfa463c08f011a 0x106c36848e385e2 0x11fc1f48425084e 0xae43698457087a))) (q (q (w 0x217c4d2827f0522 0x1a9c2ec85ef09da 0x13cc36c86d5118e 0x1ae4362830f09e2) (w 0x264e35384ec918f 0x1ad446386cb078a 0x1e324d2c8c70d96 0x193c36089bd8432)) (q (w 0xf144d28081011a 0x156a463c8c70d96 0x128436b455b8732 0x1b52507c4a7134b) (w 0x1ae4414468b8d16 0x1b02414c8c70d73 0x231e109821b041a 0x1874364808f1325)))) (q (q (q (w 0xce415c837e9327 0x1b240478a1385da 0x55c00f89930786 0x1ad441486c700b2) (w 0x291c09086d28d6b 0x1b640cf810b01ea 0x904121815b02ba 0x13b42af853f0d4e)) (q (w 0x1b441fb825f0f86 0x1b3c00f8b0704d6 0xcdc0ab86cd0d86 0xbb436483c305c6) (w 0xcec19a802f05de 0x1ad441486c700b2 0x1b5c41f86c881eb 0xcd432782ef05da))) (q (q (w 0x16405d89b7018a 0x23f2353c4f10db2 0x18bc0f2883f141e 0x8a41c783530d6b) (w 0xbc32786c9066a 0x1a9c040808f005a 0x3d436584f10db2 0x3d641486c700b2)) (q (w 0x1ae2353c1350421 0x86412040f581ea 0x20a61f984528d73 0x1b624c9c6091021) (w 0xe3c3658a0f89e2 0x88426e4a1d8712 0xf0c04786c894d7 0x86435b8aae9503))))) (q (q (q (q (w 0x33436486c1143a 0x204047808d0c9e 0x3d44038a8107b2 0x2a0621583b48d6f) (w 0xb401780c70d69 0x193c50e8229100e 0x13c436c80f50102 0x23c36486b70d96)) (q (w 0x129c25489a48d6b 0xf1402c86c68d6f 0xa435b84ca934b 0x30436383450056) (w 0x79412285630f36 0x1b6411480c70c5e 0x2f4062864f09e2 0x30402c80f50d6a))) (q (q (w 0x1b2235bc0f50d6a 0x1b2c1c083870932 0x1ad4060802b0d6e 0x1acc3654a1d81ea) (w 0x1ad446346b38d6e 0x18bc1a186c6918f 0x30254dc04b00b2 0x1b2c07a86b5134a)) (q (w 0x231c44b49a58d6e 0x1acc36c8a1d0052 0x3d435a80c11536 0x1ace35b86cb134a) (w 0x1ad61a581e51551 0x2bb235bc53502b5 0x207c49a48c783be 0x84c12049a58436)))) (q (q (q (w 0xeec1db825e943b 0x8540ee823e876f 0x83c0d3821083bb 0x2a8e36780e69537) (w 0x1402554c4a90919 0xbfc24e4ab383c6 0x2bcc12f4ab9860e 0x2b2e09a820e9587)) (q (w 0x19a56bc3f31571 0x5bc0b44adf8196 0x25f4082816c95c7 0x2bb654f8a0892fb) (w 0x26ea57cc1e50995 0x24cc0b649bb860a 0x12a4412493382d6 0x2c3e07d841c904b))) (q (q (w 0xc8a58ac019057d 0xa4a2c6c36d0b1a 0x114c58ec44f054e 0x6862fc81a0963f) (w 0x1052590c4270f39 0x45408247c78f8e 0x2a1c1f98a1e9647 0x84408e8924943f)) (q (w 0x2c9e29f815a964b 0x1d603a83cf0155 0x97c08e82ab08a1 0xc1c10184cf12ba) (w 0x129425087cb07ea 0x257c11f87490abe 0xe4016807111aa 0x9c19c826b066a)))))) (q (q (q (q (q (w 0x864448895b05da 0x24c37180890cb6 0x2ca64b288870fee 0x114426d811d1299) (w 0x25ca4a6c3f5094e 0x25fc07480f31266 0x9c19c82610572 0x1fdc1ba895b1122)) (q (w 0x7d44ae897707d6 0x1eb44b081db02fa 0x22443fb895b0516 0x13bc342497f91aa) (w 0x25fc4ba86709657 0xf243fb837506e6 0x25fc2d3868692ff 0xdd44ae840b07ea))) (q (q (w 0x1a021bac3c90fee 0x256c44883750072 0x1f7c44843758792 0xb3c33d45a792b6) (w 0x2c9e59385c692ff 0x129c3e5860d1291 0xfdc08e84a10406 0x73c480494988a2)) (q (w 0x240634489210392 0x49a596c3af06f5 0x3a40ae41278bfa 0x2cc602d8890965f) (w 0xcc419c837512ca 0x26d42094b339122 0x86c1068670966b 0x129434385fb0426)))) (q (q (q (w 0xcec1fa86891666 0xaec33d88910662 0x2cc44b281db0052 0xcc43d689610672) (w 0x102c4ad88d51122 0x2cdc14582ba966f 0x1fda59bc7f712b6 0x1ecc4b24b3986ee)) (q (w 0x234c490882b0bf6 0x19c425282210d0e 0xfd43448093005a 0x2b5432483810816) (w 0x22444ad8b3704d6 0x2ce41bf88d50fee 0x2cdc3fb833b065a 0x9c1bf482b9122))) (q (q (w 0x1fdc4158b39866a 0x76c47f482b9122 0x1a1c59889651242 0xc142d28649066a) (w 0xfd4344838115aa 0x97c2f689610816 0x20ac46a826b0516 0x256c4488b370fee)) (q (w 0x1a1c48089649677 0x192419a862106ea 0xdec0448027005a 0x102c1fa867b1676) (w 0x2354135828b04be 0x224459b87f71056 0x5f4247482b92b6 0x17c62f8848c9203))))) (q (q (q (q (w 0x22443fb82ed1055 0x1fdc17688909057 0x2ba44a4844c966f 0x19c4182822104be) (w 0x9c049802d066a 0x286c1358ad50c92 0x2cdc267837f00e2 0x2354344882b12ba)) (q (w 0x19ec3fb895b1122 0xaec4ad482b8816 0xdec1ba89c29293 0xdd63fb889106ee) (w 0x20ac33d84ef0f9d 0xa427084a08f9f 0xebc13e8af707f2 0x286c598896506ea))) (q (q (w 0x19ec46a8a410b82 0x256c3e7868104e2 0x13fa1bac7f71122 0xa2c1fc825f14fa) (w 0x1a0413888d512ba 0xb7c175895b0f9e 0x1f7c415c7f71122 0x1f3c340895b1122)) (q (w 0x9c41ba8b0506ea 0x22444ad87cf0d02 0x181c0ed81c286eb 0xf459884c712ca) (w 0x1eb4520892112c2 0x3a453d833b1056 0xfe420d8423084a 0x1a0413888d50d0e)))) (q (q (q (w 0x25741ba88910f9e 0x70e4ad87f70516 0x128443284a7024d 0x10840748029037e) (w 0x259412f81db04fa 0xf45988961060a 0x290459987ad06f6 0xa2c0e182eb0ee6)) (q (w 0x9c433d87f711aa 0x22444ad87cf0d02 0x49e3e786810b4e 0x108c21280e9125d) (w 0xa425041c38836 0x76c0e183f906eb 0x286c1a7830712c2 0x2cc44b2833b007a))) (q (q (w 0x29043fb82710b82 0x219a1a7c95b1122 0x10840ed84cb01d2 0xa2c253825f04fa) (w 0xcec01e89b30942 0xa401c8b3112ca 0x17041a7804f12c2 0x290446a87f704e2)) (q (w 0x97a2d3c95b1122 0xfe420d827d15fa 0x170450d834f0b4e 0x256c44888d504e2) (w 0x59c4b9434f8fee 0x6fc22180f3023a 0x181c2fe8a8d0ba2 0x10cc08a8119099a))))))) (q (q (q (q (q (w 0xcec466842504fa 0x12a4277874a8b4f 0x17f44ac84cb0e8e 0x1d1a415c8650f9f) (w 0x1d2c23b848511d2 0x844273814702c6 0x25cc3718975041a 0x6fc0de80f302fa)) (q (w 0xafc01380291056 0x23343a488d30b4e 0xcec50d8977069e 0x25940ed827f007a) (w 0x1eb44b083391662 0x1fdc4ad89490516 0xf2446a88910662 0xce41fa87b7024e))) (q (q (w 0x1fdc4ad88911436 0x8844a64163869e 0xb437184a50942 0xe0456a865b0126) (w 0x259c1bb80710e96 0x23541458a2115d2 0x9ac1a781270792 0x1fdc448895b02c6)) (q (w 0x2bec4e189b28b4f 0x169c12f87f712ba 0x22444ad816304d6 0x29bc31047b791aa) (w 0x1edc1fa882b9572 0xd3c46a85a704be 0x22444ad816304d6 0x1ede182837a8b4f)))) (q (q (q (w 0x219e014802d066a 0x1cc4bc897d12e5 0x233446989770dc6 0x8444b281270792) (w 0x252650e820c925f 0x25243718073128d 0x110c2ec85690a16 0x9fc15c892f023a)) (q (w 0x9c598837f12ca 0xc141d683350cb6 0x25dc09383c90e92 0xd3c46685a711a6) (w 0x1fdc4ad816310ce 0x1df43e7492f9122 0x7340e780e9082e 0xcd419d87cf8392))) (q (q (w 0x24bc1bd80271652 0x1d2413087f710ce 0x169c46981270792 0x22440b1834f119a) (w 0x15362a6899e90cf 0x219c4ae8afb1671 0x219e4ad88910fee 0x24be1458aed099d)) (q (w 0x234c3a482610f9d 0x169c1fb8967125e 0x2ca4016834f119a 0xdfc01383350676) (w 0x9ac433825f0516 0x49c1e488d502c6 0xbb444887f712b6 0x171a093c8910fee))))) (q (q (q (q (w 0x14fc0af416390f6 0xd3e092892682bf 0x6448b82ed12d1 0x169e093815708ca) (w 0x27343dbc7b704bd 0x16419a833904f2 0x55c23282ed011e 0x1d040938019122e)) (q (w 0x207c12045a78b4e 0x5b408e82190f9f 0x207e0ea89708fef 0x253a433c1a70471) (w 0x169c09389171392 0xac49d837a90f7 0xf440f8175041a 0x244060804b0c76))) (q (q (w 0x224609385a70dc6 0x30444880570d65 0x49c37185a70122 0x233602c81269123) (w 0x234e466898b0181 0x49c2d38891092e 0x49c2d388d29123 0x2356014820c91a7)) (q (w 0x125c04889278182 0x49c448821311a6 0x2f2448c6e30b4e 0x169c44881271316) (w 0x41406d813a9123 0x21ea469c93312fa 0x214a497c5a7057e 0x1d240be81c110ca)))) (q (q (q (w 0x2cb412f8a190e96 0x234c497826d0832 0x2544145893301d2 0xac02c803d0e82) (w 0x7d401380570d96 0x169c093887b1122 0x271c43d81271382 0x332497c5a7024e)) (q (w 0x72419a893b80ca 0x234c040802d005e 0x7d443d82bf04e2 0x30449784971122) (w 0x22462d38127017e 0xaf414687ad0199 0x304040802f066a 0x24bc24b8891017e))) (q (w 0x49c3a085a710f6 0x116e22d84d88b4f 0x21b243dc1d51261 0x169a436c21903aa) (w 0x49c497849700b2 0xb4f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(3,1787965338231586822),(5,846849518089057878094811643982),(11,13624508557),(16,828750302769520790),(28,127008023109787),(41,972895731106177177),(58,157236269932573),(75,828762948696793241),(84,1288077325875011610),(87,51679127093270),(105,1378133375436881971),(108,14905419600110310195234),(122,100066229608502),(123,10846928735012546469894),(144,264949393987766175309473579014),(147,15033679967),(149,2028384577127457100133599765872650),(150,10994736874783114616842),(175,238047421874214),(177,24092467238),(191,13429788193594314162220),(192,282280554242613596177798856738),(194,101167352160406),(208,7626493054560994085904951418650690),(209,126034796609696959604080660),(225,69823804902827260046139414),(238,175925820301337),(243,3514715),(247,12416630936),(248,3758481446),(254,7505387856700126030729720984199195),(258,423388948615282714),(296,1805998431794724930),(306,1026942225236975816),(307,1468220762757849094),(308,4243021385370190667798),(314,8486475169637500305608),(320,1094498417932353582),(322,123617277192007761833295906),(323,60154260313955814260865013033078472780),(324,262473514573395310948597121051),(340,104575551798932480008347677),(344,3121511),(361,247615514129579597171806781446),(365,916177787583101432530488442964),(366,101167352037427),(377,133605428519069),(380,11437373169657520209951),(393,9335146991469098057834),(397,63777580482585),(399,37783175041983912020992050),(409,8412683686993852940441),(423,68726657867823),(427,37783211930970660580843549),(437,37782916783065480691146781),(442,134156727763095),(463,247617025508246573941046919196),(471,1139536064883155144),(474,2535581007852255610587576606720034),(475,1026944424931295389),(476,1139536065151606984),(479,247613398103490330861213483059),(480,9298167940976341516444),(491,118478272524987259750563870),(502,194620672491619),(503,194621209362531),(504,194621209395299),(506,15705358563),(507,16242229475),(508,16242262243),(534,1621357445551800360),(537,128108541313192),(538,131957033337000),(546,118211594469465),(557,14020088509751536091181),(560,277331515939669829996165742653),(561,2515288693821595256373964144181282),(562,1008923973872508974),(563,21475287065),(568,1612345298024587305),(569,1135039063399416012),(570,1080994218401956012),(571,1135037413930401964),(572,1135039063399170220),(586,932341891634348191),(587,123159933796447),(588,120960977617055),(601,13724936101522781667380),(605,134706416484531),(606,138554908508340),(615,1058466873409683663),(623,1103513866007642316),(628,16443482301),(630,3539038),(635,1751936541212622854),(636,2332732149689300277561914638516250),(637,14315123789751604543522),(638,963869287847886934),(639,8855477612254001307846),(640,15089887040847405711394),(641,1360145915297783846),(642,3449143),(643,31435871654542306642804758),(644,3514655),(645,3547451),(646,124828047983311868127567898),(648,3514653),(649,309520375071023904625894162466),(650,1288081176581857311),(653,2744607),(654,1085494518957400233),(655,103367400751576146292432918),(656,14499591230488700059682),(657,14794739135668052885538),(658,1058448728514674830),(659,1769969634775760962),(660,3187043),(661,12617998506),(663,21475328025),(664,522480785271013458),(665,3350827),(666,2629935),(669,2482270),(671,3547439),(672,3186995),(674,73451099037217024275710150),(675,3187015),(676,2892087),(677,133605831172309),(678,37783101309053561758744605),(679,5111721883149996979338787251019831),(680,71032878427068147458179243),(681,131956428505167),(682,423371354281492506),(683,32644945066126123295129626),(685,4612122919274195386397),(686,14942313108601580388418),(692,3547457),(693,11585118278274758623261),(694,103915862737067),(695,3219795),(696,1787984033285242946),(697,3285347),(698,1824012830304206914),(699,1837523629186318402),(700,3285353),(701,1472732059369308226),(702,103366736668787293322403865),(704,3481935),(705,3514703),(707,3187027),(708,3318109),(709,2941275),(710,232760233695066539720165605402),(711,9039926970414610825272),(712,3514711),(714,34458297019174952104460354),(715,2842911),(718,233653805088872),(720,307039356319764441765379588124),(721,29058629688),(722,133605831188693),(723,123157047148639),(725,307044495029306091031446962228),(727,1589839395187032124),(728,175925820325917),(730,2129908054257763068531062230843426),(731,126457998663854),(734,138554908508345),(735,103367400751576146292432966),(736,1040450275608510671),(737,100616052662426),(738,6308724792),(741,14463940771027371212888),(742,128655545450667),(744,3383659),(745,3416427),(747,3481963),(751,1765472633627656232),(753,1053945129088696474),(756,4280153591239116906584),(757,3481969),(758,14430150809),(760,1616856045618741330),(761,3375164),(762,3449203),(764,1679897642228351042),(765,563013181245980728),(768,1288079525166702614),(769,1288082825849298975),(770,197370122666040),(772,2629726),(773,13872960449809457414240),(775,133603280773274),(776,35062317153074704929972249),(779,1288081176313192473),(781,65891733401726465262157879),(782,68725987041368),(783,8966104026902922125513),(784,133605831123122),(785,9298253513218558951634),(786,123159128227894),(787,3468343710914586075162),(837,131956429209654),(851,1058448728716075162),(853,131953609941046),(857,12215115830),(858,436900847075950617),(859,21542330410),(860,21475319837),(953,1094495120471548102),(954,13429788191944845393964),(955,13892149319),(956,1094493471136932041),(957,522479686094930008),(958,3383655),(959,3383583),(960,2629919),(961,1445707159513022486),(962,133603280773277),(963,8264979067335235330075),(964,1035951067181686880),(965,1035951069798907993),(966,770108),(967,1080987066072694873),(968,13825916982),(969,1053962173465329862),(970,3547192),(971,2940984),(972,2351160),(973,3449209),(974,6980042808),(975,176479401738296),(976,7785480248),(977,1445724207111176252),(978,8707921672962785788108),(979,1094503917638443206),(980,133605092802710),(981,3383599),(982,1026940026482163865),(983,1040440377856114857),(984,1697910392141611096),(985,100617260548153),(986,1693417239149863000),(987,68916852369334729294020762),(988,53332622934104),(989,3506270),(990,423388396711567382),(991,6308487190),(992,3088695),(993,3383390),(994,563013181648863288),(995,1697914241036107814),(996,4280153588489935061062),(997,3383611),(998,563013731001540633),(999,32989308600346),(1000,3088440),(1001,7785349176),(1002,57180510715960),(1003,3481959),(1004,1914086473058533414),(1005,8670739917045080899614),(1006,131953878376506),(1007,127008023109834),(1008,4280113056093288464422),(1009,8855477612254001168582),(1010,133603012305049),(1011,73148867564297317795864774),(1012,8966158066798841749654),(1013,3547423),(1014,1360143716006092842),(1015,1094477526137757846),(1016,131956025860186),(1017,508966138500472874),(1018,8855419025868775497821),(1019,6457108101405771800602),(1020,139103254822970),(1021,166033436925999),(1022,968374535870169230),(1023,2482463),(1024,1080949679992578107),(1025,63778184683576),(1026,20268277807),(1027,10738720910),(1028,133603280773279),(1029,108205613165563492789141574),(1030,170427993702438),(1031,2292172282847133573443739837628450),(1032,175930249535544),(1033,856692290065372727563801321501),(1034,4611951761594882801702),(1035,1711436585125765173),(1036,202317723697193),(1037,508966138500808760),(1038,4612194984016065790008),(1039,270246217567641622),(1040,1044962122311065775),(1041,51681073291286),(1042,1589839395656794172),(1043,5940563246797531381790),(1044,1094503917571096746),(1045,1094498968695120082),(1046,3514721),(1047,2892097),(1048,3121212),(1049,119861130018911),(1050,3383643),(1051,29319919527921814285729866),(1052,3416379),(1053,2580767),(1054,86322065391674),(1055,68727195000861),(1056,1135026967227105375),(1057,113261912399926),(1058,247613398103490327562007412770),(1059,3440734),(1060,1139531116141191322),(1061,8043496567099238236206),(1062,119861129502799),(1063,3481903),(1064,21542330406),(1065,27649876027),(1066,87971601793177),(1067,134156727500883),(1068,1008923975952883758),(1069,1135024764445753439),(1070,117661569892447),(1071,981902378725531702),(1072,125909115551839),(1073,1135030266030424159),(1074,3383607),(1075,1135011021960085660),(1076,63777580482616),(1077,2629943),(1078,2176963519569899757590),(1079,3449175),(1080,2810143),(1081,3383639),(1082,76171182131347190535807180),(1083,1292563883072307222),(1084,133604757094517),(1085,30239120105494),(1086,117659958689849),(1087,1040432131183337622),(1088,1008923976489705526),(1089,2892119),(1090,3416445),(1091,123157516910649),(1092,1747451636638908482),(1093,1135006073687965820),(1094,103366643802285),(1095,123707608785049),(1097,133606032556210),(1098,16309330098),(1099,436900847076180028),(1100,1008923976758190138),(1101,120411020517526),(1102,932341340804694166),(1103,101167351947414),(1104,828762947488833686),(1105,118208238706842),(1106,1094504467595583658),(1107,4026916902),(1108,120407261962390),(1109,3416411),(1110,1094503917571162290),(1111,127008023109774),(1112,1085494517078286505),(1113,67706560945640617395142678),(1114,963865988372881454),(1115,113812742455454),(1116,125908443971679),(1117,927837191353917486),(1118,1040432130981970062),(1119,138548934582331),(1120,8389378077),(1121,1035930179346415677),(1122,1089973374874959933),(1123,21475860533),(1124,1612350795918393382),(1125,51680804855830),(1126,123159731953759),(1127,8929278060856559296542),(1128,8634085096041432768608),(1129,8634112156677162000526),(1130,103366643630231),(1131,8265123215508995563547),(1132,16309330130),(1133,1288114711418036255),(1134,6308487194),(1135,102816686727318),(1136,102816686727321),(1137,133605361270938),(1138,9298167939323382202461),(1139,129206173802669),(1140,37783175123059703584325706),(1141,120406858686539),(1142,56628607377455),(1143,3375160),(1144,2547768),(1145,3383667),(1146,716158662750707862),(1147,968361341596418201),(1148,9003105611335123484846),(1149,25568968760),(1150,563013731270230072),(1151,563013731270197277),(1152,13651113095330338922551),(1153,1661896989761962044),(1154,37782916841616125345742908),(1155,35063091961344752762634262),(1156,226506375364664),(1157,3088699),(1158,102816753819802),(1159,3121529),(1160,4612208495364770857016),(1161,270248416993755162),(1162,7896008197750183870522),(1163,123159933730911),(1164,1026944424662892697),(1165,247607957051759260403119505414),(1166,102816283836477),(1167,3416435),(1168,1134993975368638494),(1169,21475860509),(1170,4026916906),(1171,846779544954421390),(1172,828762947891413043),(1173,127558852591655),(1174,1666400589322010674),(1176,30790016876566),(1177,1053944579131490446),(1178,21475860539),(1179,68727262117948),(1180,30790016974870),(1181,1008925625959063708),(1182,770104),(1183,62265435657317581727719479),(1184,1089994268951330911),(1185,1008919578443243574),(1186,1135030265225117791),(1187,11585073224686030372890),(1189,963853888912826423),(1191,123159665295455),(1192,1058469072097337439),(1193,2621495),(1194,131955220553806),(1195,3691372582),(1196,1693415589211209784),(1199,4243016880121228533786),(1201,932356184345927835),(1205,131956429406286),(1206,120410953302203),(1207,116009215451290),(1210,120960977617083),(1213,103915594293390),(1214,1035927981598785678),(1215,123155906437150),(1216,127007486189710),(1217,1950091627960090666),(1218,9335079442422154461338),(1219,8264857503134874009750),(1220,1008926175781445690),(1221,1008893738108051514),(1222,133057014022241),(1223,1035951074228093023),(1224,1053965472737607775),(1225,68725785452600),(1226,30226466291654750099832898),(1227,247615211787421711076870864906),(1228,1135020363647705166),(1229,1058466323049865370),(1230,1693410640334880793),(1231,14020088508102268911676),(1232,129207382008015),(1233,14765744330),(1234,68723436503066),(1235,123709756620959),(1236,68917073721256414755258518),(1237,1035946125889749142),(1238,972895730905194646),(1239,1013428127551529110),(1240,134702590918808),(1241,1094495120404332698),(1242,3449191),(1243,1013429223841546390),(1244,8486326530506415726742),(1245,8412728729038447386824),(1246,6308716573),(1247,1026942225639637192),(1248,113813010899103),(1249,118761685926043),(1250,990912329042026706),(1252,120410952949902),(1253,118211594494102),(1255,1026944424662982860),(1256,118761685475478),(1257,101716906582168),(1258,134156727894067),(1259,1026944424931451080),(1260,1013431422864801942),(1261,1013431426622939286),(1262,1693417237404647449),(1263,1013431422864801934),(1264,1914089222441615402),(1265,8560329705972183711912),(1266,104576695506072249255059485),(1267,1035928531555958934),(1268,1035928531287367830),(1269,125908712800351),(1270,981897980679020598),(1271,981897978665754648),(1272,1094477526070509718),(1273,119861130412127),(1274,125908444364895),(1275,1094477526070542490),(1276,1418696011941609528),(1277,1053959974374162527),(1278,51683153666077),(1279,1080981572138434655),(1280,981902378993967162),(1281,1035947775424774239),(1282,981902378188660782),(1283,981902376712265752),(1284,9298240006267967611082),(1285,1080983771698561119),(1286,1612398074985767010),(1287,123707272953910),(1288,1094495120471548054),(1289,8080642292014457733263),(1290,133603012305055),(1291,100615380738099),(1292,1094498968963555482),(1293,129207314800838),(1295,76171292834334579537576138),(1296,120410617782426),(1297,1288077324264357913),(1298,1094498968359362743),(1299,133056142303399),(1300,2621465),(1301,103366643630131),(1302,3948026620722459328591),(1303,563003285842837578),(1304,8634067138824709456076),(1305,3468240117676453912598),(1306,175930249510941),(1307,986391685037965471),(1308,13356005721448725102666),(1309,120960977641626),(1310,62129655578718),(1311,10551960980964509982742),(1312,1040449725517127830),(1313,1013413832088191132),(1314,1139539913509396685),(1315,1139539913509298381),(1316,1099011914909311159),(1317,9298240006267967594703),(1318,1612350795918622790),(1319,1058466873409659034),(1320,133604756594739),(1321,102815746965565),(1322,1026942225639629000),(1323,103366642786331),(1324,3407966),(1325,563003286044213277),(1326,13873572903074627633240),(1327,3121246),(1328,563013732344250460),(1329,134156727763099),(1330,133605160050871),(1331,133605361270971),(1332,13466573562360965169186),(1333,14020088505352482938909),(1334,563013182588436572),(1335,118761685926067),(1336,14020088509202183315548),(1337,29319919527920164951179286),(1338,118761685827735),(1339,1035945575932575944),(1340,3473502),(1341,14497276102),(1343,8966203116541158547657),(1344,2535581007852440150095804284436514),(1345,76171292811814382176207058),(1346,1103484725191131290),(1347,1094504467595583690),(1348,1139544311555875029),(1349,34458149445222362428047426),(1350,3547447),(1351,972895730301067417),(1352,2535548813854562293325916757360674),(1353,522479686430548056),(1354,977399330801049802),(1355,8560329705974331457736),(1356,1058469622188753101),(1357,102816485294234),(1358,1022640630961644136171813126228),(1359,1085496717980950733),(1360,133605160050838),(1361,819754099772031030),(1362,118761685434439),(1363,1630361895557636173),(1364,1666400589322141778),(1365,127008761258150),(1366,1288081176313389087),(1367,3579091739248066781213),(1368,138554908508349),(1369,15089887043596721684514),(1370,129207717552333),(1371,123709823385689),(1373,175930249535529),(1374,8389378107),(1375,34760417766588171598618703),(1376,14020088496556188598329),(1377,8670996651920655450310),(1378,128657021952174),(1379,7708107968795878682004255698026530),(1380,1049462423001047200),(1381,1058449279075868826),(1382,127008090284233),(1383,120960977158219),(1384,1094477526137757862),(1385,21476352060),(1386,1026942225773822109),(1387,1094503917571219669),(1388,2621625),(1389,12322888963682485264458),(1390,1085496717980852429),(1391,67706635011892872198930580),(1392,102816619479190),(1393,1085463729074946190),(1394,133605831172274),(1395,2891832),(1397,1094478076094898330),(1399,16376553698),(1400,282282369181081190045405478946),(1401,129206509478086),(1402,8412701696994047139994),(1403,1044962122311327951),(1404,206715971371033),(1407,120960977592525),(1408,130304611565739),(1409,129207314800733),(1411,127008090284239),(1412,118761685901513),(1413,127007486197961),(1414,1058472920723677391),(1415,1044962122311000233),(1416,1711436585595797564),(1417,8634116677871190270156),(1418,113812742463647),(1419,10551947485560669921311),(1420,1053962174002225353),(1421,133603213525146),(1422,8670987648019868508330),(1423,1058470171877425322),(1424,62129319903288),(1425,128108541165735),(1426,842270997188411439),(1427,24092467242),(1429,139098825031710),(1430,9335079442422691332250),(1431,20268245039),(1434,1896072624640639014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2504811,get4 s2504811 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2504811 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c448c9c9024d 0x22a602c88a8925f 0x25264a78917024e 0x13224a6c2ed1355) (w 0xbac252495b8f36 0x4fe09f891a92bb 0xf141e388910e11 0xdea448c9170b4e)) (q (w 0x25144a0893f15aa 0xf1c3888917165a 0xbb419c833504f2 0x49c44880b3016a) (w 0x169c1e283c70e12 0x1eda448c949122e 0xcd4510891b84f2 0x2506176893f8672))) (q (q (w 0x16419c891b0669 0x224417587111442 0xf141e38709122e 0x49a448c1270b4e) (w 0x1eda48dc917011e 0x246c44847b79442 0x1c4448d89409123 0x22444a1805d122e)) (q (w 0xf141e38709024e 0x3fc0e548918b4e 0x250e02b80c09283 0x49c44889458032) (w 0x86c10686de92c3 0x122422149658426 0x4d413f84db0e4e 0x8441bf8381023a)))) (q (q (q (w 0x1b7c2e8888512ea 0x8fc0be855f0ac2 0x70a4b3c965103e 0xfe4469834b04da) (w 0xdec2738291041a 0x259c3968b2d06fe 0x2584363803d1296 0x18dc01580290e46)) (q (w 0x224400c80c10096 0x169c1e2872b024e 0x252c4b288fc8387 0x129c27083810e5a) (w 0x12c0e184a106f6 0xf1436380290056 0x224400c80c10b4e 0x644e48961024e))) (q (q (w 0x49c04781271122 0x24ee49d81c88387 0xcd401c802d12fa 0x1c7404080bf005e) (w 0x169c1e181c3078a 0x49c44880190182 0x76c4fc89469297 0x121431c873b0e72)) (q (w 0x112c22487ad094a 0x1b244698b23051a 0x252c08e81611276 0x1b8403880bf0fee) (w 0xe44c7802d011a 0xcd419d80810cb2 0x640608733005e 0x70c38e81271122))))) (q (q (q (q (w 0x1fde2d383c50786 0x2702469c3070979 0x16409388910fee 0x70c09383c50e3a) (w 0x2ea0e1c5a70786 0x245c09380590072 0x45408045a7892e 0x2fa3fbc41b0846)) (q (w 0x49c0eb861b00b2 0x169c4c7872f092e 0x1744f480ba8c37 0x169c24b81c3024e) (w 0x224430d86c89123 0x224609287448c37 0x3a407981cd0d95 0x9042af87ab02ba))) (q (q (w 0x204016865b0432 0x263c02c80bb1316 0x1ac424b81270b4e 0x169e0e1861b0786) (w 0x49c04785c3024d 0x2244371461b8b4e 0x4741bf82110522 0x90c2af87ab02b6)) (q (w 0xa4015863b03aa 0x1b2c2d380bb0096 0x70c35881270c36 0xaac173825e8c37) (w 0x11441be837f04da 0x4943a282911436 0x169a448c741023a 0x21b249dc127011e)))) (q (q (q (w 0x24ec30d486d8086 0x253c48d88a28c37 0x1d0a30dc1270c36 0x2c04226491b8fee) (w 0x23c05e494788a6 0x24ec05d81269297 0x258602c86369277 0x259e09380b70b85)) (q (w 0x24524b4c2710845 0x1eac0ad811d024a 0xa4412187270abe 0x164015846506fe) (w 0xa430d83c503aa 0x259c35985a7016e 0x258205bc1271292 0x186c1e280b70096))) (q (q (w 0x49c4a5893b024e 0xfac27c40b78b4e 0x1d22232c0f3024a 0x10dc23283f5094a) (w 0x13e60e186b1131e 0x129c20b82b109b5 0xac625284a107d2 0xac43a484a90a9d)) (q (w 0x984268838f0442 0x2dc09380b10672 0x70c35880f30e5e 0x221c4af87488a9f) (w 0x13e42a7874b0626 0x263c038865b0d96 0xce413081c313ce 0x13e605b81270162)))))) (q (q (q (q (q (w 0xc4c39d81d712bd 0x156428880988627 0xac439d817d0402 0xc4c43183990442) (w 0xf0c35780f300e2 0x129439d40998386 0x26421b846507ea 0xf0c35786590d92)) (q (w 0x279c19c826109f2 0x204016802f131e 0x70c04780391316 0x2dc09380b100e2) (w 0xac609289a48133 0x302189c3eb0919 0x2660938099119a 0x99e123857b04cd))) (q (q (w 0x1242232c1e51039 0xf0c31c44f9923e 0xf0c35745118c76 0x5f40dd454f8d62) (w 0x15ee42886b88ab3 0x100c2028af70e99 0x1b2c1e186c88b4f 0x153e0e1854e8c37)) (q (w 0x1ce2358c32b057d 0x562428c7470786 0xf0c39d45358a6a 0x9c421048cd8e92) (w 0x1c441e38740922b 0x9f413d8336878f 0x26604c892e9277 0x124a497c2210cc9)))) (q (q (q (w 0x174c48f844311d6 0x1fb61f587ed0a6e 0x2532475c15308f1 0x26405b8127016a) (w 0xcec5524949922e 0x257e0f28b209297 0x1eda4b3c4a90991 0x1ede19c833504de)) (q (w 0x1eda4b8c26f066d 0x245c1e3894905da 0x49c04c80b50166 0x1f9c12f43c7816e) (w 0x108417f83f31276 0x29042d383370846 0x13bc05a840b04e2 0x49c05b8099078e))) (q (q (w 0x97c50d88608fcf 0xcdc19c82ff078e 0x2dc0938099016a 0x291c17783f6922f) (w 0x257c4c74949878e 0xd5450d851110a2 0xcdc19d8949122e 0xf1c27780b50672)) (q (w 0xd5609380b70132 0xcd4288833b12bd 0x2dc05a82e30bda 0x2c9a288c099024e) (w 0xfa42288411023a 0x144412f8a4708da 0x153c428898f084e 0x9ac13084ef10c2))))) (q (q (q (q (w 0xf1c3f383550572 0x2d40598a130132 0x49c04c83c7016e 0x144617783f886ab) (w 0x1f9e1388a410fc6 0x153c48bc1d711d9 0xcd419d8b209293 0x279c0e58031039e)) (q (w 0x1f9c4c7894901ea 0x13bc509886110a2 0x2dc05a80b30386 0xd540938099078e) (w 0x9ac50987928fcf 0x2cc1aa87e704a6 0x2dc0938099016a 0x2cc5094355878e))) (q (q (w 0x2641e380b7016a 0xcec19b47e7824e 0x25263f3894890a3 0xfdc19c82b9128d) (w 0x279c0c781930062 0x70c4c7894901ea 0x49c1e380b7016a 0x2b0a4afc0990fce)) (q (w 0x2c1c21082ff1276 0x2d44af82711482 0x21841e380b7024e 0x108a17fc7e70132) (w 0x14461388a410a22 0x279c0c7834f1311 0x14444c7894901ea 0x153c43182ff1322)))) (q (q (q (w 0x2dc05a81c30fce 0xd540938099078e 0xb8c182833481eb 0x474109892485ff) (w 0xd56108820d060b 0xfa4249817d1312 0x2cc0e181b70fee 0x233401882d104e2)) (q (w 0x2d41e38a4105de 0x14dc48f80b7024e 0x153c07a80e902ba 0x73c0f845118132) (w 0xc4288861b0392 0x2d407a80e91482 0x2641e3854f016e 0x251c4c84511824e))) (q (q (w 0x263c074841707d6 0x64c46683f7031e 0xc419c82b904c2 0x70c288810713ce) (w 0x2dc09380b501ea 0x153c0b18099078e 0xf1c50980f501d2 0x49c04c80b3016a)) (q (w 0x70c42c4099816e 0xac06040f58132 0xecc1be4107811e 0x3a40f84163810a) (w 0x7240e681cf078f 0xaf220bc37f0062 0x144604c894f12a2 0x13ac253834515f1))))))) (q (q (q (q (q (q (w 0x17443cd844108aa 0x494514855f0ac6 0x18ec13f82910e8a 0x1d2c06183b302c6) (w 0x49c10c821b0cb6 0x3d424b894f016e 0x84c04c82cf0e3e 0x153e0be831e82c7)) (q (w 0x23c0928acf0885 0xfcc1368745075e 0x49c20e842107d2 0x125c4a7874101ea) (w 0x25444c2461b8132 0x125c092874509ea 0x1d0423d80f50132 0x9b4047815b059e))) (q (q (w 0x10940f880e90842 0x253c59084cd0e86 0x1eac04c80f5092e 0x9042b1879b0abe) (w 0xb3c09381d702c6 0x12cc15085f883e3 0x186c212860b08fe 0x5dc3a484f509a2)) (q (w 0x6f43a180e902fa 0xcfc18c88ed1166 0x11ec07a81d703e2 0x26438f873f0df2) (w 0x1e6c2af85d110ca 0x9042b285eb0ac6 0x7c60b182cf0d96 0x157c3d5815b01e9)))) (q (q (q (w 0x105a0b1c1630482 0x254415e80b3016a 0x2dc0b181250e8a 0x3d404c8497129e) (w 0x2d609381f1059e 0x72c0b1c029038d 0xac01881c883e3 0x12ce0c7820c882f)) (q (w 0x24407a818f06a9 0x125c05a8899024e 0x1fb448d45f98132 0xa4415c874507f2) (w 0xc408e874906fe 0x8341078175032a 0x226404880f50386 0x17e43658497016a))) (q (q (w 0xb3c04c8127129e 0xfac22b89048c17 0x1fdc27387430e96 0xae41c0874507f2) (w 0xdfc1bd827f0522 0x70c0ca80310e92 0x125c05a88990122 0x264093894f0bf2)) (q (w 0x2c943058213059e 0x24407a860b0426 0x125c05a8899024e 0x173410844e78132) (w 0x70c01485cd8122 0x24427380c10a22 0x125c09380b51132 0x139c06088d50132))))) (q (q (q (q (w 0x49c05a88990122 0x1d1a05ac099092e 0x2d404c8729078a 0xa4444883f4816b) (w 0x2c6c1bf849d1132 0x129c254874905e2 0x1e6c0ad84cb023a 0x90c2af85630f56)) (q (w 0x1d2c31d81e5068a 0x2d41e2849709de 0x139e07a8099129e 0x1d243658887063d) (w 0x84458d8175031e 0x196c1148925023a 0x13bc3a584e70186 0x3d405a83c5024e))) (q (q (w 0xaac1e045f9816e 0x2544228837d06fe 0x17e444c81250e8a 0x196c1148925023a) (w 0x2dc09384e70186 0x13bc1e2874b01ea 0xf0604c80b5092e 0x226403882b101e9)) (q (w 0x49c04c84970122 0x139c288874489cf 0xf143a583c10166 0x2d427780b7024e) (w 0x2dc05985108783 0xac439340b3824e 0x1c404888990166 0x13bc39680f5024e)))) (q (q (q (w 0x2d404c83c1092e 0xac601584a08167 0xd3e277834f0e59 0x6f40ba85cd0419) (w 0x21f4121855f10ca 0x3044a1803d0d8e 0x56c08e8b1a89cf 0x157c21187ab07f2)) (q (w 0x23b412180e90e4a 0x1446363887d12ae 0x14440c789651649 0xdfa273c4e70572) (w 0x1adc1214511958a 0x30c08e863703ca 0x8a436f8657041e 0x13bc39682130436))) (q (q (w 0xf0409380b70166 0x173607a8099016a 0x299a273c4e70a21 0x3d40e184e712a2) (w 0x2d405984ef0e5a 0xf04093894f092e 0x254447141c38132 0x70c44c834f0e4e)) (q (w 0xf0405a80f5092e 0x18da059c0b30132 0x195c43480c303ca 0x12a4588839907b6) (w 0x158444280b30e56 0x1c7c39685cd0482 0x2dc09384ef0782 0x56204cc099016a)))))) (q (q (q (q (q (w 0x8740ff40b381d2 0x10c43d40b582ee 0x2640638a07016f 0x12c03740f59066) (w 0x49e04089b680df 0x1be025809900de 0x1bc32c8229114d 0x2dc31c84f10e7a)) (q (w 0x3d41e588330132 0x1bc2338a06816f 0x1be41986b90cb2 0x18e402580210175) (w 0x14aa010c83303aa 0x56c5008213023a 0x15a429f806f047a 0x1cdc090843e80df))) (q (q (w 0x1cec20e83f307d2 0x12c425784251502 0x181c26584cd0952 0x282c39e806f0bb2) (w 0x26419d84f309e2 0x3c437b86970e62 0x280c074802101d6 0x3d61e580b701e6)) (q (w 0x5de23f85130991 0x132c111833f1501 0x2a420e1c51309b6 0x137425884af059a) (w 0x18640bb81c309ae 0xe0450585ef0c0e 0xf9c39e84f300de 0x26401080f509e2)))) (q (q (q (w 0xf2c37b86970e62 0x2492010c0b701d6 0x10741f987370242 0x17ec25884250e76) (w 0x1cc41a284cb099a 0x158c3cd83cb0dee 0x1be0ea82290486 0x1cf207ac4f10131)) (q (w 0x196450380f500de 0x280c01080c5018e 0x3a407980f101d6 0xf2c4198099016e) (w 0x3142bd86588043 0x63c0168a010176 0x20cc04c80570392 0x8436481f101d2))) (q (q (w 0x15c41940218796 0x1cec254873c80df 0xb41e381cc816f 0x73c419806f0176) (w 0xfcc39b40f18042 0x23b425281251406 0x153c45f873b124a 0xb404680811402)) (q (w 0x7bc02580bb005e 0x20cc04c84f10e7a 0x217c01081cf0796 0x13c442040f181e2) (w 0x7340c9873b0952 0x2cbc0f7806f0132 0x1eac3cd83450996 0x281c121855f0ac6))))) (q (q (q (q (w 0x840e780f1018e 0x861e588330132 0x201a078c45709b1 0x20cc42683cb1096) (w 0x21e439d41218042 0x8a41a285fb10d2 0xf2c04c84f10e7a 0x70e253886882ef)) (q (w 0x217c01581d502ed 0x31432c806f0052 0x26409080c7140e 0x157a037c3cb1066) (w 0x21b411f80e90a1a 0x28020f7c1d50432 0x31432c81ef011a 0x26409080c7140e))) (q (q (w 0x212c03780c100e2 0x84502884d0796 0x23406041ef9066 0xbc3d98176843b) (w 0x3040f786c9005a 0x281c062865900de 0x212c04c8121018e 0x21341e588330042)) (q (w 0x7941a28b208043 0x4861f5848e80df 0x5de22782a708a5 0x1d1a0f7c2c70db9) (w 0x22ec000434f858a 0xf1e02483248783 0x1b1436a82c30d95 0x1a14039866487b7)))) (q (q (q (w 0x11ac22744978dda 0x113c475820e89cf 0x260c276450d82ee 0x8422bdc21b0a23) (w 0x23c42a45cd8122 0x182e16286dc8bf3 0x39a30dc2c30db9 0x23ec4cf46b78cfe)) (q (w 0x1f9e114838f0f67 0x14aa3f6c12f01cd 0x18842de48078462 0x4140b34841893e) (w 0x876025821c820b 0x14e0298065017d 0x40a3d8c7b10995 0xdfa081c0bf0032))) (q (q (w 0x2aac139484b8062 0x73401685c2909b 0x217e1f9842290b3 0x82a430c3f30839) (w 0xbc25048638356 0x45c089816690db 0x21ee130842290f3 0xdfc51080190529)) (q (w 0x226630586e29123 0x1c6a453c2cf0ea9 0xb1438c48b3858a 0x4c4237844e9177) (w 0x4bc4bd820e919b 0x218e0d2886291d7 0x19a2476c2c512a9 0x1b8a48dc3870712)))))))) (q (q (q (q (q (q (q (w 0x31c05f493b811a 0x14e02880529287 0x1ce24a4c0ff003d 0x18a24a7c70b0586) (w 0xd2c31c49518696 0x7be0f786ec92ab 0x228a4abc2ef1355 0x288414a48a3811a)) (q (w 0x22444e4429586fe 0x224609a809105da 0x154e4b588ed0aa5 0x83a171c2e304bd) (w 0x23cc248495f8122 0x25ce00f80c092d7 0x1cf24bbc2c50e15 0x246e48d86590732))) (q (q (w 0x1b424bcc9990e31 0x4d458f498387d6 0x262609a8452930b 0x199242bc4a710ad) (w 0x1c2a4c5c655058e 0x23405e498f858e 0x26464b78294817b 0x183a472c91b11c9)) (q (w 0x115c341486d90da 0x5c40b786b69333 0x271e09884e6934b 0x4ee06d813b10f1) (w 0x21724e4c42708fd 0xa7c42249cd8672 0x27e6045837a93d3 0x10fa2f8c5f10821)))) (q (q (q (w 0xe1c33c4a01824a 0x9f413c87a69407 0x282e07d8946940b 0xd9c1b4833f0511) (w 0x183443988350646 0x28c324838f09ae 0xbc401786791066 0xb4433b867d0ce6)) (q (w 0x2bbc25384bd0366 0x11b43448623004a 0x2a1c22a82ab055a 0x19fc12c8299051a) (w 0xa2615783f3086e 0x1adc2188a0b0839 0x114c50f814b032a 0x131a156c3f3150e))) (q (q (w 0x1924212856b1216 0x36c0a480a313c6 0x19c40ba81370ada 0x1adc21884848293) (w 0x11240a489c7134a 0x2a34074880c8293 0x135c2188619083a 0x113c27384550d6e)) (q (w 0x19ec1c383410292 0x526337817509e6 0x5540a980a30c91 0x1a2422a847906d6) (w 0x55621a89e28147 0x5aa1b5c0db0262 0x4dc07d841d0232 0x28c452836b0d6e))))) (q (q (q (q (w 0x64c01686710292 0xab413f82b9032a 0x12d433c88330d12 0x133c25384b9061a) (w 0x169431082e9093a 0x9b433b828904be 0x9841f9867f04e2 0x526278897e8147)) (q (w 0x1a14144c4f30cf5 0x28c33a82c7058a 0xab61a286108147 0xc36234842f04bd) (w 0xc3421a8253143d 0x1adc57784b9096e 0x45433f814b0892 0x28c3d383f30846))) (q (q (w 0xac0e487f688d3 0x12dc33f84b90c46 0x28c57781a9035e 0x209c05044b587e6) (w 0x1dc1c083870c92 0x13222b5c36d06ce 0x15ac2cc879b03ae 0x19dc41982ad0c56)) (q (w 0xbc4177802f0cf2 0x19bc25a81570fb6 0x1a24168802b0392 0x6bc0da84b70c46) (w 0x129c25c81a90366 0x10941f9867f15de 0x2a1c13f80a30f4e 0xc0c25e41a988d2)))) (q (q (q (w 0x1344018849f0352 0x64c3fb41b587e6 0x13bc0a486848607 0xc0c25281b50d12) (w 0x4540d486b70262 0x28c3d383f30846 0x1adc0c686208293 0x45433f84e7061a)) (q (w 0x113c05187a70846 0x15120d4c3f30292 0x1adc237862304aa 0x45433f8031031a) (w 0x113c05187a70846 0x6d60d483f30292 0xc0e35b846f0979 0xc0c07084b708f1))) (q (q (w 0x6a40da849f0c42 0x4540a4844f02ee 0xfcc05187a70846 0x5260ea893c8147) (w 0x6a61f587d914f1 0x18ea0dac3450c5d 0x18da181c341068a 0x2162234c71f0696)) (q (w 0xc0c234446f80ae 0x11a61fa84a48607 0x5aa051c0a30d0d 0xaf225ac119022a) (w 0x239214bc253052e 0x26ea273c38106f6 0xc3c010454586a2 0xf1e1e983c68043)))))) (q (q (q (q (q (w 0x279228fc3cb0a3d 0xf54055456b879e 0x16661e688128adb 0x2ab228ac3cf0a29) (w 0xf243dd461187a6 0xc36203830c8fb3 0x2afa311c8d90c45 0x23c4c847db879a)) (q (w 0xed61ff83b49027 0x2a022c6c3cb0b19 0xffc289482787fa 0x16d61fe85b48a27) (w 0x16fa2bec3c50af9 0x65443643cb8796 0x20d61e68a2c8b7f 0x127a0a5c14b08e9))) (q (q (w 0xdea42cc621097a 0x50c422486d8702 0x25fe1f584129217 0x19524c8c2910579) (w 0x98c3b249a5858a 0x2042e149bb8e36 0x15c0c981cc93cb 0x9de14b82769417)) (q (w 0x2aac21a4297962a 0x15c0e64a13883a 0x28b601e81c4943b 0x2282523c4270ec9) (w 0x14405d48a180ae 0x2a0609b844e94fb 0x2a46227817708f1 0x1d7a552c4270ec5)))) (q (q (q (w 0x21342114aad884e 0x227402b889e909b 0x12a4396489f80ae 0x4c40b34ab98e56) (w 0x2b0e013820c957f 0x2102574c0550391 0x3f41fa4aed8322 0x2be60c88ad110b2)) (q (w 0x1d7257dc2d90919 0x39c57ec7590952 0x2c1616387189603 0x39a58fc2c70e35) (w 0x60c0734b258806 0x1dbc254876c964f 0x2cc62548b049653 0xe3c4c74b33963e))) (q (q (w 0x6d60da86c6931f 0x83259bc4270991 0x14aa425c0931096 0xbac24e4b39826a) (w 0x2cf60c8820a9677 0x19ea59fc12f02cd 0x9e44df4b41858a 0x19224dfc3350672)) (q (w 0x9c0e64b438116 0x9c1084b4581fe 0x2d2648f848e968f 0x53e548814f089d) (w 0x7225a5c27f06fd 0x3fc0e34b4d80b6 0x21b6168886c969f 0x7240e580fd164d))))) (q (q (q (q (w 0x297e52f8b1096a3 0x215e1b4885709b5 0x19d2412c82507bd 0x1744a04b5384c6) (w 0x2d5e0be81bc96ab 0x2d6643188791649 0x107408d816316a1 0x8b41064b5181fa)) (q (w 0x2a165428a4896b7 0x13725aec4f30131 0x248a5afc4570452 0xe045af86190ad2) (w 0xeec5898a0696bf 0x19045af86290752 0x273c5834b5f8132 0x26431e87df054a))) (q (q (w 0x13cc5af864296c3 0x97c323826d1436 0x281c1d183a5074e 0x2d7e04c863d16c2) (w 0x18c408e821312bd 0x22143fd815b09ba 0x11fc2f785e70a7e 0x190a5b0c42708ae)) (q (w 0x643168b6109e6 0x18ac323863f0132 0x277c320863707a6 0x2d7c1c083730522) (w 0xf4c3158099074e 0x18ac04c89a70c6e 0xaea4d3c63707a6 0x273c5afc33106de)))) (q (q (q (w 0xe941d1825f04d6 0x269e31e89a70132 0xa941328961137d 0x20fc3144b618c7a) (w 0xbbc12f86450776 0x9ac4b0833505fe 0x18ac010863d0576 0xf845038639079e)) (q (w 0x26ba17fc099134e 0x8417f8b6112c2 0x18e41e7862b140e 0x191a17fc099134e) (w 0x26417f83bb89e2 0x18ac19789d885ff 0x27bc1b8809907aa 0xbfc31a83d10c6e))) (q (q (w 0x269c4b08336934f 0x18f44f783a5139e 0xf5431586370132 0x269e17f863507a2) (w 0x273c4d389610669 0xf541d286370c56 0xbfc31a89ef07a2 0x39a17fc63d0132)) (q (w 0x1c4407349618ea2 0x276629f87fa934f 0x18da2abc1250aad 0x141a503c049007e) (w 0xd2c3dc450781e6 0x2d8604c87490c8a 0x2d8e1e683cf0ce9 0x281c31780410d8d))))))) (q (q (q (q (q (q (w 0x56c3ff851496cb 0x2d9e3a080e68fff 0x13b25b4c74d01cd 0x57c27649d993b2) (w 0x4943ff415f81e6 0x24fe175893e8fff 0x9ee13d827d0ee5 0x9ec12f830b06e9)) (q (w 0xbac1bd8a21127e 0xdd61ea862684f7 0x18ea313c049037d 0x4740ac4b6b91c2) (w 0x59a5b7c20f16db 0x8fa5b8cb59029a 0x12040a74b7383aa 0x117c26c4481889e))) (q (q (w 0x127c2dd84a70a02 0x4b25bac3e907e2 0x4b60ff82010022 0x2dde0c982b10391) (w 0x2042158c0290561 0x115c50047a38f46 0x2de60eb893c9403 0x29ba5bdc1910941)) (q (w 0x3844e94a6f8062 0x36c0748a1293a7 0x2df608e813702b2 0x1ca25bfc7eb0a29) (w 0x1c9a5c0c4f31392 0xfa422a8439089a 0xb3c38f443984fe 0xfc41508a6c9707)))) (q (q (q (w 0x13ec06c85290aea 0xd1c2768569118e 0x129c24f8ab894db 0x1e6c40684c902ea) (w 0x13bc2768847151a 0x12c45784b8596ba 0x2ce436f4af18952 0x1cb45c3c2130436)) (q (w 0xe442ba4b8989de 0x2d745c4878c9717 0x2ae25c4c7270e52 0x132408e8213167a) (w 0x1b1c36f8159047a 0x264c42785690f36 0x29e42768847170a 0x78c277872d16ba))) (q (q (w 0x1ca41f480ed0852 0x29b24c9cb890d5a 0x89c06c8575072a 0x13b42b482410446) (w 0x2d7434a87210dea 0xd1c4c984ef0e5a 0x29b639484f30e3e 0x2dba142c2230509)) (q (w 0x131c38e840f0116 0x89c36f8af10c3a 0x195c12082130436 0x15a43cd8a6d14b6) (w 0x29e42768847109e 0x1c845c486ad1326 0x13cc38f8b5d0d2a 0x103e39484ef0e5a))))) (q (q (q (q (w 0x12a4257845d0b29 0x1e6c2f584c908fe 0x165611e85630aca 0x136c26c82fb0769) (w 0x9044c9c561110a 0x16540f184c303be 0x130e34a87210dea 0x1ed423f845f15e1)) (q (w 0x158c2b2879b0bd6 0x78c1208a6d884e 0x1a5439084c30faa 0x1c9c5c3840f084e) (w 0xd9c16b83f08987 0x1c7429485710706 0x1dd414885db0bba 0x10e40a18709089a))) (q (q (w 0x11fc16482c308aa 0x29e43dd85eb03ce 0x1c9c1f487210dea 0x1cb4278871f0132) (w 0x11fc164890a86cf 0x176e2788b828873 0x103c26185dd8e5a 0x16540ef89928987)) (q (w 0x5640768a6d15e2 0x1cb4227845f023a 0x2644e484f108aa 0x15943d587c30bd6) (w 0x1a5439086f50abe 0x103c213872707d2 0x130e12084c30d5a 0x7943eac8e10c6d)))) (q (q (q (w 0x264e0e7887d1217 0x17ac4e484d50992 0x109c2b185650f36 0x2ea536c21b0dbe) (w 0x29b41214b3d91aa 0x86c36f899314db 0x103c21384c306ce 0x20cc525885c881f)) (q (w 0x2a440a9852a8987 0x2ae25b7c135089e 0x28925c1c4a71492 0x1fbe3f78b858056) (w 0x73c43e89350dbe 0x11fc2f785690486 0xe0455b45ef8e5a 0x115c21385ee956f))) (q (q (w 0x1cac1f48b898e5a 0x1ee2207c40f07d6 0x10e41a387b505fa 0x1e34121819f03c6) (w 0x15a434a87210dea 0x109c423879b09da 0x26438f8a790bd6 0x103e2078b8d89e2)) (q (w 0x2e3e0e787ef10f9 0x2e4627789350e59 0x2e445c9c8e10dbd 0x73c43e81e50c6e) (w 0x2d7427685690486 0x103e2078b918e52 0x2e561ca83910aed 0x2a425cbc1e30991)))))) (q (q (q (q (q (w 0x4b40ff813d023a 0x58e0b18940825b 0x73c43e8b9981fe 0x2e6e20787251022) (w 0x130c36380ff1439 0x103c39283e902fa 0x28760ba84f309a2 0x6645ba842b172d)) (q (w 0x1cac24f8859094e 0x4b40ba87c3143a 0x158c3e588850f36 0x55c5cd855f0ac2) (w 0x13441f486950e42 0xfb42dd85330e4e 0x86c2798729081e 0x2df4227412d8dbe))) (q (q (w 0xa7c2ba453389e6 0x115426c84dd095e 0x15843d588850a66 0x1ab449a85338abe) (w 0x1bd436f821b025a 0x1c9c39283e90e42 0x4b620783ed0b72 0x10945a8887d0991)) (q (w 0x564074841d1426 0x1c8c227811d0266 0x13cc207872507d2 0x158c3cd855f0f56) (w 0x206414284d8943b 0x1a543908a1d08aa 0x1ca420783ed0b76 0x13440968b6f0d5a)))) (q (q (q (w 0x22141f4872709e6 0x28762b285eb0ac2 0x107411384250b29 0x6ec07580e915e2) (w 0x127c363887d02ea 0x1bd42538ab91706 0x103c39286950e42 0x13440968b6f0d5a)) (q (w 0x13cc39483e90e4e 0x157c4328a1d0b2b 0x14142ca84c8943b 0x3a40ae85390f36) (w 0x1404084842b1426 0x264c11e8223044e 0x4b45b786ad143a 0x1c941f486950e42))) (q (q (w 0xfb42dd872709a2 0x4262798729081e 0x2e2a096caed0fdd 0x2643044395872a) (w 0x14e636f8109126a 0x4242cac0990f85 0x1f5436341098abe 0x89c28081d303c2)) (q (w 0x90c0e782410446 0x14e408486950e42 0x42620783ed0b76 0xa7c17e84a91515) (w 0x1ca422b899f09b2 0x86c0f0c7c316ba 0x221420787210dea 0x14e6084855f0ac2))))) (q (q (q (q (w 0x782304cb5d0f85 0x221420787210dea 0x786084855f0ac2 0xbdc41e8a2b0921) (w 0x12a414f85770716 0x14042dd83ef14e2 0x124622b847f0856 0x1ca2304c6090abd)) (q (w 0x89c32b86090922 0x78410982230452 0x22142f585390dbe 0x157c2b0856511e6) (w 0x103c34a87210dea 0x24d436f41098212 0x21f412141e18212 0x14e64c982428923))) (q (q (w 0x1072084c1e10212 0x10c458741e1965e 0x21c0c4820c8c13 0x284c08d81628fab) (w 0xfa40b1c82101fe 0x1fbe277840f0e4a 0x1cb42cac4f10b29 0x157c50ec1091327)) (q (w 0x1cb43f7887d0486 0x47c28047ef8212 0x28742f9411f82b6 0x140421583669457) (w 0x16ec5158217042a 0x103c34a872107da 0x1cb427787290dbe 0x1fbc35689d90212)))) (q (q (q (w 0x1cb427880990dbe 0x12ac26341098212 0x14e21b3c439068e 0x42450e840f8abe) (w 0x85c10a8ab28213 0x284a21cc2410486 0x7c2255c41d096a 0x14e620e8a130236)) (q (w 0x130a095c0150255 0x5d407481cd00ae 0x1df43e181ff0826 0x113c08e81090f96) (w 0x58c392842710a6 0x13445b786df170e 0x2ae448147ef88f6 0x1fbc22a85ef08fe))) (q (q (w 0x58c3928427170e 0x1c722f7c4d108f6 0x9fc1c087ef86ee 0x28e453882d106ca) (w 0x174447988850626 0x2ae42f285e7147a 0x115c5c4847f0e56 0x42426885ef0e4e)) (q (w 0x11ec0b18725084e 0xd945c6872c86cb 0xd9623d81630e4a 0x179e2538aef1571) (w 0xed4227811d0169 0x132c215845505f6 0x179c26484d909b6 0x158c3e588850f36))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c11e855f0ac2 0x1a5437a8b6f170e 0x2d626886c708f6 0x11fc09184af101d) (w 0x10fc55384d9102e 0x15942e888850bd6 0x20443d1855f0ac2 0x265a2f3c4570436)) (q (w 0xd8414e84af0566 0x10fc4cf84d9002a 0x17443e188851472 0x115c11e855f0ac2) (w 0x20c0458832802b 0x1f0c21f811d041e 0x4ac21f429d8ba2 0x832095c4571472))) (q (q (w 0x2a340dd8175010e 0x1074074812b0bb2 0x1094213842b0e4a 0x195c14e85e508fe) (w 0x84c1118229044e 0x115c2f386df002a 0x1c8437a80b50e4e 0x1b1c0ab81090d2a)) (q (w 0x2d61b2887d0bba 0x3b4095c5130991 0x1e6c29c8725084e 0x1a5437a823d0ac6) (w 0x7c20ddc0e908f6 0x3a40dd81f1839e 0x1154227811d02b2 0x14cc06c41bb8f56)))) (q (q (q (w 0x158444281f5102e 0xace2b285eb1032 0x54c159852b0dbd 0x4742278a91027a) (w 0x1c9429c80e902b2 0x1bd42b285eb1702 0x1ab423d86950e42 0x1eac0dd824109a2)) (q (w 0x130426c413d8d5a 0x4f609e85f28377 0x1c8c5a887d509f9 0x29b40e7890a8567) (w 0x113c09982b30e4a 0x1b7c11486570426 0x2cf2099c13d0436 0x27a2159c083018a))) (q (q (w 0x28f429882f70856 0x115415984c314c2 0x2e0c096872b0266 0x8a411386df0cae) (w 0x4f410982230436 0x42434a87210dea 0x11ec27a84d108f6 0x2a42099c4d1016a)) (q (w 0x107406d80e916da 0x1094095413d93c6 0x3cc0758725027a 0x1154227811d02b2) (w 0x1ab423d86950dea 0x158c3cd86c709a2 0x1c94212813c81d7 0x17ac0758b8108fe))))) (q (q (q (q (w 0x1344356847b0aca 0xea40458a4e81d7 0x1f0c095c83310ba 0x8a436f86570566) (w 0x3ac11e88110426 0x135423f40eb8f56 0x14ec09e43658992 0xd9421284270e4a)) (q (w 0x1b7c32b82b30256 0x8f440882130452 0x3ac2af85e50bfa 0x1c9c099887d09ea) (w 0x134405a86ad08f6 0x115c41884d881d7 0x8a414e86568267 0x2e0c099813d8426))) (q (q (w 0x4242e88a010dbe 0x521b2c45709a2 0x25920ddc4570376 0x15d41c5883d031e) (w 0x195c5c184d7053e 0x8a411380d90dbe 0x20640dd82230436 0xd942f2860d08fe)) (q (w 0x42434a87210dea 0x115c26880b50d5a 0xa7447741bb81d6 0x1b7c10982290cae) (w 0x1bd443e85e7002a 0x115c08486950e42 0x113a075c1bb01d6 0x3ac4c941bb900a)))) (q (q (q (w 0xd1c1c187b8853b 0x10e414885770e3a 0x1c8437a86df128e 0x1c2431b88e10d2a) (w 0xb2416181cf03ca 0x13c438f80990486 0x20442a43658abe 0x157c1b284908717)) (q (w 0x3ac39680b5053a 0x3cc20943658e4e 0x1fba21cc725084e 0xe04168836304fe) (w 0x247c3dc848d087a 0x1314260847d0bae 0x1cac1b38a7914b2 0x1bd44ec86df171e))) (q (q (w 0x26408486950e42 0x90c0f181df0482 0x17942af84f10e3e 0x1cb41b2829d0bfa) (w 0x2d605a86ad01d6 0x63c57080270d4d 0x132417b882681d7 0x1e6c588829d89b2)) (q (w 0x8f42b08563110a 0x5d40bd81c7039e 0x1cac55c848d091e 0x1a5437a83f301fe) (w 0x5ee396821b0212 0x1c2458a8a1b1065 0x1c945268261056a 0x4243e1817b06c7)))))) (q (q (q (q (q (w 0x3aa0bdc8f30efa 0x3a4075436581fe 0xd9439284270826 0x5ec36f877d0212) (w 0x3ae35687270b2a 0x5ee3958ab91201 0x5ec1b1c3f306c5 0x1df405a81090f86)) (q (w 0x136a1b2c6c711e6 0x158c442879b053a 0x82c109823d0ac2 0x1234247817502f2) (w 0x1a5437a872b1572 0x4aa14ec72d0212 0x84c11486570566 0x1f0c1b1829c8257))) (q (q (w 0x4d4479877d0212 0x2d41b286df10fa 0x1ab407585db0d8e 0x2652075c727016a) (w 0x117414ec35f05ee 0x158444284d909b6 0x24d41afc7210dea 0x4243958ab9091a)) (q (w 0x1cb410d87c311e6 0x131c17d84da86c7 0x117415a851304ce 0x22143cd85eb1702) (w 0x1bd42b085630aca 0x26421386950e42 0x34076893504cf 0x1c942138a4d0826)))) (q (q (q (w 0x42410d836307e6 0xad63e1872d0efa 0xbd40ef81e30769 0xbd626384c908fe) (w 0x11f426b829f0539 0x22143cd85eb05ea 0xa762b085630aca 0x7940e4804d0c6d)) (q (w 0x4ac04c42f5839e 0xa7417a823c8257 0x2ae4246848f02ea 0x1a5439086f50e56) (w 0x1cb436f812b0212 0x2b441338ad2853b 0x104c00680e901da 0xfcc3928427149a))) (q (q (w 0xad436f812b053a 0x23cc3be81090f86 0xd7c11e40ed8e5a 0x5ec24686df0256) (w 0x1cb4084872b1572 0x4ac1f984388257 0x1df408487c310fa 0x2d407686c711e6)) (q (w 0x3ae39380eb0bb6 0x179c00a813d0dbd 0x42434a87210dea 0x28045c9401588ae) (w 0x79431b8b990d5a 0x42400a81cf10fa 0x3ac21b83f50ba2 0x25d200ac5dd016a))))) (q (q (q (q (w 0x23ec26c40b585e2 0x1cb400a885281d7 0x1b7c00a840e81db 0x10fa00ac5db01da) (w 0x545c840ed8bae 0x3fc0e782dc802b 0x21e443181f28213 0x4f60c782108257)) (q (w 0x17120bdc07909ed 0x15a440842678792 0x21741488832853b 0x17cc3bf8514856b) (w 0x644c842dd8436 0x2214455885685eb 0xd8e1d28afe86bf 0x2aaa1b2c2c70e11))) (q (q (w 0x1dfc053436787e6 0xaa2053c23b0abe 0xe9c419423b8712 0xa444a342a98132) (w 0x103e0bd84fa8793 0x19da209c1250a21 0x21040e4443996ca 0x11f609281fe887f)) (q (w 0x5fa248c3eb0925 0x174c221417f94d2 0x71a261c3eb14b2 0x2b920d3c1a70356) (w 0x12a433441c78326 0x75c32745118cce 0x14e63f586108a67 0xf7a2cac2cf0edd)))) (q (q (q (w 0x84c3c645db8682 0x8440a382388bbb 0x143c03f4239841a 0x1dfc3084007800e) (w 0xb2c2bb407f8abe 0x74c121433d867a 0x12443b80a88a1f 0x14e629c85b28bcf)) (q (w 0x22ca2f7c7eb00e9 0x176c2f9c9a50732 0xf7c1c389768bb7 0x19de16187668c6f) (w 0x1a560eb81e50c5d 0xc3c5b280430c55 0x79c18a83688d5b 0xc563dc87bb015e))) (q (q (w 0x18421b4c50900e9 0x280c344472390e2 0x1994114876e8f47 0xe5c1c985768f97) (w 0xe5e1148a5e8727 0x131a18ac07d0629 0x72a3f7c40107fa 0x57412180e9039e)) (q (w 0x19bc0eb85c4901f 0x1c7402486c88b8b 0xcf6280833c8e3b 0x135c26d82a108c1) (w 0x205e1428b9488c3 0x19a418c07d0d81 0x2ba2429c037009a 0x1bb20c3c1e9030e))))))) (q (q (q (q (q (q (w 0x115c38b48578586 0x75c36248638e2a 0x21de0eb8aa290e3 0x211208fc11f0aed) (w 0x211639886970dee 0x21f63b583870e6d 0x8de11b8151013d 0x39a477c3f30f49)) (q (w 0x17bc2cf4145828a 0x1bb409287668b3f 0x1bc428a86888bdf 0x167e2cf859891f7) (w 0x240638d82c70edd 0x1d82481c75501cd 0xd2c31a490b84c6 0x191a4b2c3df058a))) (q (q (w 0xd2c31849778696 0xf7c1c388b29327 0x25941c389769167 0x218c26e48b39166) (w 0x2ae426d49658e36 0xbf40d049958e5a 0x1cf44aa86368343 0x23ec39e46379166)) (q (w 0x1bc403e873c9167 0x265e12c835a91f7 0x267e37881250ed5 0x169c27f8acd0fc5) (w 0xcd24d2c40b04e2 0x101420d49d98b6e 0x2806138833693d3 0x682484c7c31211)))) (q (q (q (w 0x1ee43bd85fd0592 0x6120d0c4270f86 0x2ca40904185809a 0x1ce2090c76d0ece) (w 0x1072164c66513fa 0x1ca24fec0fd0232 0x170a1a1c6430686 0x101413d4a03811e)) (q (w 0x1f5611587d484f7 0x1ab21c5c0c30715 0xf0c11d46ad836e 0xf0e0148ac28477) (w 0x2a1250ec3d115b5 0x65447c4a2b8306 0x185e1e8861691f3 0x1efa0bfc3ff02fd))) (q (q (w 0x37457c43ff87aa 0xf161e285da949f 0x1d822edc3f30939 0xf2c37a41218242) (w 0x712534c2470e0a 0x213c3fd4a6d81d2 0x2a2e5a98680950b 0x15d2548c4571391)) (q (w 0x26343a442cd859a 0x291c2548aa4931b 0x1b7c1a086e2948f 0x1b8c52d86509547) (w 0xd043964a5b8de2 0x109c5b44aa58e96 0x2ace4818b010992 0x11fa561c4970ad9))))) (q (q (q (q (w 0xbac1bb4ad3876a 0x2b96039820095b7 0x4740ff4af18442 0x13f41a08b6683ff) (w 0x2bfe055868495f3 0x2d4639483410e8d 0x68a5a9c3a7099d 0x63c5a64b6d806a)) (q (w 0x2df60c98b4c96eb 0x23b244dc05b1135 0x26e44f848ed913a 0xf6427a49b98322) (w 0x2e54142878c9703 0x1a7438083b49707 0x2e1e01881cc8d3b 0x97a506c77d1419))) (q (q (w 0xdea5c4c26b1092 0xe043fa8b8b8b6e 0x14d41204b8d8d6a 0x1340e280e90a6b) (w 0x39c5c6864303d6 0x84c1198231023a 0x63c259821116b6 0xb3c3aa8b810002)) (q (w 0x2341648684971b 0xb3c5c68093010e 0xb441c08a728593 0x52539c37f06fa) (w 0x2e3619d8341066a 0x19925c7c6030e71 0x28a43214b91955e 0x2e32514c5c30186)))) (q (q (q (w 0x1fd411d87b905a2 0x1bb402b8a290cca 0x1eec0f387c30abe 0x180c342423b8e72) (w 0x142437687390476 0x17bc261423b8f76 0x98438b8a1b0ece 0x543b68323143a)) (q (w 0x9fc16882ed05e2 0x1ee41c0837d06f6 0x180e3dd85910b06 0x2d4402682ed1719) (w 0xf6411d86030f1e 0x23c04087f48477 0x1ee42848aff0c07 0xbc5c680710f76))) (q (q (w 0xb24000823b004e 0x255211dc2cf0ec2 0x15431589930c02 0x4d409e42c9807a) (w 0x73c1f487e092ab 0x72425284a701d2 0xdea3f0c4a1039a 0x109c3f049938766)) (q (w 0x8ec02b88ec8fc3 0x2e345c886ec91db 0xbc04680810c06 0x180e16788ed004e) (w 0x77448482170b69 0x1f0c2af81e50a5e 0x1eec2848b8e83bb 0x190c02681c491db)))))) (q (q (q (q (q (w 0x240c0e781e501f2 0x84c116823104ce 0x8ec5c084b3031e 0x2aa11dc2cf0d0a) (w 0xa443b383eb03fa 0x1db419182630e2e 0xb4417682f10e52 0x23b44d1837b04fe)) (q (w 0x164428487b90702 0x296448f85d30f76 0x2e341768b8e91db 0x23b43c78b51009a) (w 0x1bb41ec87bb0a12 0x180c34287610476 0x2374342423b859e 0x8ec03882cf0c06))) (q (q (w 0x17762ee84b28477 0x3e40d6806303e5 0x2df453281cd0066 0x18e02d819305de) (w 0xefa0d6c0c314f9 0x88c530848f0542 0x17d44ca8aa51572 0x1bd43e1860d108e)) (q (w 0xe5a301c72b0e42 0xe5e39e865911ca 0xefa301c3eb0c05 0xb642988493095a) (w 0x1cb43b8876507d6 0x1fbc1c1838510fa 0x16443dc861d14d2 0x211c2fa879b0f76)))) (q (q (q (w 0x1c9c1c38602877f 0x1242301c7250e56 0x180c552449185b2 0xf641df8341068e) (w 0x180e0e7893c877f 0xb22396c4ef0e79 0x78c12142c980ba 0x187428488b290fb)) (q (w 0x13bc11d48b38f76 0x23b60d688b291bb 0xb2616485b71719 0x24f40ef81e3023d) (w 0x1d6c37886a30e0e 0x187429f8383070a 0x47e1a084ed0f72 0x191c1ec88ed11c9))) (q (q (w 0xe1437886a303ba 0x1d9438387b90706 0x142416441dd8c3a 0x13bc08f80150f76) (w 0x13bc0ee834b0002 0x22ca08fc23b0bba 0xf2c01e89bb113a 0x18742c887710a3e)) (q (w 0x13bc00a83410f76 0xb262ee823b023e 0x7762ee88dd03b9 0x23760b7846b0909) (w 0x2e3401886031699 0xb26164805b03ba 0x772094c1290405 0xb2403180150682))))) (q (q (q (q (w 0x2af43964063823e 0x59a08fc23b0dc2 0x47a0eec17101f2 0xc8a031c5dd00c6) (w 0x2af4377411f9376 0xd0444d80148593 0x9345c146038676 0xdec168853101aa)) (q (w 0x17f41c081e30fde 0x12a43e187b90f8a 0x5fa164c2c901ab 0x7dc091823f03c6) (w 0x124c221843d095a 0xdf4168827f0a62 0x174c1c0829f06f6 0x1ee41f5855f0bea))) (q (q (w 0x1dac3e1884714b2 0x1d9435187710de2 0x22ea091c47b0592 0x1ee41c0837d0522) (w 0x5206ac12301aa 0xb4414882ed023e 0x16441c0837b06fa 0x48c06a87bb0f72)) (q (w 0x180c11d80630bba 0x35611d84ef00c6 0xdea036c27900d9 0x35603180d505e2) (w 0xe0403186030f71 0x246c3dc406381aa 0x1cec41e839681ab 0x47e0fa83d9077e)))) (q (q (q (w 0x48e031808701a9 0x18c0db89c3023d 0x18c01781230676 0x35404088b2823f) (w 0x1b8206ac063023e 0x47c06a873d157a 0x9c0178b8c81ab 0x35603180d5023f)) (q (w 0xf6452d88bf0f19 0x35430180930112 0x2ac3d140d580c6 0x1ee428488e50102) (w 0x18c03883d90f76 0x17ca08fc063023e 0x2243dc8381099e 0x35408f8603005e))) (q (q (w 0x9c4f340d580c6 0x13bc06a411f805a 0xbc25240d58476 0x3540318123805a) (w 0x47c031417f87ea 0x2c9421988dc823f 0x6bc2de80f904aa 0x48c0e481cd0942)) (q (w 0x13bc0168027005e 0x5fc11d8063023e 0x73c536406381aa 0x47e02d893e81ab) (w 0x520bfca1b07f1 0x31405f42c98042 0x1a0c1e98726872f 0x19e41ea870a877f)))))))) (q (q (q (q (q (q (w 0x1bc323443396c6 0xc4418b85f0895b 0x2bf422b8a928623 0x1d343a887550eba) (w 0x177619d8099139e 0x17c633f83d50e21 0x17ce34083d50e25 0x180e34283d50e2d)) (q (w 0x1c9e31583d50c69 0x1924396c2290bf5 0x206a41ec6870d12 0xf3c340481b8676) (w 0xf3c34448b38e6a 0xf3c39948bb8e7a 0xf3438948dd8cfe 0xf3438b48ed8e6a))) (q (q (w 0xf3405b49098e72 0x22fc23e40b792f2 0x25e61fa81c688fb 0x25e4148802711c5) (w 0x26560c989e691c7 0x1a040c982f10fc1 0x6400a83d30d0a 0x238c4bc8991132a)) (q (w 0x170c1f1837a8fc3 0x217404c82f1011e 0xf5438d47e18fc2 0x273c53248e38d12) (w 0x2640e383f51532 0x1f863f082eb11b2 0x25e639c83cf0d09 0x19b635783cf0cd9)))) (q (q (q (w 0x18aa196c32d0575 0xb224cac639079e 0x1f224ddc7e100b6 0xcec25383e904c2) (w 0x299425084a50672 0x25e4459819305de 0x26ee3f082c91376 0x12922dec34d0b79)) (q (w 0x12824e1c19305de 0xbbc5328a150b7a 0x13c450ec0990326 0x26ec3f082c90132) (w 0x1c941e986808fc3 0x1ca41e986848e4b 0xc7447983129377 0xc443da87c90bfa))) (q (q (w 0x109c34388cf1242 0x1f8407a801507a6 0xc761df89bb0e4a 0xa4452582a91345) (w 0x20cc3f083f7063a 0xb8c4d442a990ba 0xb4422242e3935e 0x293418984c704c2)) (q (w 0x184c3be88f30f36 0xc4e21383eb0c1a 0x1d643a888e90eb9 0xa2c171874d0eaa) (w 0xe942ee431d84fe 0x26ac19d831d1346 0x26402d82ed1136 0xc7607a82a90fc2))))) (q (q (q (q (w 0xcec1a984651329 0x111604c89791166 0x3a40e787970829 0x29ec0e681c904c2) (w 0x16c45d844514de 0x22cc4bc84270552 0x1cdc1e78682888b 0x3d418e844508cb)) (q (w 0x26ac5a98874863b 0x26402d82ed1532 0xc7415487e107ee 0x73c40d8334888b) (w 0x19b40b281cb170e 0x47422a84270fe6 0xa340bb82bd089a 0x25e446e805b05c6))) (q (q (w 0xc7422288b30866 0xaa43f083f70132 0xc761898a708553 0x1d643a8875d15fa) (w 0x135a222c74d0eaa 0x115c3ac8afd0626 0xf5438c47978eba 0x1a0c1ea87148f6b)) (q (w 0x1ed63da86868fe7 0x2c2218ec4a90639 0xf3c343481b86a2 0x1ddc3e449a98e76) (w 0x1d4457e83eb11d2 0x23c51d47778eb2 0xa9e15389a28f93 0x18d2474c06f0c69)))) (q (q (q (w 0x25145c549af87a2 0x280a514c2a9011e 0x28a41548a3b87c6 0x23a43894a298132) (w 0x31c1b28a5b87a2 0x27fc15480991406 0x1744a643659452 0xd961548a2906ca)) (q (w 0x26dc4ec4a298592 0x40a4ecc05d128a 0x279c0e683e501f2 0x2764017802d066a) (w 0x28a4154805d0132 0x9843e384c88207 0xf9419b80b7084e 0x1f1e4f9809909e2))) (q (q (w 0x109c20a894b12b1 0x158c3cd855f0efa 0x170c07487c6882b 0x105c01781cd039e) (w 0x242402e89ab0062 0xd9408189f311da 0x26427987e10552 0xaa611488688207)) (q (w 0x18d432a84a90f99 0x541e887190e36 0x217404c80c7018a 0xd941a2801486cb) (w 0x21740638015135e 0x16c4a643658132 0x86c1ea86dc8f8f 0x238c0f285fb107a)))))) (q (q (q (q (q (w 0xf3438d47cd8f6a 0xe3c53547e18e7a 0x20f638586550dba 0x7342ab80ff1169) (w 0x1c4013802d0436 0x40c4ba837b0ce2 0x268c15a83bf04fe 0x9b445b45579066)) (q (w 0xb9c1fc825f02c6 0xefc22b855705e2 0xf4c4d182b50516 0x264278801510b6) (w 0x40c42e88b91066 0x2cbc45a45579376 0x18640b18aab0a7e 0x8a448284dd07d2))) (q (q (w 0x115c00a83d30c92 0x286c15d83bf04fe 0xea442d825f04da 0xe041d383a50746) (w 0x20cc04c89bb0aae 0x13cc081885d1172 0x27a427f45578132 0x5744ce862c89ff)) (q (w 0x157c2b187ab0f36 0x106c0748243084a 0xae41fc81cd039e 0xa441788031082e) (w 0x268c24c80c1018e 0x15c0478a03128a 0x40c2ab8099002a 0x18b451d80988c5b)))) (q (q (q (w 0xa1a164c2c90aae 0x15c42dc857f07de 0x22144b2839d059a 0x157c2b084af0ba2) (w 0x8a412185fb10d2 0x18d432a81e5068a 0xd7404c80c7018a 0x1bcc38789ff13e6)) (q (w 0xf4438d886313f6 0xb3650189f2850f 0x17ec38c83f3038d 0x19540f283450452) (w 0x31c06282870c6a 0x40c2058099059a 0x541e8871b13e6 0xb242ab809909e2))) (q (q (w 0x1ea2164c09909e6 0xe761fc82cd80b6 0x2bcc1ce84f30fc5 0x9c45838351139e) (w 0x40c20580990b4e 0xbb44ba439d8592 0xcac1fc87e287df 0xf54338455785d6)) (q (w 0xf9444d45718dba 0x1f322bfc0990592 0x16c04489cd0fd2 0x1c9c2ab83ef06f6) (w 0xf9c19d835306a2 0x17c416481030afe 0x155e04c84f1073a 0xf9c4e7828f1345))))) (q (q (q (q (w 0xb2404c85570afe 0x16722abc39d0be2 0x29c420d8615084a 0x40c3f983f908ae) (w 0x209a2bfc7b50c06 0x8a4111864b0ca6 0x132426b84db0692 0x23cc2fe860d0996)) (q (w 0x15fc50483e9091a 0xdbc39384a903ca 0xcc402a87b505a2 0x97c13783370ee6) (w 0xe8c1d488e3139e 0x155c1c083a7074a 0x40c04c85f10c06 0x226a2abc39d0592))) (q (q (w 0x23c02e8099136e 0x20f22abc5570592 0x25240e6457f90c6 0x1740178a6f0ffa) (w 0x40c04c83e5066a 0xe742ab843300ba 0x49440a459d8592 0xf3439b86e10d5e)) (q (w 0x289c09b81770afe 0x221419c80e901fe 0xbc040846f1146 0x273c26589d30bfe) (w 0x2ec0e7833b06a6 0x2dc2ce88a107ce 0x40c219805d13d6 0x155c27887e10592)))) (q (w 0x13c450e8099073a 0x155c21982c90132 0x10cc02e89db073a 0xe7416480990aae) (w 0x207 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(3,222849156487367541195838406662),(5,846849518089057878094811643982),(10,1753174),(11,13624508557),(16,14630510679),(28,127008023109787),(41,64987511270063823201181838),(49,126456118911070),(54,7416487435122425118868),(55,62129319895065),(58,157236269932573),(63,176477455179807),(75,828762948696793241),(76,1835103),(81,1058472916629209118),(83,270246766048395286),(84,1288077325875011610),(87,51679127093270),(89,166037463359530),(90,133605428519099),(91,9298249004120030486623),(94,102815075917966),(105,1378133375436881971),(106,824256598410469415),(108,14905419600110310195234),(117,563013732343971896),(118,1914089222441812010),(120,14020088509751939129404),(122,2072671),(123,10846928735012546469894),(129,16107626591),(130,8486322025807343861928),(131,120410684514446),(132,1040432130981044275),(143,8966144560948835704986),(144,916151800327122249307646722098),(145,16309305499),(147,1013429223841570966),(148,11585037196439035527179),(149,842274846889296024),(150,1135040711928275127),(153,563013732679901244),(157,1053944579802652841),(158,102816619511962),(159,2028404386888390116774549011906566),(162,1026919682966642856),(164,6308683801),(165,1080994218401956011),(167,9298240006267967250602),(170,72544072590563283458965672),(175,463922442357039146),(177,1080990919330029743),(187,129207784546474),(189,117570471193471488694116358),(191,1089995919091949766),(192,282280554242613596177798856738),(194,101167352160409),(195,1094492919233421465),(208,2515301075337719083077889872822338),(209,126034796609696959604080660),(211,103916131229862),(212,4243233078744483151910),(214,824246153520562329),(218,963870386016690230),(221,1360216845610401839),(225,134696080474168),(227,133605831172279),(238,1085468127255675049),(240,1360214646318710831),(243,3514715),(247,131955221282874),(248,12282282041),(254,7505387856700126030729720984199195),(255,1414224295265525810),(258,423388948615282714),(270,102815008759950),(283,5111711970866114490478215791067284),(284,9298001285247925452954),(285,1080990366687830110),(296,1805998431794724930),(306,1026942225236975816),(307,53330340937759),(308,4243021385370190667798),(314,8486475169637500305608),(315,70730646931632093518160014),(317,1094502817254269082),(320,1094498417932353582),(322,15089999657227509891106),(323,41875550224950349915062746379138621527),(324,132501755133982),(330,1053962723422486682),(331,579425459663930110099156361358),(334,238052656504888),(339,130306893635789),(340,563013731001761821),(342,4280068011299847987225),(344,16376553623),(345,1013413282802032797),(346,1058463573800632415),(358,133605092802743),(361,247615514129579597171806781446),(365,916177787583101432530488442964),(366,68725584125983),(369,8412728725739107090582),(377,133605428519069),(378,1058466322848276639),(380,11437373169657520209951),(383,121506236194840),(385,123159664853081),(386,12684976175),(390,8892398125847945208020),(392,287236849568908836341021352023),(393,115158116940725910275711079),(394,29319919527921814218432543),(397,63777580482585),(398,64984375008280832264429660),(399,37783175041983912020992050),(406,977399330532573335),(409,8412683686993852940441),(414,2028481147634597923328545819787298),(417,8855401009271242760281),(423,131956428636239),(426,102816283836463),(427,37783211930970660580843549),(431,8458366497383650343857979038072858),(433,123709756661965),(434,9298249001921007591519),(435,1094503917571088550),(436,235851351318557),(437,594282251772298576948570202283),(442,355825057190371354),(453,10671595673),(457,15052993577442286780445),(458,14942425704640249831490),(459,1013397337870090382),(463,247617025508246573941046919196),(471,1139536064883155144),(474,309519165997517728723721584674),(475,1026944424931295389),(476,1139536065151606984),(477,123705259687960),(479,1053959971152937055),(480,113261375897646),(481,12617998487),(482,12987642848257789141079),(483,12617969311018801094687),(484,8670987648569691291822),(485,12618090910408166268998),(491,118478272524987259750563870),(493,1080987069697146934),(502,194620672491619),(503,120960977658043),(504,194621209395299),(506,15705358563),(507,16242229475),(508,16242262243),(511,5301854230),(519,16616688732437931716369072554770653190),(521,3948026603128125538351),(522,97024229799627759802581030),(523,14161477815),(534,1621357445551800360),(537,119860593147999),(538,131957033337000),(540,7896026205551489368087),(543,9298253512116161364118),(546,623994928667409467766824689756),(557,14020088509751536091181),(560,7707625169460437423101979533148226),(561,2515288693821595256373964144181282),(562,1053962170176192607),(563,21475287065),(564,1094503367748239538),(567,100616455323807),(568,1612345298024587305),(569,1135039063399416012),(570,1080994218401956012),(571,1135037413930401964),(572,1135039063399170220),(574,94909974701381909530165295),(576,1135036313881682090),(584,111829881547431942942285874),(586,932341891634348191),(587,8855274911783164182555),(588,120960977617055),(597,8855477611151066710158),(598,9297843628470279397463),(601,103366643867802),(602,128104850071694),(605,134706416484531),(606,138554908508340),(609,4243233078744483184682),(615,1058466873409683663),(623,1103513866007642316),(627,9298167934925336166493),(628,16443482301),(630,3539038),(635,1751936541212622854),(636,1878064824006098994),(637,14315123789751604543522),(638,963869287847886934),(639,1080990919330308294),(640,15089887040847405711394),(641,1360145915297783846),(642,3449143),(643,31435871654542306642878486),(644,3514655),(645,3547451),(646,76171182131347188388020378),(647,21475287081),(648,1135040157474267164),(649,37783248910037095450738722),(650,157236270161951),(653,2744607),(654,1085494518957400233),(655,12618090910408166268950),(656,14499591230488700059682),(657,14794739135668052885538),(658,1058448728514674830),(659,1769969634775760962),(660,3187043),(661,12617998506),(663,21475328025),(664,522480785271013458),(665,100066027577372),(666,32988503293990),(668,194069641224223),(669,2482270),(671,3547439),(672,3186995),(674,8412728729038447386839),(675,3187015),(676,2892087),(677,133605831172309),(678,37783101309053561758744605),(679,37783175041983912222326839),(680,71032878427068147458179243),(681,16107962574),(682,423371354281492506),(684,11437499272096421175334),(685,4612122919274195386397),(686,14942313108601580388418),(692,3547457),(693,12765709898993713274909),(694,157235464626202),(695,3219795),(696,927843788423684154),(697,3285347),(698,1824012830304206914),(699,1837523629186318402),(700,3285353),(701,563001634427650090),(702,12618009843415447429145),(704,3481935),(705,3514703),(707,3187027),(708,3318109),(709,2941275),(710,27506309415048039130251290),(711,9039926970414610825272),(712,3514711),(714,138554572243041),(715,2842911),(716,104576695564619044209549341),(719,4612167953620597465117),(720,307039356319764441765379588124),(721,29058629688),(722,133605831188693),(723,125908511481958),(725,307044495029306091031446962228),(727,1589839395187032124),(728,175925820325917),(730,259998541189180248672323338274),(731,126457998663854),(734,9298262518767942295737),(735,134156727582907),(736,1040450275608510671),(737,100616052662426),(738,819741999908749342),(741,14463940771027371212888),(742,986391134678106271),(744,3383659),(745,3416427),(747,3481963),(749,1099011915513651410),(750,5111766455643418359939230789632095),(751,1765472633627656232),(753,1053945129088696474),(755,3209985700644520189978),(756,4280153591239116906584),(757,3481969),(758,14430150809),(759,8855491099955487432747),(760,125907907100767),(761,1035941174596911199),(762,3449203),(764,120407261962393),(768,1288079525166702614),(769,1080977170870698079),(770,197370122666040),(772,1085494518957334697),(773,113262180704314),(775,133603280773274),(776,157236001693727),(779,1288077327485624345),(781,927843785403801658),(782,68725987041368),(783,8966104026902922125513),(784,133605831123122),(785,1135040711928479954),(786,123159128227894),(787,11437373169657520111647),(795,106394770266998495653929054),(822,981880386882363438),(827,1080992560543703119),(837,131956429209654),(842,12215058489),(846,579393721486876037111995596840),(851,1058448728716075162),(853,131953609941046),(854,711652309847171095),(856,977399330801049742),(857,12215115830),(858,436900847075950617),(859,810742502202261534),(860,21475319837),(910,8043744286519219970071),(913,188572083085343),(914,1035945572643422303),(915,927828394858242072),(918,563013181245947933),(953,1094495120471548102),(954,13429788191944845393964),(955,5111766453829845059443174121726040),(956,1094493471136932041),(957,522479686094930008),(958,3383655),(959,3383583),(960,2629919),(961,1445707159513022486),(962,133603280773277),(963,8264979067335235330075),(964,1035951067181686880),(965,1035951069798907993),(966,770108),(967,1080987066072694873),(968,13825916982),(969,1053962173465329862),(970,3547192),(971,623994928261495465422676090972),(972,2351160),(973,3449209),(974,6980042808),(975,176479401738296),(976,7785480248),(977,9298140884736309698590),(978,8707921672962785788108),(979,1094503917638443206),(981,3383599),(982,1026940026482163865),(983,1040440377856114857),(984,4280081525947692154936),(985,4612194984015327363128),(986,1089984370125455455),(987,69823878784448976383066262),(988,53332622934104),(989,3506270),(990,423388396711567382),(991,6308487190),(992,3088695),(993,3383390),(994,563013181648863288),(995,1035948325248549047),(996,120960977641631),(997,1135039057962598461),(999,32989308600346),(1000,3088440),(1001,7785349176),(1002,12550840477),(1003,3481959),(1004,28723388447),(1005,4243215057748501389391),(1006,131953878376506),(1007,127008023109834),(1008,1135026966690234463),(1010,133603012305049),(1011,4612194984015260221469),(1012,8966158066798841749654),(1013,3547423),(1014,8412557569709665771688),(1015,25233760344),(1016,131956025860186),(1017,1053955573106425951),(1018,8855419025868775497821),(1019,1040455772025569454),(1020,139103254822970),(1021,166033436925999),(1022,968374535870169230),(1023,481935191867514911),(1024,1080949679992578107),(1025,63778184683576),(1026,20268277807),(1027,139100771688618),(1028,133603280773279),(1029,108205613165563492789141574),(1030,170427993702438),(1031,1441317919296503855),(1032,175930249535544),(1033,1053962723153674399),(1035,309515236545922655807124865058),(1036,202317723697193),(1037,123709488226505),(1038,4612194984016065790008),(1039,270246217567641622),(1040,1044962122311065775),(1041,51681073291286),(1042,37783175050994961982619708),(1043,309519165997612314212440637474),(1044,1094503917571096746),(1045,1094498968695120082),(1046,3514721),(1047,2892097),(1048,6863008500583537827867),(1049,119861130018911),(1050,481935743771099215),(1051,29319919527921814285729866),(1052,3416379),(1053,2580767),(1055,68727195000861),(1056,1135040711928258738),(1057,113261912399926),(1058,65889777961274711371776040),(1059,3440734),(1060,1139531116141191322),(1061,120410080772283),(1062,1040455773099507878),(1063,3481903),(1064,118210788769881),(1065,828762947488817305),(1066,87971601793177),(1067,1080966171660509242),(1068,1135040711928217778),(1069,1135024764445753439),(1070,117661569892447),(1071,1094503917571063974),(1072,1094503917638443174),(1073,8855491110951476633678),(1074,3383607),(1075,1135011021960085660),(1076,63777580482616),(1077,2629943),(1078,120406858768467),(1079,3449175),(1080,113261912113209),(1081,3383639),(1082,76171182131347190535807180),(1083,819754099772031033),(1084,101716571013289),(1085,127008760971335),(1086,2621481),(1087,1040432131183337622),(1088,1008923976489705526),(1089,2892119),(1090,3416445),(1091,123157516910649),(1092,1747451636638908482),(1093,1135006073687965820),(1094,103366643802285),(1095,123707608785049),(1096,8080642281020750913695),(1097,133606032556210),(1098,16309330098),(1099,436900847076180028),(1100,123159128260666),(1101,120411020517559),(1102,932341340804694166),(1103,932346290217803935),(1104,101167351988383),(1105,118210050654367),(1106,1094504467595583658),(1107,16108003425),(1108,120410952958111),(1109,3416411),(1110,1094503917571162290),(1111,127008023109774),(1112,1085494517078286505),(1113,1035947771666677855),(1116,125908443971679),(1117,1135026963469008991),(1118,1040432130981970062),(1119,138548934582331),(1120,8389378077),(1121,1035930179346415677),(1122,1089973374874959933),(1123,21475860533),(1124,1612350795918393382),(1125,51680804855830),(1126,1139539913509036205),(1127,8929278060856559296542),(1128,8634085096041432768608),(1129,138554908549300),(1130,103366643630231),(1131,8265123215508995563547),(1132,16309330130),(1133,1288114711418036255),(1134,125908712407135),(1135,102816686727318),(1136,102816686727321),(1137,1135020366399242335),(1138,1135030266030686301),(1139,129206173802669),(1140,7600743167641015476302),(1141,842269349196808334),(1142,1035947774887903327),(1143,73450951463264433928257740),(1144,2547768),(1145,3383667),(1146,716158662750707862),(1147,968361341596418201),(1148,1099011915446182062),(1149,9298140900131283918875),(1150,563013731270230072),(1151,563013731270197277),(1152,138554572914812),(1153,1080962878159519856),(1154,37782916841616125345742908),(1155,35063091961344752762634262),(1156,1080983771161690207),(1157,8855473044873370263623),(1158,102816753819802),(1159,3121529),(1160,4612208495364770857016),(1161,270248416993755162),(1162,1044962121573064870),(1163,6912663599),(1164,1026944424662892697),(1165,1135026963334570077),(1166,102816283836477),(1167,3416435),(1168,1134993975368638494),(1169,21475860509),(1170,4026916906),(1171,846779544954421390),(1172,828762947891413043),(1173,127558852591655),(1174,1666400589322010674),(1175,8855139785649448001595),(1176,30790016876566),(1177,1053944579131490446),(1178,21475860539),(1179,68727262117948),(1180,30790016974870),(1181,1008893738108059706),(1182,770104),(1183,8966144560948835467414),(1184,1040432681274695830),(1185,1013397337601654926),(1187,1058470170803519662),(1191,1080983771161567322),(1192,702645111263797276),(1193,2621495),(1194,1058448729051619482),(1195,1094501167718318230),(1196,1693415589211209784),(1197,231454983127096),(1198,1094498968963571890),(1199,986391685037899935),(1200,1053941280395296874),(1201,932356184345927835),(1203,1693422187086413880),(1204,1040455773166624934),(1205,1860050425496617010),(1206,120410953302203),(1207,116009215451290),(1208,1040450275608436886),(1209,927837191421509782),(1210,120960977617083),(1211,1134990677303369817),(1212,1080983767940464735),(1213,103915594293390),(1214,1035927981598785678),(1215,13208386729564038815782),(1216,127007486189710),(1217,8486321992267675230262),(1218,8670987648019868377263),(1219,8264857503134874009750),(1220,1058470170803527855),(1221,131955221037084),(1222,133057014923378),(1223,8043708226387663626269),(1224,129207314800782),(1225,1139531116342124698),(1226,981871590386688024),(1227,1008925627301560472),(1228,8633787863964255625246),(1229,1058466323049865370),(1231,9298212957725321977899),(1232,129207382008015),(1233,14765744330),(1234,1080990919330291919),(1235,927840490828922958),(1236,1089990967195222111),(1237,1035946125889749142),(1238,972895730905194646),(1240,134702590918808),(1241,1094495120404332698),(1242,3449191),(1243,1013429223841546390),(1244,8966153550553756844182),(1245,1080981568917209183),(1246,6308716573),(1247,8412710711340798935190),(1248,113813010899103),(1249,133605831139511),(1250,990912329042026706),(1251,1085496717980590253),(1252,202317723697255),(1253,118211594494102),(1255,1026944424662982860),(1256,118761685475478),(1257,12416557208),(1258,134156727894067),(1259,1026944424931451080),(1262,1693417237404647449),(1263,1013431422864801934),(1264,1914089222441615402),(1265,8560329705972183711912),(1266,100616052662429),(1267,1035928531555958934),(1269,125908712800351),(1270,981897980679020598),(1271,981897978665754648),(1272,1094477526070509718),(1273,119861130412127),(1274,125908444364895),(1275,1094477526070542490),(1276,990912328639144093),(1277,1053959974374162527),(1278,1040455771018895529),(1279,1080981572138434655),(1280,1040450275608486038),(1281,120408805474463),(1282,1094503917571219657),(1283,963853886832238615),(1284,9298240006267967611082),(1285,133602945056927),(1286,1860096054491144290),(1287,123707272953910),(1288,1094495120471548054),(1289,1080990919329906854),(1290,133603012305055),(1291,100615380738099),(1292,1094498968963555482),(1293,129207314800838),(1295,76171292834334579537576138),(1296,120410617782426),(1297,1288077324264357913),(1298,1094498968359362743),(1301,8966135536155247419546),(1302,828762948696850455),(1303,563003285842837578),(1304,8634067138824709456076),(1305,3468240117676453912598),(1306,175930249510941),(1307,986391685037965471),(1308,13356005721448725102666),(1310,62129655578718),(1311,10551960980964509982742),(1312,1040449725517127830),(1313,1013413832088191132),(1314,1139539913509396685),(1315,9298249010711127531625),(1316,1099011914909311159),(1317,9298240006267967594703),(1318,1612350795918622790),(1319,76171292807286590339997865),(1320,133604756594739),(1321,102815746965565),(1322,1026942225639629000),(1323,103366642786331),(1324,3407966),(1325,8486430099000099856471),(1326,13873572903074627633240),(1327,563013181648896060),(1328,563013732344250460),(1329,134156727763099),(1330,133605160050871),(1331,133605361270971),(1335,14497276083),(1336,14020088509202183315548),(1337,542278793642921174728488706070),(1338,118761685827735),(1339,1035945575932575944),(1340,3473502),(1341,14497276102),(1342,824246703410593945),(1343,8966203116541158547657),(1344,8707921672960638042284),(1345,76171292811814382176207058),(1346,233653402034223),(1347,1094504467595583690),(1348,1139544311555875029),(1349,8486430102296889712670),(1350,3547447),(1351,972895730301067417),(1352,1657393389933256807),(1354,977399330801049802),(1355,8560329705974331457736),(1356,1058469622188753101),(1357,102816485294234),(1358,1022640630961644136171813126228),(1359,1085496717980950733),(1360,133605160050838),(1361,1008923976758140986),(1362,1135030265761988697),(1363,1630361895557636173),(1364,1666400589322141778),(1365,127008761258150),(1366,1053968764226060393),(1367,3579091739248066781213),(1368,138554908508349),(1369,7626810005901695470830043182465080),(1370,129207717552333),(1371,123705796304985),(1373,175930249535529),(1374,8389378107),(1375,1058442681200779430),(1376,14020088496556188598329),(1377,708174244883314844923282972703),(1378,128657021952174),(1379,7708107968795878682004255698026530),(1380,1049462423001047200),(1381,1058449279075868826),(1382,127008090284233),(1383,120960977158219),(1384,1094477526137757862),(1385,7464236253309627766300575099322402),(1386,1026942225773822109),(1387,1094503917571219669),(1388,2621625),(1389,1094495670428688586),(1390,1085496717980852429),(1391,67706635011892872198930580),(1392,102816619479190),(1393,1085463729074946190),(1394,11584825526706189361181),(1395,2891832),(1396,968375087236792473),(1397,1094478076094898330),(1398,9298253512116429856951),(1399,16376553698),(1400,11585118260681968443421),(1402,8412701696994047139994),(1403,1044962122311327951),(1404,8265105214309727010905),(1405,13651113095330339184727),(1406,138554707320949),(1408,9298248983227028275317),(1409,129207314800733),(1410,133054732320881),(1411,127008090284239),(1413,127007486197961),(1414,1058472920723677391),(1415,1044962122311000233),(1416,1711436585595797564),(1417,8634116677871190270156),(1418,113812742463647),(1419,10551947485560669921311),(1420,1053962174002225353),(1421,133603213525146),(1422,8670987648019868508330),(1423,138552290541681),(1424,62129319903288),(1425,128108541165735),(1426,124806650757288),(1427,8412557571359201657000),(1428,1135040163111411824),(1429,139098825031710),(1430,9335079442422691332250),(1432,1089984367910887537),(1433,1135040160829710449),(1434,1896072624640639014),(1435,1693417239149862968),(1436,129205234262191),(1437,1099011914909573335),(1438,846779545021571226),(1439,842269899086995622),(1440,123155906158622),(1441,8080516164286922604572),(1442,1040432131183337627),(1443,102816283967639),(1444,1878064824006230066),(1445,120410617364555),(1446,118209849516210),(1447,1040432681274720431),(1448,1080987070233444441),(1450,8523364137141049614495),(1451,11437499272096421175318),(1452,8375664084311025746090),(1453,1139513522210095258),(1454,1974367),(1455,8154447287659701854406),(1456,1089994265327452252),(1458,963870386016215063),(1459,1008905284121591904),(1460,1035926881885814886),(1461,8264983619319548870680),(1462,1032477053826637493076628840473),(1463,9298240006267967332527),(1464,68613513974664914764382374),(1465,175925887426585),(1466,118210050850999),(1467,134156727550135),(1468,770103),(1469,1099011913835569335),(1470,133605092688055),(1471,238050374803487),(1474,1094498966815826071),(1475,116010759012502),(1476,626466576730762747728709083290),(1478,115458788040793),(1482,15053106169082507141186),(1484,127005942538415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2504811 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2632a83cd0cb1 0x40e04c84f30205 0xe7636f83d30ce1 0x40c33783d50d89) (w 0x1094074841e87ab 0x15c41f7885c883f 0x12a4075821b0aaf 0x1fcc22b83d503ae)) (q (w 0x13c447184f30c06 0x25aa2bfc0990f6a 0x132c54c85fd05a2 0x167604c833b139e) (w 0xcd447982d11259 0x9a411f803d0abe 0x12a40be821b0b3a 0x238c2bf855703ae))) (q (q (w 0x17c442e809909e2 0x2172134c3d50f6a 0xa2c4e74557938a 0x19bc0eb854e8aff) (w 0x24c22cec10307a6 0x17722fdc1d701e6 0x17761fc89a50516 0x17742ffca9506ed)) (q (w 0x264278826916ba 0x286c19584ce8bbb 0x2712134c2690bba 0x1b1a134c26905da) (w 0x1776081866f07a6 0xe741e9859d0d0d 0xad44d1439d802a 0x8a45a1820c856b)))) (q (q (q (w 0x209c4ad459d8426 0x21a411f833f0ac6 0x5d40bc859d01d6 0x19ac3438921063e) (w 0xf4c1ce81d70ce6 0x13c400a89bb10b6 0x9a418fc5dd09e6 0xf3c36442698132)) (q (w 0x17a21cec1030cde 0x25e421384570952 0x21122cec9a91166 0x11c451c8aa706c2) (w 0x13242fe877d0ba2 0x13640eb8223044e 0x167418e831305f6 0x115c459842707d6))) (q (q (w 0x20cc5ae8979134a 0x26a4254839d0866 0xc4e1fc826908ca 0x2c1c1b0c28d139d) (w 0x19c22cec0990fbe 0x1e821e7c6e1079e 0x1674459842703ae 0x20cc04c84f312f2)) (q (w 0x12a41ce88dd0866 0x9a445d83131352 0xc4e0eb839c84d3 0x9a604c84f104d1) (w 0x1e6c26584a714c5 0x1c9c0ed833b0baa 0x17a61ea809906a6 0x17a451c84f30c05))))) (q (q (q (q (w 0xdec1bb827f0132 0xfa44e2826905d6 0x238c51882590c46 0x17a613482eb0fe6) (w 0x2642f4857f1389 0x9a4175837711b2 0x17a6178862286ef 0x174451c83e90a96)) (q (w 0x268c13f82430abe 0x216c27989bb04d2 0xefc2ee809903ae 0xdde04c84f106ee) (w 0x155a21cc6ad0871 0x23642678a99139e 0xddc134809905d6 0x22ca15ac377056a))) (q (q (w 0xf45204377903a 0x108407481bf05de 0x2a343cd84cd084a 0x28e413885d90baa) (w 0x9c427f827f07d2 0x25e41bb833b0fbe 0x76c27884f31176 0x10cc19d8353132a)) (q (w 0x2642328269073a 0x129227fc2b51066 0x2c1c1fa82ef14de 0x9a4419843309fe) (w 0x13c431144ff856a 0x17f43be8a4d07d2 0x22cc130832b12b2 0x26543ef82bb03b6)))) (q (q (q (w 0xcec1a9834d06c2 0x13cc4bc8269073a 0x20cc21988dd09fe 0x12922a5c2b50132) (w 0xcd401482b10b1e 0x2c1c45984270626 0x13cc4bc82690a96 0xaec13080991066)) (q (w 0x9a417782b50866 0x19b22abc2b51066 0xae4225850712fa 0xf419884a504c2) (w 0xa3417182ef14de 0x2c1c45984270aae 0x13cc4bc854b0626 0xe7446e81030132))) (q (q (w 0x10cc27f82691066 0x75c1ea4269856a 0x6fc20f84c8856b 0x18643098a8d0f36) (w 0x180c19b8a71007a 0xe0404c84f304de 0x12a43f983d504d2 0xc742f9431391c6)) (q (w 0xad427986030626 0x1ed41c083f90fe6 0x97c4e783a711c6 0x26413483a3074a) (w 0x247458843138be2 0x5d40be860d0ae2 0xfa4246890711e6 0xdbc1b8803d1412)))))) (q (q (q (q (q (w 0xe04198833705a2 0xe942f889cf07aa 0x2641d388e30952 0x1a9c1e0437184d2) (w 0xf45ab85070ae2 0x181c4df8029151a 0x2824264836f06e6 0x9bc2f983f7084e)) (q (w 0x180c254837104c2 0x97c18982b509e6 0x17c43da83d511c6 0x9a41d183a5074e) (w 0x21d422242b58132 0x2c1c13583f704be 0xe0427983e116be 0x2641d183a5074e))) (q (q (w 0x2acc4878a708627 0x1d543ae87590ea2 0xdc607280df01c6 0xad613483130569) (w 0x17f40de8a510991 0x10442e3877d151a 0x180c0eb842707d2 0x9bc2f984f30c46)) (q (w 0x273c12f877304c2 0xf41d183a707aa 0x9a404c83a5137e 0x9be15a82eb11b2) (w 0x23644e7861f04bd 0xe9415a826f05d6 0x9be04c82690746 0xea432b83d30c91)))) (q (q (q (w 0xad613782690132 0xc4e13781d70bb9 0xc7e137831f0131 0x188c1f482291209) (w 0x9b415d827f06de 0x22e412f885d0702 0xc7c15a83a3074a 0x216c5ae89bb08ae)) (q (w 0x9a404c83a704de 0xad41fa85e8856b 0x9a41d383a3077e 0xad6137831f0132) (w 0x129c1788a6306fd 0x109c3be85fd0992 0xfa41308725149a 0xa4443a8a1b143e))) (q (q (w 0xe9c5ae89bb056a 0x26442e8269074a 0x9be1378313063e 0x25e44d2831d1165) (w 0xe0423283f916ba 0x206c1dc88bb1352 0x9a446e88330866 0x282215ac26f0132)) (q (w 0x9a446e83b9054a 0xf3a152c26f0132 0x19b454686a716ae 0x9c26485070c0e) (w 0xf4130802903ae 0x273c18089bf0662 0xfdc21382a504be 0x12a41ce859d1166))))) (q (q (q (q (w 0x9a446e83b91176 0x206c15a8b5d12f2 0x26a404c88330866 0x76c1bb42a584de) (w 0xd4c52a82ff0fbe 0x20cc1ce84330676 0x22ec5ae897908ca 0x26413488dd0772)) (q (w 0xbbc31142b584de 0x2c1c1fa85a50603 0x9a404c83b9056a 0x20cc15288dd0866) (w 0x10cc4198b1904de 0x99450442b584de 0x262132c5a50c46 0x2932189c26907c2))) (q (q (w 0x128413084a70c0a 0x75c1778a6f0662 0xfcc45984270626 0x13cc4bc826507d2) (w 0x237413480990772 0xad41528833073a 0xd443bc426984de 0x20cc152809904d2)) (q (w 0x1d92134c26f0866 0x9be3b186610e5a 0x21a2152c8430da9 0x9a40628b290f96) (w 0x2dc15442b58132 0x84c43442a98fc2 0x263c26e4313894e 0xc7422b869c863b)))) (q (q (q (w 0xc7e11484af0962 0x8a437880911679 0xdde1348213117e 0x9a21cecb3310d1) (w 0x2dc3e943bf9026 0x16409343c18676 0x132c215831f0592 0x158c442879b099a)) (q (w 0xcec13482430ac2 0x13cc48484f10fc2 0xf940eb83bf0132 0x26413481030d66) (w 0x2641f288a8824f 0xbbc541431f84d2 0xd3419d895911da 0xd4c4f781db13d6))) (q (q (w 0x1f4408189ed0132 0x13c427989090782 0xc7c4f689ef03b6 0x2641a98103024e) (w 0xc7e1e68736824f 0xefe484886308ae 0x1aca18fc31f0e29 0xf06134810303ae)) (q (w 0xad458f82290739 0x1bb44488210873b 0x20342ac808f02ea 0x10b4492810d0d76) (w 0x173c16d83eb0876 0xa8c44485750b0e 0x2ca458884c901d6 0x1db438187530ece))))))) (q (q (q (q (q (q (w 0x4361ae830f04d2 0x115c1f682db0ed1 0x222407585290b0e 0xb6e1fe84bf084e) (w 0xb6a1e6cb310991 0x3ac22b845d0e02 0x1e6c08683cd097e 0x158c43288f3110a)) (q (w 0x28d4114855f0ac2 0xd24480835d061e 0x12a4075410d873a 0xb6e22b822901d7) (w 0x190432386430c8a 0x26413480c7021a 0x2c6058837a821b 0x262c08682eb1422))) (q (q (w 0xf9c27986b3018a 0xf0413481030132 0x2bf447e410d824e 0x197c59d839d8452) (w 0x97c20184090eba 0xe041d283a30752 0x13c41e08099021a 0x2c419a410d8132)) (q (w 0xf9c058c2ed04d2 0xf3e0938099079b 0x97c3ae839d0cbd 0x23645418274873b) (w 0xe8c1d4839d05d6 0x2641e78381074a 0x3d409383c1021a 0xed40bc8b6c821b)))) (q (q (q (w 0x10ac37b86970e76 0x136c2648349071e 0x221411480b70552 0x28d42b1879b0ac2) (w 0x1f8408189ed03ae 0xaa61f989d482f3 0xd447684bd0346 0x132441384270332)) (q (w 0xe6c26986f70d2e 0xed201ac7e1071e 0x24243798693001e 0x242416384b1095e) (w 0x96447788ec8333 0x136c2648035084e 0x11541df81790332 0x158c442879b063a))) (q (q (w 0x27bc1148a350ac2 0x31406389090592 0x9a404c83e709e6 0x1f8408189ed03ae) (w 0xd6086812701ea 0x23f20bcc2290a99 0x5e44844199816e 0x27b40eb831f09e6)) (q (w 0xedc16483810206 0x3d43f08099006a 0x9d20bcc10d13d6 0x13cc13283f305de) (w 0x27ac01a812701ea 0x6640bc8099021a 0xe041db82c90452 0x75c07a87e1006a))))) (q (q (q (q (w 0x26408689ed13d6 0x23a414340358206 0x27fc1348099018e 0x9a4409810d87a2) (w 0x5404c84f313e6 0x129c1544127806a 0xd14434881f14b6 0x195431a82290086)) (q (w 0x9a404c80c5018e 0x1c6a0bcc1d707a2 0x49a0ccc01507a2 0x97a093c09909e2) (w 0x49c55a81a38f92 0xd44fa89f313ae 0x105201ac2690132 0x1cea093c5fb007a))) (q (q (w 0x12a459487690fce 0x109c48842658a22 0x1f2c331866108ae 0x9d613288fd0452) (w 0x1cd43b287e70cc1 0x3cc0938242850f 0x49e08182690d66 0xaa613480591541)) (q (w 0x9d218fc09907ca 0x1dbc39c8275871e 0x9943d043498cca 0x2c54506855e84cb) (w 0x1dc435f83eb0486 0xa1c213812704ca 0x13c4279834904d2 0x9d439b41278132)))) (q (q (q (w 0x13c409386630ed6 0xc7c093c09909e6 0x3141f281d7160e 0x40c13486b3006a) (w 0xe44db42658132 0x9d604c826900b2 0xd3413a83f50601 0x26427880350552)) (q (w 0xedc0eb8126850f 0x40c13486b307ce 0x13cc01a89a504ca 0x49e14383f90132) (w 0x132c2668a471651 0x1f4404c84f309e2 0xfe427989a50603 0x40c13486b303ae))) (q (q (w 0xa1c093833b0132 0xcac46c4127806a 0x2adc3bb42878552 0x2c4c3c98287088a) (w 0x96c3ae85a70eaa 0x13c42798265024e 0xb8a093c0350132 0x2704146826580b2)) (q (w 0x1afa143c2690132 0xd5410986bd01d6 0x1154537808d041a 0x9a4146844d128e) (w 0x2c1c1fb809909e2 0x9a4132809881d7 0x9940eb80ea84cb 0xaa408186b3050e)))))) (q (q (q (q (q (w 0x20fc3ae40eb84d2 0x3ac32f87330eb2 0xcd401780bb018a 0x13c413482a900b2) (w 0x3cc46142658132 0x15a429f823d02ba 0x3cc30384ca81e7 0x20401684a1094e)) (q (w 0x9a404c82811146 0xfdc451894681e7 0xaec4db832b01e6 0xcec1b089c1065a) (w 0x9940eb827507ca 0x9a43598035024e 0x1d52079c0990206 0x75c07985a71642))) (q (q (w 0x13cc35982650676 0x9a40818099024e 0x275c1e640f3806a 0x2a72093c09901e6) (w 0x2bf42fe82fb07d6 0x2acc3cb87770eb2 0x21dc59d896115ee 0x169c3ae875510ea)) (q (w 0x1024071825b080a 0x40c072840301be 0xabc1ae83d70ade 0x294187809907b2) (w 0x15fc2ff426584d2 0x13cc13289d7024e 0xd404c80f309e2 0x9a44b1837c81e7)))) (q (q (q (w 0x9961788498824f 0x9a44eb83630345 0x5401080350132 0xac1bd41a381e6) (w 0x23c00c889d13be 0x264134810313c6 0x3cc00a8021006a 0x68c20280df0806)) (q (w 0xdbc46c837084eb 0x99413442818702 0x1ddc1f58310850f 0xa04143875915fa) (w 0x9d43a68a77084e 0x1d5443a88770ea2 0x37c071825b0eba 0x840d180e50806))) (q (q (w 0x3cc27884f3002a 0xd60818099006a 0xd44f983511599 0x3c28940f38132) (w 0x1bcc34984c9063a 0x158c16388850f36 0x27bc51a82290ac2 0x26406280c70592)) (q (w 0xaa2007c42704d2 0xefa0d1c09906a2 0x2dc1fb89111412 0xf9c1c082930346) (w 0x3cc4768427001e 0x13c427987e11212 0x27cc1a883c104a6 0x1e4a007c099006a))))) (q (q (q (q (w 0x541a8826b01d6 0xd412b82530132 0x23f2007c00f0042 0x2c2010c2290952) (w 0xd41a8800f07c6 0x3c13488a90132 0x2d7408680148163 0x1acc0bc89fe816f)) (q (w 0x9a40818b5d002a 0x195c1e8865481d7 0x66407580b681e7 0x3d405883650162) (w 0x27fc0eb87b2816f 0x3cc1bb84f30d66 0x40c04c83810752 0x9a405889fb0332))) (q (q (w 0x296a075c0b7001e 0x18d402189311256 0xd6413c81d707a2 0x2b2400a86b313fe) (w 0x3ac07ac4f307ce 0xd413481030132 0xd9a075c0b70162 0x2934498871301d2)) (q (w 0x16e418b831907e2 0x11744138575099a 0x1df4442879b09ba 0x15842b184af0962) (w 0x121c51a88fd0abe 0x1bcc38781d7086e 0x1acc4ff83d10d26 0x3cc1bb84f3002a)))) (q (q (q (w 0x40c04c83810752 0x66405b803504d2 0x3d400780eb0162 0xd413481030132) (w 0x1c62075c0b70162 0x23f207ac72b07a2 0xea407982290782 0x12a400780990702)) (q (w 0x25bc1bd40f38162 0x153c36e8091021b 0x5435983d103ae 0x40c07580f501e6) (w 0x66405b800f04d2 0x2de04c84f10162 0x31c3b284ad0edd 0x992075c09904d2))) (q (q (w 0x9a4007809907c6 0x9b458a87f681e7 0x2dc01a82690206 0x9bc03782b481eb) (w 0x26413480c5068a 0x190c16d862880df 0x31403786410c8a 0x3ac04c8269018e)) (q (w 0xa4407983f901ea 0x13cc00a83e3024e 0x2c405b800f09e2 0x26413480c70d2a) (w 0x129c158406f8206 0x1e6c00a80bb13ba 0x1a5417f82430ac6 0xdec03780b10206)))))))) (q (q (q (q (q (q (q (w 0x9a4007808f05e2 0x3c2fc82688133 0x26604c80eb80de 0xd4136817f01e9) (w 0xc0404c80b7001e 0x2640588015068a 0xd617f81030d2a 0x9a401a808f0219)) (q (w 0x3e075806f001e 0x171201ac4a711f9 0x3c3df406f801e 0x2c6161876e8133) (w 0x1e0a05bc2c30dc5 0x3ae0078b73007e 0x2b02079c00f1579 0x29643dc8267110a))) (q (q (w 0x3c0af40f5801e 0x4362798b408207 0x2162093c1d71021 0x6fa0afc0e50806) (w 0x1a120bcc1d901de 0x3c3dc417f9332 0x68e5bc86c88333 0x76601b804f00d1)) (q (w 0x1a0212dc00f1379 0x3c1ef4265949a 0x9a629d815a84cf 0x20c5c18b0fd9) (w 0x1b12134c00f04d2 0x832137c00f16f2 0x7320c5c20f0316 0x6542f1427580b6)))) (q (q (q (w 0xa1e0438aea8503 0x1bb20d1c00f0345 0x19da05bc6dd016e 0xaa600782b70506) (w 0x2de2031c00f00c5 0xaee36a82b5801e 0x1b52164c2c304dd 0x232a081c7610206)) (q (w 0x3c10242db801e 0xb8e00787b0840b 0x7340e781751225 0x2b217fc0ff1282) (w 0x3c19140ad801e 0x2ae00780aa8603 0xca2188c00f064d 0x3c1924317801e))) (q (q (w 0xc76007836c8633 0x208a15bc00f056d 0x3c460431f801e 0xc960078a328647) (w 0x1f12193c00f112d 0x3c51f4329801e 0xcb600787c28657 0x28f21a4c00f06ad)) (q (w 0x3c276434d801e 0xd56007884686a3 0x1eea1abc00f14b1 0x3c53c4361801e) (w 0xab600782ac86c7 0x1ad2057c00f015d 0x3c0004365801e 0x2e007800a8003))))) (q (q (q (q (w 0x6a21b3c00f0af5 0x3c29841a9801e 0x526007814886db 0x1dea1b8c00f155d) (w 0x3c5304377801e 0xe760078a5e8737 0x104a1d1c00f0aa9 0x3c3c643a5801e)) (q (w 0xd7e007835e877f 0xc521e0c00f0985 0x3c2ad4315801e 0x68600781a0879b) (w 0x20921e7c00f0c6d 0x3c49e43d1801e 0x8ee007823a87a7 0x29ca1eac00f0f79))) (q (q (w 0x3c41b43d7801e 0xf7e038831c801f 0xd821b4c36906c1 0x164418843e183ce) (w 0x2d9421c866e87c7 0xff62c082b687e3 0x104e2c987eb0159 0x59a20ac04f1541)) (q (w 0x1e04408441f9646 0x13c43b8442b8a2a 0x1ae43c080aa8867 0x73c16d443980e6) (w 0x111603980aa8877 0x44004810b027d 0x2b4055815d02b6 0x260cf87eb0a7e)))) (q (q (q (w 0x26aa008c2ed1481 0x24d43ba410b8b6e 0x24120413f824a 0x203a004c5690486) (w 0x2b1a0aec5690a7e 0xd4419685690c1a 0x22141ab44658436 0x12b6277898c891b)) (q (w 0x12ec27544b189e2 0x104e20983188977 0xa52261c18f168d 0xafa269c0930056) (w 0x120c0b944dd82ca 0x13fe07f842289db 0x1432283c4a913b9 0x812235c44f08d6))) (q (q (w 0xb6418e450d85b2 0x14c639183168a27 0x2b8a29dc5970639 0xada098c0e70262) (w 0x145228dc0ad0a36 0x80a28ac07d0a76 0x16c432d42039076 0x235c075453b8dc6)) (q (w 0xd52075c6cb0c76 0x21ac313454b8bea 0xd1402083188a9b 0x15561c7835e8a9f) (w 0xd422abc591062d 0x1424055455b8012 0x13e41ab456f86c2 0x15c62d1835089f3)))))) (q (q (q (q (q (w 0x99a2bdc9e106c5 0x175c1b1457f870e 0x161e1368a1a8b03 0x15ea0c0c19b0301) (w 0xa0c18e419b8506 0x1b2436286d305b2 0x163e056866e8af7 0xd821a4c4a90691)) (q (w 0x12a41cd43e387c6 0xb4e16983008737 0x13c42cbc23b0e8d 0x6ac0e4459d81fe) (w 0x3e43aa8b271206 0x1994191876e8b4b 0x16962ce85a5045e 0x82c01685a78966))) (q (q (w 0x23fa2dbc5a5025e 0x73c0d785bf1652 0xe3c46f86650ede 0x16dc48180930e72) (w 0x16942ce876f01f2 0x2b842d380870cca 0xac1fa8a24871f 0x167609a8ad101fe)) (q (w 0xe3c2d2c03d0131 0xe3e1c780570d0a 0x110a2d3c213063d 0x1c7433c45b78b02) (w 0x1a1a2dcc3cb0622 0x1bb22dfc6d70c22 0xefa2e2c73900fa 0x174610685c78426)))) (q (q (q (w 0x73c0f28b6b110d 0x83410983510b46 0x1b2a2d1c029004e 0x2a141b145d5856a) (w 0x177641d8af08bb3 0x17a65ab886b1021 0x2aa2f8cb7f06a1 0x7440e98217081e)) (q (w 0xf4c1df87eb008a 0x2b20e9c3510132 0x642df440f807e 0x5a408885248be7) (w 0x23c440645f9826a 0x20c10745fb83ae 0x60c0e445ff8466 0x124298460383d2))) (q (q (w 0x181659a83548a63 0x59c309c16f01cd 0x1d0a0c1c18303ba 0x21b418c461591a2) (w 0x18661aa886f0332 0x19ea1a1c3430e8d 0x2d241ab46278f46 0x18b63438681119e)) (q (w 0x1a1231bc135089d 0x10404c4641815a 0xc561c383148083 0x19b6089890d01cd) (w 0x8420b9c97b02e5 0x3c4341467782ca 0xcb404c860d0d12 0x1a76437835481e3))))) (q (q (q (q (w 0x28aa195c5dd0655 0x17760c888590126 0x24c57581ab0309 0x2c940f58a4e8d5b) (w 0x27dc57581470d5a 0x1c34031809307e6 0x177627785dd09e6 0x2c9432a822f050d)) (q (w 0x1ab60e781eb079a 0x1c24357c3410331 0x177438583870e1a 0x13cc38684ef0e36) (w 0x1ad616883008bbb 0x1ebc4398b7b04c2 0x21a44d3855f094e 0x84c117822b0a5e))) (q (q (w 0x19540c88063050e 0x177431a81e5079a 0x13cc38687090682 0x27e2297c4ef0e36) (w 0xe041c3870b05d6 0x1954143821306ca 0xa1e1a581e5079a 0x734356841910a1)) (q (w 0x61c574805510b2 0x14bc03182870c6a 0x13cc0c8870d0e36 0xd0400a418789de) (w 0xb8a143c33b14ca 0x246c5bd81cf094e 0x24c043802f0392 0x70a1b2c191004e)))) (q (q (q (w 0x21fc56882b1039e 0x2bac109819101fe 0x4b61f9812c8387 0x70e0c881c30bc6) (w 0x70a166c2710599 0x18c14384ef06ca 0x239401a8b7a8387 0x8bc1098093005e)) (q (w 0x39c0e7888d0d4e 0x26e430183f50226 0x57c21f81cd0392 0x1d2c02684ef0322) (w 0xd60e1863b09de 0x129c32d88e511fd 0x178c47c80870126 0x10fc0e483f3039e))) (q (q (w 0x18ec01a804d10fe 0x64427781c30e96 0x274c0d78b66806b 0x7244dc8b7b01fa) (w 0x644013802f039a 0x4b42d189b88387 0xf0a096c1c30502 0x21fc18182b10626)) (q (w 0x79402f8191059a 0xfd409a812a8387 0x70c2d1843f0392 0x13bc02f8191025a) (w 0x19b40e6405f806a 0x129c095c2b116ee 0x2bac0a3821310d2 0xd2c0f2836513ee))))))) (q (q (q (q (q (q (w 0x4aa096c19102be 0x2bac4fb81470322 0xd4277812c8257 0xbc095403580be) (w 0xd40c3405f96f6 0x73c1e9403589e6 0x130c0a383c28257 0x167429a8000825b)) (q (w 0x3a410984c3023a 0xf0c0c8812b0392 0x57e0c8812b0392 0x129c384834510d1) (w 0x84c388805f00b6 0x269c0f586350786 0xf0c0d584c3028e 0x57c4f88ad1039e))) (q (q (w 0x19b4592889282bf 0x44c0c889f7028e 0x138c57641878356 0x6a0e1c191093e) (w 0x155434441eb90fe 0x1dfc05586790c92 0x23411f855f0ac2 0x138c11780710126)) (q (w 0x2c940e78213030e 0x44c201805f035e 0xa060c881cd0392 0x26e420c81eb057d) (w 0x2c94140888d1012 0x44c201805f035e 0x7ae0c881cd0392 0x7ac0e1812315d5)))) (q (q (q (w 0x15420e1c1910392 0x3c209cc13907e6 0x95409c838f026a 0x129c0d984e3097a) (w 0x17c2618057025a 0x84c5c2840300b6 0x57c0e1803d0786 0x61c5754035806a)) (q (w 0x17e0c881c9039a 0x3c60a5880708e9 0x2cb2096c34104cd 0x99a09cc25505be) (w 0x7a40c2414b95ce 0x61615582a682bf 0x11ca09cc25d0271 0x6414b40f181e2))) (q (q (w 0x70e18785b8830f 0x5a209fc141027d 0x16c0854141826a 0x7ae09a846a8217) (w 0x108212ec15308ed 0x21447a42818236 0xa5e1a082e2850f 0xa9e1a0853904cd)) (q (w 0x8c6118822d1649 0x4b2155c1d70cdd 0x19ec11f82df905e 0xc4e27886ca847f) (w 0xa9a1b2c4f1110d 0x13c43a042a78702 0x76e0ed82e288d7 0x196a10fc21f08b5))))) (q (q (q (q (w 0x1cc101445b80ee 0x18543024203888a 0x282239c7430e92 0x7943184237846e) (w 0x1c2c03e86dc88eb 0x65425244c38cea 0x5741a8452f85de 0x14e60eb86c08a6b)) (q (w 0x1c6a2a8c1d70da9 0x13c0194555870e 0x194411486f08b3b 0x155438545a3917e) (w 0x16e60b886128aab 0x25022eec2630601 0x2040664603809a 0x184e48587168c0b))) (q (q (w 0xc6436880430c7d 0xbac4e245dd8bba 0x1ab65ca82668c7f 0x11a235cc1e50c55) (w 0x11a60c982ef059a 0xd8a35dc4f30d09 0xfac52643fd87fa 0x197c1dc46bf84c6)) (q (w 0x20c436443b9877a 0x1d4c3818008877b 0xa0456846c78d3e 0xddc330428181fa) (w 0x2a2c13246df8cca 0x295c27c42658d0a 0x18aa286c2d90a1a 0x794314462b868a)))) (q (q (q (w 0xa6c150843c8e13 0x10f60c98b448537 0x20aa388c3f30245 0xfac37442e185c2) (w 0x260c36947138dd6 0x1c7628483608e33 0xd42391c1950d4d 0x3a40e08725951a)) (q (w 0x1c9e1ac83e68383 0x1cb656b8a0504bd 0x124a39dc07d0639 0x24343454b8a96) (w 0x2bec39040098e0a 0x10041fd87310eae 0x1dc4548876887f7 0x46c59344018ec6))) (q (q (w 0x72e20281cb039a 0x1d2a390c28d128d 0x1d8e371875981e6 0x1a142e28a230c85) (w 0x20443c086008ed3 0xbc015805e8eeb 0xc0c18d4777944a 0x4f6049813c8637)) (q (w 0xac3bdc0271335 0x1e06167865a8efb 0x1e0e35388671595 0x25023c6c5330ae1) (w 0x13c43c0479380aa 0x120e241841c8f03 0x12741bd84e10c45 0x138609182f11432)))))) (q (q (q (q (q (w 0xcec1a08a6f0029 0x127425284a70fa6 0x195c2538802893b 0x127401882ef093e) (w 0x1276278865b0a66 0x14ca311c8030cb5 0x19223cbc1cf082e 0x1ac3bf80c7162e)) (q (w 0x21a4408833b0abe 0xab432885a30c52 0x10fc558864f041a 0x48c27886691082) (w 0xac16884e10cb2 0xbbc32b82e9004a 0x1e5c018849f094e 0x129c17786570c46))) (q (q (w 0x1ae3cb8031093e 0x1ac25281930939 0x64c2d1878c855b 0x1ac25282ad032a) (w 0xab629983d280d7 0x46e20e811b1425 0xba61c089a311c9 0x12bc3e982fb09ad)) (q (w 0x157c11e82850aee 0x14ca17dc32d0c1a 0x12760e787090fca 0x192c32e829b05f5) (w 0x115c1b185d70ca6 0xcb42f2849d1032 0xbee03583e908ae 0x2cdc4e484d50479)))) (q (q (q (w 0xcb42fe85e50abe 0x198c1f98661093a 0x19a217dc06b05f6 0x5217dc2fb0f02) (w 0xcec1a08951082a 0xbbc3f48338882b 0x188e2d1857089af 0x139c32b84a7052d)) (q (w 0x10f4015805b0562 0x12740c984ef10fe 0x1994279865b00c6 0x23e4311429785f6) (w 0x127414b87d3094e 0x1ac031841507e6 0x1994279865b09de 0x2d42d1429785f6))) (q (q (w 0xb8c434838111ca 0x105401784a1094e 0x14cc279865b09de 0x127617d8665052e) (w 0x19262b8891d0c45 0x199414b853309de 0x139a24ec49d05f6 0x199427984ef005a)) (q (w 0x1ac24e849b05f6 0x14cc279865b0296 0x105417d8665052e 0xbec33284f30cb6) (w 0x84c10685a280d7 0x2e343cb83d28297 0xd044a88015009e 0xcd40178648852f))))) (q (q (q (q (w 0x29bc5a6805b039e 0x52c1e189d085f7 0x14cc31185710426 0x13620a5ca6f05f6) (w 0x19442d18abb076a 0x19a428886530c96 0x2b6447042fb80d6 0x157c30688c705f6)) (q (w 0x19a433282ad065a 0x195c1a28629067e 0x196c27884f30296 0x2b4a0a5c33b052e) (w 0xa5e0ef81e3098a 0x13c427985110dbd 0x1344a080630cb6 0xf4c0e787090a66))) (q (q (w 0x14d2035c14b00d6 0x19342998709009a 0x2132035c3d300d6 0x31c53e414b81fe) (w 0x19140f283d2855b 0xcfe279874885f7 0x324004808314f9 0x24d411486ef0cce)) (q (w 0x1b5c1df84f10ee2 0x1af43ab86a103ae 0xcb42af835105f6 0x1a842ad400987a6) (w 0xed635e87570e0a 0x199c04180c310a9 0xbec10d82290dde 0x20e1df83b50d0e)))) (q (q (q (w 0x20c3b880090959 0x20e15084628013 0x15c217dc0990d0d 0x15c32286d703aa) (w 0x84c01e82fb0096 0x204217dc02711aa 0x20ec22243b583ca 0x74c343441595e2)) (q (w 0x12760d2887e88c7 0xa14256c1d70ae1 0x139e4a08062898b 0x24288c2b50dae) (w 0x1bbc17d83d3039e 0xcb42af8771126a 0xad446f86d68a67 0x14d617d83d3039e))) (q (q (w 0x524322838b08c5 0xbdc18c44638dae 0x1541ea872b0742 0x1a1c0318941007a) (w 0x191406c838b0b12 0xad40f281e30dae 0x1bbc4628219042e 0x1a840cc829f0a6a)) (q (w 0xd5443780090eae 0xf4c0e783bf033e 0x1caa0cfc53309a2 0xf645b0834100aa) (w 0x24273819f07ba 0x231423183d3039e 0x1d5c38286a10dde 0xbec288419f877e))))))))) (q (q (q (q (q (q (q (q (w 0x241e981cf033e 0xbde2f98008833f 0x79436b87930c89 0xe860e7800903ae) (w 0x108219fc19f067d 0x1dc2088c1190222 0xf7637783d581e6 0x157c39583a10485)) (q (w 0x12c41ee43a1865a 0xbde17b8b0487bb 0xbdc0a085f902e5 0x1b5c4a9855f0efe) (w 0xf74004876d0742 0x5360a68b5882e7 0x5cc07f8b711281 0x12c45b7813505f6))) (q (q (w 0xf7459c800907ba 0x67c3a484f30012 0xcb42af812682e7 0x73c2b842f78dae) (w 0x86c17b8b9907bb 0x7e449c42f78012 0x10ca210c0af0ae2 0xbde0cf874905ee)) (q (w 0x1fac05285bf0741 0x2cfc0e5443386a2 0x1fac2df80ff1042 0xbdc37782fb06a2) (w 0xfe41d08009014a 0xe2c46242f782e6 0x15c40218645111e 0x3a41a88a8d037e)))) (q (q (q (w 0x75c1d0819f0e92 0x2132231c2f70d0e 0x118c0b585118032 0xfe41d0830f0012) (w 0x118e17b868702e6 0x1b5c07f84950295 0x2417b868708c6 0x5cc1fc83a1061e)) (q (w 0x75c45086d685ef 0x1b5a187c3d3039e 0x73c0eb82fb1282 0x3141df83d3118a) (w 0x67c3a48009061e 0x1d242798a1285f7 0x3fc17b89fd033e 0x10cc004817307f2))) (q (q (w 0xf520b9c2fb0d0e 0x2dbc200419f8962 0xfdc004819f0dde 0x1db419685e50962) (w 0x15c2004c173067e 0x53410541738982 0x53607f8167169e 0x7f20cfc9b10941)) (q (w 0xecc168837d04fe 0xbde03881fd9326 0xe7214ec29d06a1 0x12a409942fb8442) (w 0x18c407983ba861f 0x17ac0b9847e867f 0x904246856509b2 0xf4c0e78b7482e7))))) (q (q (q (q (w 0xcfc15a862f0743 0xeee42f8008867f 0xf561c183851111 0x18fa200c95d0011) (w 0x10c36a44338e5a 0xd1431c44638c86 0x1236188831705b2 0xdea24ac03f067d)) (q (w 0x129400444b1874e 0x125624a8a06894b 0x14aa299c0710add 0xc1c55845358b8e) (w 0x162609a85348acb 0x222dfcb1b0011 0x138c55845eb92ae 0x127c310860f09c7))) (q (q (w 0x2622f9c1950246 0xaac1e946298092 0x1bb440083be8c8b 0x192e55687668c93) (w 0xb64326c4a906d9 0x1f410d82008caf 0x19761158b248403 0x12e654184b90bb5)) (q (w 0x22330c16f157d 0xbac0044663914a 0x6360c6800885d7 0x2225bc4b70011) (w 0x1284004449f893e 0x128e25180088943 0x221f9c3f30011 0x121c1fc4195832a)))) (q (q (q (w 0x126e24d800887f3 0x22172c2e50011 0xbbc00442f185e2 0x6460c8800885df) (w 0x220cbc487032d 0x26cc00441938326 0xfde24383f68ccf 0x22343c9f10011)) (q (w 0x2a2400446a19506 0x1b5e53f80088d7b 0x2236fc7a70011 0x188400446ef942a) (w 0x1c1654380088c43 0x22384c7730011 0x2994004472b95de 0x1d5e53380088e93))) (q (q (w 0x223b6c7790011 0xbcc004461f8c3e 0x1dc650f800885e7 0x22307c60f0011) (w 0x2bb400447739082 0x1e0642c80088ef3 0x2ca23c6cb3b0011 0x121c5804793890e)) (q (w 0x1e8652480088f2f 0x223d1cad10011 0x9ec00447a79422 0x1ea649f800884f7) (w 0x22158c2b10011 0x20a4004435f86be 0x10fe21f80088f5f 0x2205ac0b50011)))))) (q (q (q (q (q (w 0x121c09045db8bb6 0x1ec64e180088243 0x220e3c1c70011 0x47c00447b396fa) (w 0x48e0918008823f 0x223c2c7850011 0x62c00447b595b6 0x1ee64fb80088317)) (q (w 0x2225dc4870975 0x2bac00447bb90c2 0xd601a80088f7b 0x11ca02fc05f0011) (w 0x121c3164473890e 0x1efe44a80088c5b 0x22166c2cd0011 0x18fc00442818502))) (q (q (w 0x11a623480088c7f 0x22297c52f0011 0x135c00447118e22 0x1cb6396800889af) (w 0x221fdc48707f5 0xb8400444878e46 0x10f621e800885c3 0x22391c7770011)) (q (w 0x282c00444e189c2 0x67e0cf80088eef 0x223e1c8ad0011 0x17cc00444338866) (w 0x2625c80088be7 0x1d2a25cc8010dd9 0x84c25647c592ee 0x1d123e5c52b0f93)))) (q (q (q (w 0xf9430482610552 0x1c544d58339066a 0x228c44e83610b06 0x1cdc1fc808d00b2) (w 0x4bc0c480e71122 0xf963e581350ea2 0x290c19a80610199 0x33601981b10136)) (q (w 0x4bc45183e5041a 0xf963e5808d00b2 0x2341f280310ba1 0xbbc09780cc87cb) (w 0xf942df81950c1e 0x33604680591146 0xc2404d81b10075 0xee19a803300c2))) (q (q (w 0x832010c1d70041 0x832030c0310f92 0x3a42fd403b8076 0x5d40ca83f9083a) (w 0x227403089ab0076 0x16406684371146 0x234030403b811a 0xcec0eb879c80c3)) (q (w 0xec0308425066a 0x19dc570403b80b2 0x16406086b3031e 0xf4a01dc08d0076) (w 0xfac07640618d2a 0xd04397409b86c6 0x4b444183ca819b 0x25fa076c3890682))))) (q (q (q (q (w 0xe040cc4309884e 0xf960be89388797 0x174632186d503aa 0x265a2fdc11d0b6d) (w 0x8941df467784a6 0xf4c0f181df0a02 0x1b0c34686cd0726 0xc4c19d81990c9e)) (q (w 0x1b64191864e8627 0x4a41f643138626 0x4a629484f702f6 0x172427d845f14b9) (w 0x4a610d84d90252 0xfb452e8227061d 0x150c2b985790a46 0xdb4206812901a6))) (q (q (w 0x1a343668321125a 0xd542fa860d0d86 0x131c08783510a16 0x77c254832d0bfa) (w 0x4a6023833b0652 0x1b54360821b0265 0xb4427989f90da6 0x540e18301156a)) (q (w 0xe7c142839c8267 0x147c18c82d50aee 0xedc14c81330252 0xd4c1ac8919002a) (w 0x1b3c361868d0d9a 0x19bc1ec8313012a 0x131c08783610b22 0xca4254832d0bfa)))) (q (q (q (w 0xcec19486950676 0x1a7428f4095941e 0x2563598094821f 0xf5427b807b0155) (w 0x142408780470332 0x13bc36c412986c2 0x5ee0d581ec8267 0xfc20f6c1750941)) (q (w 0x1b4a14cc03d1402 0x1b0422a84570c6e 0x156c079834d0d4a 0x19bc361868d0d9a) (w 0xfdc36a86b3084e 0x13cc27886d90da2 0xc4e28686c085ab 0xc4a152c4f30549))) (q (q (w 0xe7423286c90426 0x32439383810752 0x1a3436680990532 0x54359866f0d86) (w 0x1b5416a8095160e 0x13c436c84a909e6 0x1a542834299854a 0xedc1f380c90c5e)) (q (w 0x1b6419685fd0532 0xa94583801509e2 0xa6616a80950d9e 0xa9636c80f30d81) (w 0xfcc5b742d589e2 0x1b4c22b81728627 0x1b643c282130626 0x1b5414c82d509e2))))))) (q (q (q (q (q (q (w 0x115c1a6417389e6 0x1a92189c6d90da6 0x109c2ad83130b12 0x1b54361868d0d9a) (w 0x5cc2ad86a48627 0x1a3436683130da2 0x13cc359866f0d86 0x13aa0b9c2d509e2)) (q (w 0x4bc08242d58772 0x116c397410581b6 0x48c01487a88627 0xd6636783218802) (w 0x97c14583750d89 0x12841308279060e 0xb433783390f4e 0x9fc038808f004e))) (q (q (w 0xbac36787b506f6 0x7b625381ec84f3 0x1ea401e80590b1d 0x99c2d987eb06e6) (w 0xcec36785450d96 0x19ba183c2790702 0x199c03880ab011e 0x99c2d987eb060e)) (q (w 0xcec36785450d96 0xfd213cc2790702 0xd6417585c10ef6 0x1e9a183c2790f4e) (w 0x19ba1acc279004e 0x199c13f80590a36 0xf4384826106b2 0xc1c36282790f4e)))) (q (q (q (w 0xc1e359866e84f3 0x29721acc1cf1021 0x1b341ca84a90b9e 0x205c12043738d86) (w 0x1b54277887d0db2 0x664196855f059e 0x1b0c34686cd0676 0x4ca04ac0950d96)) (q (w 0x17c4364413386e6 0xdd625a80e686e7 0xe4e12b8405152d 0xe4a1cac52507f1) (w 0xb642be43938806 0xfe40468954873f 0x12aa1dbc4ef02c6 0x2d6403643b98a22))) (q (q (w 0x8c4088898704e6 0x17fc00c80290046 0x14943538acb02ce 0x2341dc83f9026a) (w 0x1b600084f109de 0x2a6c088c87707a5 0x8740304231811a 0x1b407d823102ca)) (q (w 0x249a030c001076e 0x1b6046852b02ca 0x13b2118c1d70479 0x640b5841d0232) (w 0x171c036411987f2 0xede2ab8360847b 0x2a6a08cc23d0231 0x1204592823d811a))))) (q (q (q (q (w 0x46409a81410bf2 0xfe442641198032 0x13d21dcc1350283 0xa42dc80bb018a) (w 0x2343538a9b0f06 0x4641c9884d07f2 0x4641dc806102ce 0x8f407343b980c2)) (q (w 0xee407d81650726 0x149211ec0610232 0x21ec1f1439380da 0x5410e83030773) (w 0x12321eac39307f2 0x24e40ba8a3710f6 0x21bc34a83b9036a 0x2f20dac01506aa))) (q (q (w 0xfe41ea81b5018e 0xad42bd40bd8726 0x22ac06080710122 0xf405e41b586ae) (w 0x1b41c98015036a 0x18411e81190b8e 0x2f6063855280db 0x1b407f83950295)) (q (w 0x40308119047a 0x4661ec846a80c3 0x8c20dac2a10b69 0x115c04d42df85be) (w 0xe4e21484c88137 0x84c11482b300d5 0x39406f888b077e 0x1d72114c4f101c6)))) (q (q (q (w 0x84c10d821905aa 0x95e203840904ae 0x8a4159c6e7077e 0x222c1f586568453) (w 0x39431b84f10ea2 0x1e8420380e301be 0x6ea16ac4030812 0x6ee3a884070806)) (q (w 0xfac32b84f10eb9 0xb5400081bb072b 0x100c3d08363109e 0x13f45b487330812) (w 0x6ee06f80e501c6 0x9fc22883950ea1 0x1f3c455811d0a26 0x95c5b4840706ae))) (q (q (w 0x38c27e86e700fa 0x8da16ac0df01ca 0xbc32f83810192 0xb44012856b040a) (w 0x288c251888b0c7a 0x22ac284817509e2 0xd5c1b083a305aa 0x6ec373825700fa)) (q (w 0x1ccc204840309fa 0x37c07182290d6e 0x5d424f402581ca 0x1f420484030746) (w 0x1d5418787508377 0x13c4279844f1116 0x1f40dd87cf023a 0x101c20186e704ae)))))) (q (q (q (q (q (w 0x38c11486b70e66 0x941d080e501be 0x101420181e0804b 0xd8c42781e08377) (w 0x100c01288210002 0xad43674025880a 0xea44fc4025804a 0x464191888a83c3)) (q (w 0x197c07280e301be 0xf4c0e7841703c2 0xacc01282b50d9e 0x19fc143863c804b) (w 0x6f417c803d0086 0x2be41e6865f0e4a 0x5d4012874110ee 0x38c3c684fd0f7e))) (q (q (w 0x1e8436780df01ca 0x13f2021c4030812 0x18f401e80550622 0xca40e781e50392) (w 0x21bc07180e501be 0x226c57c411986aa 0x37c07281190676 0x18a08cc02501c6)) (q (w 0x100c08c82610836 0x63c0128741080a 0x38c06f888b0086 0x394088404381ca) (w 0x10e071804301be 0x39406f81b70221 0x18c3a0411181c6 0x4443678821004a)))) (q (q (q (w 0x6ea088c4050806 0x43a683510a7e 0x1e6c0da84c88233 0xd541a382270446) (w 0x464194839d0736 0xe1c37e869b0f2e 0x943a080430e66 0x39407180df1116)) (q (w 0x238431e40438222 0x39406f887703ca 0x1cac02181cf01c6 0x222a021c4090806) (w 0x39407180df01e6 0x229c27780430dce 0xb6a012c0250e82 0x13bc344404383aa))) (q (q (w 0x38e4cf815a81bf 0x1eb2072c02504bd 0x941d74111804a 0x6d601283328233) (w 0x39a0ddc0250d41 0x9456a40e7804a 0x88e0128b2c840b 0x2952114c0250f6d)) (q (w 0x944df4257804a 0xa1e01287a884bf 0x47a159c02515e9 0x945c4411f804a) (w 0x62e012818a85ab 0x4c2188c02513ad 0x940a24131804a 0x60e0128182828b))))) (q (q (q (q (w 0x16e2191c0250cd9 0x943964333804a 0xe860128432872b 0xc82004c0250011) (w 0x942a24321804a 0x960128374875f 0x90203fc07f0461 0x47409286db14a6)) (q (w 0x157c05580710886 0x14f43d585d30a12 0xdd612682490a6e 0x1b6c29985c7041d) (w 0xdd40ad811d0ff6 0x409285b686eb 0xff2092c24d0492 0xee63798249048e))) (q (q (w 0x12821eaca2f0df1 0xb1437943e389d2 0xfcc56e83948803 0x92c124873a8807) (w 0x39418583a0880b 0xfcc36b8a9f0f1a 0x1bdc02787a68743 0xcec1a58633145e)) (q (w 0x13cc37c824b0492 0x10021a5c4ef0e0e 0x22e175808b1336 0x1bdc045829d0db5) (w 0x194c1258249145e 0x1be41a58707079a 0x1932045c4ef09e6 0x17321a5c24b049a)))) (q (q (q (w 0xdd43394401900a 0x101e16186f886eb 0x91c1a0869d0601 0xf8420243018496) (w 0x2932204c6f707c3 0x101a206c355136a 0x266a20dc70309e2 0x110e388843385e2)) (q (w 0x227401580290f85 0x116e1f981c688af 0xdd2232c2b50d86 0x1b6c0c885e30122) (w 0x1aa415a86c3024a 0x28e2092c4650e02 0x58c1f987010b02 0x13cc27887030e0e))) (q (q (w 0x1b0c1268249024a 0x10343814125856a 0x1bfc126824709e6 0xc0437c4125824a) (w 0x101a206c6f5024a 0x99a203c703024a 0x1d243bf833b0b52 0x1c404786730156)) (q (w 0x1b0c267899b0702 0xbac09286f9056a 0x11a420386f3081a 0x1b0c20684070de6) (w 0x7940454407856a 0x18fc14781110c66 0x1f1a045c7b5080e 0x22c234805b09ae)))))))) (q (q (q (q (q (q (q (w 0x194a045c2b50d86 0x22419d86db06e2 0x1b0c3a4811f0126 0xe0409286f9056a) (w 0x220c09640898116 0x22418086f48117 0x5aa044c1250df2 0x13cc1ea412582e2)) (q (w 0x92c12484ef0e0e 0x17a1b8c0890dee 0xd5c01e88ab07be 0x92c1248247076e) (w 0x22437b82b50d86 0x1bfc1f9870087ab 0x1f5c2eb8a4d1472 0x10fc038831d0b36))) (q (q (w 0x934124824700be 0x6441b887030496 0x1bdc38382b50d86 0x169c33941918112) (w 0x64401e805d0786 0xad436183d50dea 0x6441b8841a8323 0xad401a86c28323)) (q (w 0x1a7416941918322 0x1a4437d824f048e 0x22437b80050006 0x161f981628007) (w 0x19cc45583df0559 0xd1431983e106ae 0x92418086f90006 0x1b6c15a86c30496)))) (q (q (q (w 0x1bd404486f70322 0x293445786fe8007 0x19cc202859b0fae 0x1b6c0448408849f) (w 0xb344f342d38322 0x19cc02e80190326 0x1bcc15a86c305a6 0x162c52642d38006)) (q (w 0x22bc03886ff063a 0x93412482470ffa 0x1c0c15a86c30496 0x1bcc04486f706e2) (w 0xb4c12782d30006 0x93412386f30006 0xdc438180890dee 0x1c0c16381910db6))) (q (q (w 0x9342a5400386e2 0x5d4044c0030496 0x93e0ae85848323 0x1740c8812b0391) (w 0xad436183010dea 0x86457241c98df2 0x72404c867285a7 0x93c15b4301807a)) (q (w 0x5d44da880a849f 0x1bfc180808906aa 0xad4361824d048e 0x7241f086728113) (w 0x1c458582b2849b 0x142422280ab0ca6 0x1be40e486730fb2 0x93437b82910112))))) (q (q (q (q (w 0x93a126c3b90db6 0xad43618249048e 0x105c4738322849f 0x1b0c4cd84b315c2) (w 0x1bcc0498291056a 0x39a15bc24d049e 0x24343298707046a 0xe241c384b301fa)) (q (w 0x2b840c78b4d0072 0x924583833b001e 0x1b0c04486f90496 0x12ca007c6f7056a) (w 0x194c2c6823300e2 0x92412380ed0682 0x1b0c37b86f90496 0x1bcc00786f5056a))) (q (q (w 0xc12682b7049e 0x3c5178706801f 0x92c12482b70dee 0xdd2007c3010df2) (w 0x3e00787010392 0x21fc5a7803d0875 0x724339819101db 0x3c35482b50d86)) (q (w 0xd2c383400f8112 0xe007800309e2 0x113a007c09312a9 0x1cac14984df09ba) (w 0x10d412982550ee2 0x1b7c08a84f309e2 0x2261f987f70776 0x64c07084f10f01)))) (q (q (q (w 0x3fc1f98723026e 0x1882070c3bb0112 0x137c39540fd8326 0x3843318177061a) (w 0xfcc36f808901fa 0x39413682928113 0x2241f981770f5e 0x5a406d815481c3)) (q (w 0xae42798479029e 0x1ebc33181930526 0x188412a808902ee 0x38627883f301c2) (w 0x3f6136828d01c9 0x4560dd82ef04e5 0xfcc07e87a504a6 0x3f638284f10112))) (q (q (w 0x4dc0738025161d 0x6540c9818d06d6 0x18843d284f30572 0x1c1407e825504b2) (w 0x96070808907e6 0x96407ec4f30ee1 0x384012844909e2 0x13c408a8088826f)) (q (w 0x94c07e4089826e 0x384012844909e2 0x45606e84bc81fb 0x59439087230202) (w 0xfcc39580e509e2 0x112407e8089057a 0x9609b80e1004a 0x9439581151425)))))) (q (q (q (q (q (w 0x3f4072808915ba 0x961f984f1026e 0x62a044c0fb0249 0x1e6405540e18cba) (w 0x4061c786ec81fb 0x42c176805b0451 0x4561b7825e8217 0x17e44758a9b01cd)) (q (w 0xc140004125826a 0x234c27483e6826f 0x55607986e0829f 0x16aa0b4c2b50db1) (w 0x64600183850706 0x726583827d15ed 0x25ca008c05b0021 0xe5202dc0570102))) (q (q (w 0x8ce1f987a7148a 0x8d6072839512e1 0xdac54080fb01cd 0x13bc1b5424789de) (w 0x10c42a9424984a6 0x91c3dd824901ce 0x14bc3d884a5031a 0x11b4382828d05de)) (q (w 0x8d4012825302ee 0x5de1f986bd0466 0xfcc17782e10375 0x1b5409386ec8377) (w 0x5dc0dd42338ede 0x6ee27886e282ef 0x2600484b70bb5 0x5c424284ef08ed)))) (q (q (q (w 0xfac2fd40db81b6 0x91e05e8462846b 0xe041d3812d0e8d 0x92e38e86408493) (w 0x2126c9170ec1 0x14cc342415b82b6 0xe3c2f1424f811e 0xebc0ed874684fb)) (q (w 0xb8a0edc3810676 0x1a12146c7470f1e 0xcc438b82610a36 0xc2c07281db0eda) (w 0xa432184a1094e 0xa1c01e8059009e 0xdec1bf827f1442 0x92a0edc2f1049e))) (q (q (w 0x1a12149c6850092 0x264c3b742a7854e 0x93c1e5837a856f 0x76c5a8874705e2) (w 0x93c1bd83a70daa 0xa743b741db85e2 0x76e376855103b6 0x128410d84a7126d)) (q (w 0x1bb43b782f10326 0x1d1c5a88198853b 0xdec1c0829d074e 0xbc40ed824f023e) (w 0x1ee4225827c823f 0x93c252837f0576 0x47e178811f032a 0x10639480410c85))))) (q (q (q (q (w 0x1bb425c84970745 0x19c064855283b7 0xa40118571039e 0x76c4c9876f0436) (w 0x1bb40188175049e 0xa76363835083b7 0x93c0ed82ad0aa5 0x1dbc258834e83b7)) (q (w 0x199405e8685082a 0xc7a170c7170dda 0x1a143b780490436 0x19c17080c31326) (w 0xb8636a86ed049e 0xb82180c32b0cc9 0xc4014802302ea 0x76c08f8197034a))) (q (q (w 0xd0c13340238e52 0xbec3b741978e8e 0x65c1d484b10cca 0x16a4376837b0702) (w 0x47c018824f065a 0x8a44d540238046 0xc40148023049e 0x288412f837a8047)) (q (w 0x65e018824f0052 0xb4c33289930241 0x247c000889d0d0a 0xf041ab85ef1072) (w 0x1bb401481750ec2 0x9fc08f899b0ece 0x486127803106fe 0x46e4a080ff0235)))) (q (q (q (w 0xe941b382b70971 0x1bb408d80010bde 0x12e208dc99b0ece 0x86c3b741db9326) (w 0x1d9c37683a503b6 0xea41538746856f 0xc0434242a78e52 0xdec37682a705a7)) (q (w 0x46c36a86850092 0x154405342a78e52 0x1dbc4c981db092e 0x22743428049054e) (w 0x46c36a82b70002 0xfe401481750242 0xc412780231336 0x8e0cb8729023e))) (q (q (w 0x15443948ae70491 0x6d208dc2231396 0xa341718b5104d6 0x19940f082050e8e) (w 0x93c510811f0042 0x1e4c0eb89750702 0x25d408d876f023e 0xa4127818f0daa)) (q (w 0x1a12010c0310046 0x14d401140418082 0x47409a82688237 0xc401082950236) (w 0xc5a08dc023049e 0x7fa090c1a90372 0x17dc22882210a16 0x124c33281850ede))))))) (q (q (w 0xfa415980e50232 0x47c37683c90b0e 0x93c1b782e705a2 0x65e2ec8766830b) (w 0x47c376817d030a 0xfe43fb41a98002 0xdfc15c811f1336 0x63c13e41b5849e)) (q (w 0x3a428186ed0373 0x415c81b50846 0x213c1fc876706fe 0x47c127899b06c6) (w 0x36b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,67),(2,8855495628298892206194),(3,222849156487367541195838406662),(4,1058472920119418994),(5,103375185313602399407587406),(7,1058466321506164911),(8,1040451924875927735),(10,1753174),(11,13624508557),(16,1080984320985161840),(17,1080984319575875696),(18,1058472921126355058),(26,102816619053134),(28,127008023109787),(29,118210050777247),(32,1080981568917536880),(33,30238650343446),(41,64987511270063823201181838),(45,927842140230508701),(47,842273745968218226),(48,69823362131476081516896302),(49,15436537953),(53,1277980),(54,4685766513304347480740719527616558),(55,100066161819678),(58,157236269932573),(63,47832782790687),(65,307042076882518938999410982946),(68,1085494515534733454),(69,188572754477143),(74,119309226369078),(75,828762948696793241),(76,253974),(77,4612203994514123972650),(81,1058472916629209118),(83,270246766048395286),(84,1288077325875011610),(85,19193389082),(86,19193389078),(87,2080587798),(88,1135039055814991951),(89,166037463359530),(90,120960977428594),(91,1080987069697179706),(94,1080977171072409753),(102,1008926169338945623),(105,1378133375436881971),(106,824256598410469415),(108,14905419600110310195234),(109,8892384613397849039017),(111,132501755363358),(112,562081301574764766021884788850),(113,11142968456282010255407),(114,14228750536),(115,12081004712),(117,554663030772336848386302378015),(118,1040432131183337503),(120,1080994218401956027),(121,1024059),(122,563003285909766175),(123,10846928735012546469894),(126,3758350362),(128,1080964527627829306),(129,8855473083357954695210),(130,8486344547104082747565),(131,120410684514446),(132,1040432130981044275),(133,8080642291466648273050),(134,132501754994718),(135,517963990832963606),(136,119311441690777),(138,8154447287109207810198),(140,139103053766856),(141,131956093640816),(143,131956093108336),(144,6936868843000473018281953585455155),(145,15167873138),(146,1058448728514576526),(147,175930249535543),(148,2332724721747608004249686741631007),(149,185),(150,193520556802135),(152,8892389088408227872910),(153,62478604313250461128773536778277290038),(155,12685000875),(156,1139531116678127770),(157,1053944579802652841),(158,120409074098346),(159,110024055992072573796343851),(160,8634116675671562698867),(162,98967926169768),(164,450585),(165,8523413693231168676015),(166,69823841746828046554751146),(167,9298262518766062960800),(170,119859250700378),(173,20268302378),(174,238056549564463),(175,12282405017),(177,1080990919330029743),(180,16912924796),(185,123707273224246),(187,1058472920454709362),(188,1396172513025007638),(189,103916265455784),(191,8855491084563197567006),(192,282280554353321082217820389410),(193,72844680538322124993282214),(194,326710123002260960965980260727655548977202),(195,70730646931632093517963423),(197,6936818041063652671602),(198,12148170866),(200,307044495029306098179413598260),(201,12282388594),(202,12550824050),(203,1080992560946044975),(204,6510313560),(205,486447589735653418),(207,7748465774756885626994),(208,307043588298061411508531429442),(209,14631223386),(211,103916131229862),(212,39881525657401613561202472570741194807),(214,824246153520562329),(218,594281042403685050804081909872),(220,8855491100510008852592),(221,139100703948858),(224,91812912316438),(225,846816880043695580120248672326),(227,124259512279154),(228,1040455773166624969),(229,8597025012095827361942),(233,3689646084756601061407),(236,972895727750717593),(238,1085468127255675049),(243,3514715),(245,76170997623352613364146330),(246,115456573587507),(247,131955221282874),(248,12282282041),(254,503678055741790088286143465109240276279323),(256,11585118278274758623263),(257,270248416054075421),(258,121510733349021),(270,102815008759950),(271,14020088509751536082989),(273,1139531116342476954),(276,8523382168583801094294),(280,21475328055),(281,11807051246234089472112),(282,770178765380444234),(283,623988277582909994478114914452),(284,9298001285247925452954),(285,131956831871073),(286,4685766513304089212805740812460078),(287,67705675483925524502741022),(291,594273485252032695143051747351),(292,106394807259574085708808279),(293,131951999451158),(294,1080990361922756655),(295,131956093444208),(296,1805998431794724930),(299,121510599155912),(301,483357),(302,1135037413930401981),(303,995413729243398294),(306,886437612163939256875883356190),(307,193520556802136),(308,1425450),(311,13825917006),(314,118209782366374),(315,70730646931632093518160014),(316,986406528108871734),(317,1049459124130234482),(320,8523287577596651708530),(322,15089999657227509891106),(323,986406526230118514),(324,132501755133982),(329,1080950779504418871),(330,1053962723422486682),(331,911161652015267866696577654818),(332,1013409982253522998),(333,199018786078797),(334,131948911910943),(338,138550948839478),(340,100954161428872561898938438),(341,100066161795102),(342,1013410532143874201),(344,16375799922),(345,986399382491603098),(346,55),(349,16107618416),(356,113261912399969),(358,1040449725315604594),(361,594258977182804472331392925718),(362,76472638732920062094139546),(365,3758350358),(366,68725584125983),(367,436899747228778551),(370,120410819158130),(372,1135030264956944477),(373,120410953375858),(375,14430134386),(376,14698569842),(377,120960977182834),(378,1058466322848276639),(379,61484137663792735386316477421599547419),(380,11437373169657520209951),(383,69822218379288214724108314),(385,123159664853081),(387,12214255646),(388,13208386732862775025702),(391,563013182924087356),(392,123709890977992),(393,8265123215508995792923),(394,4612122917624860860447),(396,1540279456911474710),(397,8265105198912805240857),(400,124259512541298),(402,252231819058208790),(403,53332488683580),(404,68727194976312),(406,413),(409,132503232192687),(414,2028481147634597923328545819787298),(415,123709487775768),(420,4612203982417817985053),(422,7584186472),(424,432),(426,420),(427,416),(428,175934276608059),(431,1032495794575179479632694444058),(432,428),(433,424),(434,139100435513401),(436,6107160605),(438,63779392733266),(441,981884778284761119),(443,63779258556504),(453,10671595673),(455,1080966727188471920),(457,1693417238478389289),(459,1013397337870090382),(461,68727195140188),(462,68727195009084),(463,103367400765086945107173401),(464,8892389116448727556210),(465,32989308665882),(466,481918149437308975),(474,175930249535513),(475,47834259308566),(478,8043618185727237677083),(479,60),(481,12617998487),(482,12987642848257789141079),(483,12617969311018801094687),(484,8670987648569691291822),(486,563003285641297949),(487,12987642854858214801505),(488,4612203985717024194620),(489,56),(491,66196141802114400809312278),(493,1080987069697146934),(494,1515580),(497,995410979054829682),(498,517946396499173398),(502,194620672491619),(503,120960977658043),(504,963870386419859479),(505,129208120270962),(506,15705358563),(507,15436898419),(508,15705333875),(509,1666451723256750181),(510,5302206534),(511,5301854230),(512,11142819811655247192111),(513,8892389116448593272946),(519,157233854013465),(521,396364601467592726),(523,14161477815),(527,8597218666330316988586),(528,265743168031678486),(533,562999985160257567),(534,1621357445551800360),(537,1058466322848104562),(540,3959676957),(542,1040432130981847154),(545,1058472920723611762),(555,71032915230462858631528562),(557,1058472920723415154),(560,7707625169460437423101979533148226),(563,21475287065),(564,1053960524197716082),(567,100616455323807),(568,1612345298024587305),(569,70730646958599258543751206),(570,102264782405689),(574,94909974701381909530165295),(577,1085494518957351078),(579,1058448728514576498),(584,111829881547431942942285874),(586,1013393482733314071),(588,120960977617055),(589,124808731189362),(590,8523229028602338467990),(591,134155586650226),(592,134154512908402),(598,491575),(600,1139534415481421978),(601,103366643867802),(604,1080966175620202557),(605,76473265944736565080514675),(609,8043708259925788049435),(610,15089999657227107237922),(617,1053962723153895575),(624,15168397426),(625,16443408573),(627,828762948495392865),(635,1751936541212622854),(636,63779392602162),(637,14315123789751604543522),(639,1040455772025577647),(640,15089887040847405711394),(642,3449143),(644,3514655),(647,21475287081),(649,12765664862997775466522),(650,409872651033993247),(654,1085494518957400233),(656,14499591230488700059682),(659,1769969634775760962),(664,391858252256043039),(665,1269791),(666,1532074),(668,102266795671609),(669,11806925115755695177784),(671,3547439),(672,3186995),(675,3187015),(676,2892087),(678,11843201539279130247199),(679,1540278906819698713),(680,131953610063929),(681,16107962574),(682,9298140911124588765262),(684,11437499272096421175334),(685,450396249775161375),(686,14942313108601580388418),(690,138554908549309),(692,3547457),(694,157235464626202),(695,253978),(696,491576),(698,1824012830304206914),(699,1837523629186318402),(702,12618009843415447429145),(703,1585335794821455960),(705,3514703),(708,15772115119),(712,3514711),(714,138554572243041),(715,1080990369439998064),(716,104576695564619044209549341),(718,7933045805483725889684),(719,4612167953620597465117),(720,307039356319764441765379588124),(721,138550948626493),(722,1237023),(727,1589839395187032124),(728,175925820325917),(730,259998541189180248672323338274),(731,58830449360938),(734,9298262518767942295737),(735,102815746965618),(737,100616052662426),(738,8855419042361449373723),(739,189),(741,14463940771027371212888),(742,986391134678106271),(744,72542264476330953554747414),(745,3416427),(746,15033876576),(747,3481963),(748,7181131823),(749,1099007517198532722),(750,846820506821127387566534443087),(751,1765472633627656232),(755,3209985700644520189978),(756,4612203964823887077398),(757,1035946125620854898),(758,14430150809),(759,8855491099955487432747),(760,6107389983),(761,15168135282),(762,3449203),(768,1288079525166702614),(769,1040432681274695833),(770,1008894837888606360),(772,1085494518957334697),(773,113262180704314),(775,103366643630194),(776,157236001693727),(777,8855473096552094556231),(778,8634112177563386011744),(779,1288077327485624345),(780,8080367511959618904086),(781,927843785403801658),(782,68725987041368),(783,8080646800015688802418),(784,124259109585010),(785,138550948626488),(786,123159128227894),(787,9298167939323516395550),(788,5838921759),(789,711652309981650974),(790,70730646661362233630933022),(795,1062978719843836079),(802,12215107614),(804,131953878859888),(805,1080992568865276009),(816,1085496714558021798),(827,123159866613912),(835,842273746773524594),(837,131956429209654),(842,12215058489),(851,1058448728716075162),(853,131953609941046),(854,123323420671525002857349186),(855,6510313559),(856,977399330801049742),(857,12215115830),(858,1540347076943732806),(860,86871619608606),(861,123705662242846),(863,108203104115611853010952271),(867,1950190587563335711),(879,1058473471284658290),(887,101167351980146),(900,986407080079966322),(904,129208119681138),(905,8634112156672665083962),(908,8634112154473641828406),(913,124257364795506),(915,1013430875927609497),(932,118761685704818),(939,120410080764018),(940,138553498271803),(945,138553499009120),(948,708174246064032567532456902743),(953,1135031363327901810),(954,4612095878432829988886),(955,100616455315570),(956,9298176929482153582706),(958,129207314800791),(959,3383583),(961,76170997447705630625464474),(963,8264979067335235330075),(964,1035951067181686880),(965,1035951069798907993),(968,13825916982),(969,1135039055345377392),(970,3547192),(973,3449209),(974,6980042808),(975,176479401738296),(977,842274297670320242),(979,986407080079573106),(983,1058472919582457970),(985,118209849516146),(986,990912328974811250),(988,842273747041992818),(990,846779546565034098),(992,3088695),(994,1135030261601239129),(995,1035948325248549047),(1001,7785349176),(1002,12550840477),(1003,3481959),(1005,4243215057748501389391),(1006,131953878376506),(1007,127008023109834),(1013,3547423),(1015,25233760344),(1016,131956025860186),(1018,8855419025868775497821),(1020,139103254822970),(1021,166033436925999),(1022,968374535870169230),(1023,481935191867514911),(1026,20268277807),(1027,139100771688618),(1032,175930249535544),(1035,309515236545922655807124865058),(1040,1044962122311065775),(1046,3514721),(1050,481935743771099215),(1052,3416379),(1060,1139531116141191322),(1061,120410080772283),(1062,1040455773099507878),(1063,3481903),(1065,828762947488817305),(1066,87971601793177),(1067,1080966171660509242),(1074,3383607),(1076,63777580482616),(1079,3449175),(1080,113261912113209),(1081,3383639),(1084,101716571013289),(1086,2621481),(1087,1040432131183337622),(1088,1008923976489705526),(1091,123157516910649),(1092,1747451636638908482),(1095,123707608785049),(1100,123159128260666),(1102,932341340804694166),(1103,932346290217803935),(1112,1085494517078286505),(1118,1040432130981970062),(1123,21475860533),(1124,1612350795918393382),(1126,1139539913509036205),(1129,138554908549300),(1131,8265123215508995563547),(1133,1288114711418036255),(1138,1135030266030686301),(1147,968361341596418201),(1149,9298140900131283918875),(1150,563013731270230072),(1158,102816753819802),(1162,1044962121573064870),(1167,3416435),(1168,1134993975368638494),(1169,21475860509),(1172,828762947891413043),(1174,1666400589322010674),(1175,8855139785649448001595),(1177,1053944579131490446),(1178,21475860539),(1180,30790016974870),(1181,1008893738108059706),(1184,1040432681274695830),(1185,1013397337601654926),(1191,1080983771161567322),(1194,1058448729051619482),(1199,986391685037899935),(1203,1693422187086413880),(1204,1040455773166624934),(1206,120410953302203),(1210,120960977617083),(1216,127007486189710),(1218,8670987648019868377263),(1220,1058470170803527855),(1224,129207314800782),(1225,1139531116342124698),(1229,1058466323049865370),(1232,129207382008015),(1234,1080990919330291919),(1238,972895730905194646),(1242,3449191),(1251,1085496717980590253),(1252,202317723697255),(1257,12416557208),(1266,100616052662429),(1280,1040450275608486038),(1281,120408805474463),(1284,9298240006267967611082),(1291,100615380738099),(1293,129207314800838),(1296,120410617782426),(1302,828762948696850455),(1303,563003285842837578),(1307,986391685037965471),(1312,1040449725517127830),(1317,9298240006267967594703),(1318,1612350795918622790),(1335,14497276083),(1338,118761685827735),(1341,14497276102),(1350,3547447),(1351,972895730301067417),(1357,102816485294234),(1361,1008923976758140986),(1362,1135030265761988697),(1364,1666400589322141778),(1365,127008761258150),(1368,138554908508349),(1377,708174244883314844923282972703),(1378,128657021952174),(1381,1058449279075868826),(1383,120960977158219),(1390,1085496717980852429),(1391,67706635011892872198930580),(1395,2891832),(1403,1044962122311327951),(1409,129207314800733),(1411,127008090284239),(1413,127007486197961),(1414,1058472920723677391),(1415,1044962122311000233),(1417,8634116677871190270156),(1422,8670987648019868508330),(1429,139098825031710),(1445,120410617364555),(1446,118209849516210),(1447,1040432681274720431),(1448,1080987070233444441),(1450,8523364137141049614495),(1452,8375664084311025746090),(1453,1139513522210095258),(1463,9298240006267967332527),(1466,118210050850999),(1475,116010759012502),(1484,127005942538415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2504811 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c23e848909b5 0xe041d583ad0ede 0x2cc55541db8dda 0x213c41c81db01ca) (w 0xd8c1ab85b70c1a 0x288400085ef065a 0x1d9c1bf827f06f6 0x266c0dc811f07f2)) (q (w 0xea42cb40b3849e 0xae449941db8c92 0x2cc0f0c4ff01fe 0xdfc1bd81b903b6) (w 0x47c127899b07f2 0x814497876e8167 0xdec0da89810446 0x1dba0dac6ed049e))) (q (q (w 0x110422a84d509d6 0x13e41be84a704fe 0x175c0da82d10352 0x17bc1d283630426) (w 0x1bb40be824f0ece 0x266a0d4c001023e 0x93c0d489a1030a 0x61608f86ed02fa)) (q (w 0x247c05582f70f25 0xdb432485090bae 0xfac1b0836306ae 0x19920d4c7610d0a) (w 0xa4450483b30872 0xfdc0d487671342 0x47c43f838f0202 0x2274342803105a2)))) (q (q (q (w 0x1b52080c02b049e 0x227434281010c52 0xbb4394802b049e 0x6c4c88ac48203) (w 0x171c51b401b8202 0x93200dc0310036 0x6c0808001030a 0x65e0cb8000830b)) (q (w 0x1b540e684191435 0x65c1e4818507ee 0x1bb408080310056 0x9a200dc11f0036) (w 0x6c4cd80010bde 0x7044994101849e 0x266c44e8019007a 0x5f4080824f0036))) (q (q (w 0x92a080c11f0dda 0x17a20c2c101007a 0x190c0ea8197807e 0x47c0c28033006e) (w 0x8c08086850dda 0x93c00d89930ede 0x199421c86ec8047 0x8e08086850046)) (q (w 0x8c36a801b0165 0x2ce027825e8047 0x83410985510ae1 0x93c00d899b0372) (w 0x83200dc0210046 0x40a010c24f0236 0x8a40858211023a 0x8e0ab801b049e))))) (q (q (q (q (w 0xdc11c824912e9 0x8c39486170c86 0xffc01e80330362 0xcb42d480210d0a) (w 0x6c38b83610a12 0x55c0ad4023849e 0xd8c42784008203 0x1a9c14a40238046)) (q (w 0x93c00d80230002 0x414e86848047 0x1b52081c24f0d4e 0x1ca408181b90526) (w 0x40e127802305da 0x8f43098247076d 0x47c00f8157071e 0x6c176872905a2))) (q (q (w 0x41c015824f0176 0x40c2e681470046 0x105a010c11b0042 0x28427882370356) (w 0xdc06483a90066 0x46c010824f0c92 0xdf2011c041009a 0x28404f8151002e)) (q (w 0x5e01b80c90752 0xb4c019c4f10edd 0x84376824f002e 0x15440cb876e802f) (w 0x5c32186d509e2 0x8c36a817d0092 0x1a1408f80210dda 0x18a439440178e52)))) (q (q (q (w 0x1b1c00040238d0a 0x27c43f823a813f 0x8c36a804d06a2 0x1a1400b87470082) (w 0xd643b740178236 0x93c3248993169a 0x157c00b82ed0236 0x8e01086ed065a)) (q (w 0x1424342840f0c85 0x2b0a020c6d506c2 0x8c020859d006e 0x1c5c12783610a12) (w 0x46c34280210036 0x2ea00bc01705da 0x12c00d8023817a 0x1922020c24f002e))) (q (q (w 0x3142a9409f8042 0x6c501809f0143 0xf42e840bd802e 0x6c12780a10176) (w 0x8437680bd0082 0x5e04f8017023e 0x86025889d0045 0x99c0e882250679)) (q (w 0x16a412182410a1e 0xc3a9869f0abe 0x19943a387f5065a 0x5c42a80c3018e) (w 0x12e2011c7290daa 0x30c120801f043a 0x10400f80b88083 0x84025832d0abe)))))) (q (q (q (q (q (w 0x12c500824c803f 0x1fd2020c6d50002 0x159c416826711ee 0xd4c3a385510486) (w 0x8400f80410676 0x12e200fc0170046 0xcec032832716ea 0x8ea010c0170fea)) (q (w 0x863a380211402 0xc9c10984b30971 0x5c3a387f516a2 0x6b42e1804b0042) (w 0xab42a9801f055a 0x204324401f803e 0x1dda00fc01f011a 0x1640bb402181fe))) (q (q (w 0x16c450b83a28047 0x7d433284b900ee 0x2020c32d0abe 0x104040889d02ba) (w 0x12e00b873906a2 0x16c202cc35f0ac1 0x52436a407783aa 0x7c321804b013f)) (q (w 0x7c23386428097 0x1b5405cc32d0abe 0x2794050804b00ae 0x1ce2025c0b90daa) (w 0x5c02580570082 0xcb42af80768083 0x12c332801f0c86 0x15c2020c0410daa)))) (q (q (q (w 0x84c00f864303ca 0x104376808d041a 0x12c0c7809e8097 0x104376801f0c86) (w 0xbbc1a98334803f 0x1fa020c729009e 0x1a14043860f0426 0x86c053404b803e)) (q (w 0x12402586ed0b8a 0x154400b801f0d0a 0x12e278876f036e 0x1f54307814f0941) (w 0xc943768175010e 0x1a1400b87390856 0x1dbc0db8551003e 0x104177849509e2))) (q (q (w 0x7c342804b0e52 0x1ecc2de84a08083 0x12e0c982ef0e92 0x1fac3b4407789e2) (w 0xbc2a7805f0b26 0x129c15884a105a2 0x1dc39483450fa6 0x1a1400b864303ca)) (q (w 0x10436a8193003e 0x20441c0805880ef 0x1bb42e282370436 0x12840af802f00be) (w 0x7c34280170e72 0x1dbc02680370326 0x13c403b80410daa 0x10436a8853039e))))) (q (q (q (q (w 0x234c034405980ee 0x1640f4804d006e 0x10436a885309e2 0x79407e403780ee) (w 0x7c34285c50c86 0x10601b80c9002e 0x1ef43dc838f026d 0x190a020c041010e)) (q (w 0x10e36a84950086 0x1a1401b80c90082 0xb743424037803e 0x1bb400b8739003e) (w 0x1d4c34f855a8083 0x1a14020838f0002 0x2020c003003e 0xca02cc0030ab6))) (q (q (w 0x154426540418082 0x21cc2fe84f10f26 0xd4c39482d9078e 0x1a1400b87390676) (w 0xdc02086d5003e 0x1a142a882da806f 0x1b540248041003e 0x17e00f86850082)) (q (w 0xdc02f81d90e51 0x10402140378192 0xde00f8685006e 0x199439c83690d09) (w 0x7e00f8017006e 0x99c2bf819d0321 0x1dfc3cd85a90996 0xde05485e70a32)))) (q (q (q (w 0x1682020c0030ab9 0xc12840438006 0x1a6001857480bf 0x15da03bc0031111) (w 0xc29340878006 0x28600184f6813f 0x1a054c0030b69 0xc23040078006)) (q (w 0x2f600181a08173 0x1ab2062c00303a5 0xc2ad40c78006 0x40e001829681fb) (w 0x4a2083c003102d 0x5d40de40038006 0x46e00f85528217 0x46c15780350575))) (q (q (w 0x1f4c0f689388237 0x4a6046860e823f 0x49209bc8cd03d5 0xec0364147811a) (w 0x1b9434780fc80db 0x9040fd81008293 0x15a429f814f8156 0x5461b083510a12)) (q (w 0xefa0adc7fb0001 0xaac11f415f8b46 0x1b4c09386ea830b 0xbac1bd41978ed6) (w 0x6861098570833b 0x75c265848b0379 0x6ae47d80aa8353 0xf4c11381e309f5))))))) (q (q (q (q (q (q (w 0xcb42af88c7077e 0x13ea0dcc0a1036b 0x1d4c37682150142 0x1c405540a18d3e) (w 0x70613183fc837b 0x1da0e6c49d1281 0x2e6400040778a8e 0x74e154894e83a3)) (q (w 0x6960d781a50941 0x5120d7c9330001 0x45e0b5816d022e 0xce20a2c33b160d) (w 0x12820b6c3370d62 0x173c216410b8216 0x5bc000406980d2 0x4be097800083ab))) (q (q (w 0x62a092c1250001 0xc62070c0e1045e 0x1e6c282886f0352 0x766573857e8353) (w 0x1b2a0edc9890001 0x1e1c39741e98c52 0x13343e0855883d7 0x31436541ed884a)) (q (w 0x15fc3518002818b 0x5bc08240038682 0x5be0f4867a820b 0x5620aac1550e79) (w 0xd22067c0d1019e 0x45c4a040d185b2 0x7a62f8872e822f 0x2f201bc1d7006d)))) (q (q (q (w 0xaea0ffc6d10d9a 0x1240574205859e 0x8862d7812c843b 0x45a112c0490f21) (w 0x16c208bc0ff039a 0x73c31141e583ca 0x15bc16281ea8453 0x8e629c83d2846f)) (q (w 0xfcc0bb80290ee5 0x2e6427f8aab04e6 0xf4a0bbc3f301fe 0xf417f423d88ea) (w 0x8de2798236847f 0x802123c01d022d 0x145c41c87750212 0x1f410d823f0c02))) (q (q (w 0x294261856e8213 0x2a8c30e4201846e 0x6640a28014847f 0x1bc43718003070e) (w 0xd8441685f10dca 0xe27984ef0402 0x51629c83290de1 0x1daa100c4f30e95)) (q (w 0xb7438d424985ba 0x8de27782370dba 0x394136842f0dbd 0xfcc56e81930c42) (w 0x93627986e28497 0x93e00182cd046d 0x13cc3718aa30afd 0x73c128c7950b66))))) (q (q (q (q (w 0x93c02c86f11732 0x97e27786e50d1e 0x64404f80d70bbd 0x13341338383070a) (w 0x1d6c552874b0996 0x1e542d9860709e6 0x102c5cc81cf0212 0x1ffc124409f88f6)) (q (w 0x97c127809f0002 0xc27782370496 0x93419d81d8813f 0x290206bc6f10a72) (w 0x9fc28a82d1009e 0x2c1c58987df0cee 0x2c1c20180d709e6 0x27c11b84ef0006))) (q (q (w 0x1bc429c8250809f 0x1b6206bc09f09de 0x1d6c552874b006e 0x42618a86ca806f) (w 0x4240eb80490ee9 0x13bc279807d006e 0x13c06b809f002a 0x13bc0aa40038006)) (q (w 0x3a40f640038006 0x2c1c4b48af70676 0x13e03f8014806f 0x1c6a04fc03d10fd) (w 0x13c438d40d781e6 0xcec5838aa28213 0x40e78b988323 0x1b9407e81d987a6)))) (q (q (q (w 0x2c1c00a41ed8d1e 0x1cf211bc33b0682 0x15a4120821b09e2 0x544000424986a2) (w 0x9362f881ec8497 0x1cba001c0030fe2 0x93437080030492 0x68c2f882390007)) (q (w 0x13443f40038006 0x2942d282468347 0x5a2052c8990496 0x2264052816981e6) (w 0x2de05b824789de 0x91c00bc0170005 0x7c41e942498586 0x413781f181fe))) (q (q (w 0x924387869301fa 0x9360b180008493 0xb4424983e901fa 0x7e43a5865b1326) (w 0x15bc10d821900e2 0x157c39f86990482 0xd5c48f80c5065a 0x2dc12486990e7e)) (q (w 0x16205bc003048e 0x8e434786e502ee 0x1b8c42b80b709de 0x7e40bb824a83f3) (w 0x2620bbc0b709de 0xe8400a8177044a 0x5a0bbc0b70006 0x16200bc1770586)))))) (q (q (q (q (q (w 0x31439f8699000a 0x5c34c873f02ee 0x2a002c0b703f2 0x4b4168829f00ee) (w 0x12bc439882d0bb6 0x21a42af8567094e 0xd0410d840b1022 0x2c22d88708017)) (q (w 0x13bc1d0871b002a 0x154c36e870f0006 0x1605b80050e1a 0x21fc5c3802d1335) (w 0x522005c77d01fe 0x2c00bc00102a2 0x236a016c003000a 0x1240d483d70a32))) (q (q (w 0x6443608b0d002a 0x4644d040598522 0x75c03885e680ef 0x168c36c82b302fa) (w 0xb7c36c41198436 0x4640a4c34107a2 0x2c3403b80151606 0xa44585802d00b2)) (q (w 0x17a202cc0050006 0x1dc00a874b0092 0x1b8c3658887161a 0x141488b0b00b2) (w 0x6a2016c02d0006 0xb422140598092 0x1bc2002c003000a 0xea41d385a3073a)))) (q (q (q (w 0x3cc084402d8702 0x3fc5c3837a80ef 0x15bc000803d00e2 0x1a3c01680fd0132) (w 0xb600180050dca 0xb601681f10495 0x13c40b441098472 0xb601680050212)) (q (w 0x124084c1d70841 0xfcc0e380028233 0x14e416d4177805a 0x193c03980ae83e3) (w 0x5ca0fcc5a3095a 0x13c40f881f90212 0xfcc1908015044a 0x14001802d02ee))) (q (q (w 0x26845858310805b 0xc002802d0522 0xb61978b86800b 0x426443804907c9) (w 0xb040438347018d 0x131c0f18068818f 0x1bc425483290722 0x6440cc829f09de)) (q (w 0x11ec20586e50dc6 0xde2034c32d0bfa 0x78413080710d6a 0xd842c884ff0ade) (w 0x4b41c0824b02ef 0x1a419685a90682 0xfe405b8011002a 0x172a0c8c003000a))))) (q (q (q (q (w 0xa8c06c85210082 0xe7410f84d903c6 0x86c2548811118e 0x1a6439f84ef0e96) (w 0x4400a81910e8a 0x11ec001840b00d2 0x18342fe83510ad2 0x1a600280b7065a)) (q (w 0x2c1c04a81d7006d 0xd0402c8132806f 0xd5423d840b025a 0x5419685fd0b52) (w 0x1b2a04ac3f9006e 0xdc00a80950212 0x141fc80690472 0x5440f64037816e))) (q (q (w 0xdc034c1630002 0x1aaa04ac00507f2 0x1661aa834100b2 0x1b2c443817d05f1) (w 0x141404a823900b2 0xdc4d2801506aa 0xde05b800507f2 0xbc40c981a3033d)) (q (w 0x3d202ccb990276 0x194437885a30732 0x2de2778758812b 0xdec30c849b013d) (w 0x6642b7838100e2 0xecc56785b6813f 0x1cc120865b03f6 0xcb42b7855f00e2)))) (q (q (q (w 0x4263a2816307d2 0x1b8c34c873f0189 0x252052c0a50492 0x6641c084ef05e6) (w 0x25600880150682 0x31605780710c31 0x4ce0e78b990495 0x16c440882fd0085)) (q (w 0xa7c3f781330fa6 0xcb40cc855f0bfa 0x5404a834106ba 0x1b8a04ac0030022) (w 0x29404a80b7816e 0x27c0bb4095806e 0x1f7412581990702 0x1400880150682))) (q (q (w 0x25401b80a50006 0x1d2c084815a8023 0x157c29f82410436 0x1d14371832d06a2) (w 0xc00280950022 0x290401e811e8023 0x9e4175833b03ae 0x1241524095960e)) (q (w 0x25400a8341018a 0x294001803709de 0x46400a409f8022 0x129c0854095812a) (w 0xcec52084cb007a 0x1e6c0278b0705d6 0x49c2af856310ca 0x221c277874b0436)))))))) (q (q (q (q (q (q (q (w 0x29404f86e30d96 0x13e00180370022 0x3a41338549037d 0x9ec0ce89150702) (w 0x75c520803d0072 0x2c1c13c82eb0676 0x4402786aa8073 0x1241a080c4809f)) (q (w 0x29401c8015009e 0xe600180370022 0xe437180950d95 0xc01b8011014a) (w 0x1a201bc4f30023 0xe6002803707f2 0x42027c79f0489 0x168c120406989e2))) (q (q (w 0x256196855f0752 0x1c41bd849b01d9 0x25400b856f02c6 0xe4008806909e6) (w 0xc3c36c40178006 0xa6201cc5a30462 0x8cc0cb8039056a 0xdc196855f00d2)) (q (w 0x1600b8011000a 0x1e9a01bc0170471 0x5401e849506a6 0x5cc0eb81190842) (w 0x14034803702be 0xe00b80110006 0x196a002c2190405 0x2ac038807303fa)))) (q (q (q (w 0x18c15a83728023 0x5e3fc81e90006 0x28201bc4ef0fb9 0x114077856d00f2) (w 0x8c42108559042e 0x1d8403186d50aa2 0x1424196855f0e2e 0xc1aa850506c2)) (q (w 0xe403182c88073 0xde001803709de 0x5c01b82cf0035 0x9fc0e0401b89de) (w 0x1cc32d83b306fa 0x1f1c00a80ab00e2 0xd8428486e30e86 0x6c00b85d50e1a))) (q (q (w 0xecc4d040378006 0x114c08e80050cb6 0x6c37180370522 0x1600b800307ee) (w 0x13bc10280030475 0x1d1400886e28037 0x174c00b801b0c2a 0xd541ab85090bea)) (q (w 0x16001800506c2 0xe1c30e83470171 0x14e41c984c48023 0x12a406380630d82) (w 0x1a3c37886e90dba 0xcb42fe85a90dca 0x35a00bc003000a 0x1d8c0028017058a))))) (q (q (q (q (w 0x18340084017800a 0x10a40834011865a 0x115411884c90736 0x18c22686c10a72) (w 0x12a400886e10522 0x1b9434786f10dd2 0x17f42af843707ee 0x14240d5401b865a)) (q (w 0x18c0b4403786c2 0x1d8c001801b0073 0x5e00b847b000a 0x17f41a381030991) (w 0x12a419683770bca 0x1bb437886e9084e 0x292c01b401b8d1e 0xfdc3b782c30e36))) (q (q (w 0x5c001801b01e6 0x5e0028763000a 0x2a200dc5410369 0x132411383470536) (w 0x6dc0eb8231028a 0x231c247801b01a6 0x15a42fe85f50ba6 0x12a4196835506ae)) (q (w 0x1bc4374871306a2 0xe4372868f0dd6 0x1d8c0018005002e 0x5e2798005800a) (w 0x78c4e481430105 0x179400dc3d303be 0x13c40024037865a 0x1d6c01b8764800b)))) (q (q (q (w 0xefc21b876f0d46 0xe600b80050006 0x148429680e301ed 0xd4429f81d703c6) (w 0x85400686a30eb6 0xc241e986f1042e 0x1d943b583eb149a 0xefc3b78355136a)) (q (w 0x5c00180050072 0x24b40748928800b 0xcd413082d11192 0x10400a8055151e) (w 0x78c22e845f01b2 0x231c0e7853908ea 0x26d42fa84c9069a 0x109c19d855f0bfa))) (q (q (w 0x1bb41bb832d06aa 0x12a4372868f0dd2 0x14001801701e6 0xad403183bc800b) (w 0x5e00d83be801b 0x23ec00684f103d5 0xb5430d400d8006 0xcec55187090272)) (q (w 0x1bc437283d9017a 0x1ba427786ed0376 0x6e00280030de2 0xe625889930cb5) (w 0xe040cc80b30f89 0xf64175819d1442 0x12403186d88083 0x10400a8aa50c32)))))) (q (q (q (q (q (w 0x13bc100807107b2 0x1060018005001a 0xb0c19d861f0ca9 0x88c1c086650332) (w 0x116175819d1326 0x427381ff0aa1 0xbf43e981cf029e 0xa7c01e80490086)) (q (w 0xd0409687ef0c32 0x1cc1ae8045002a 0xcb42fe85a90abe 0xd4429f83610a12) (w 0x1400680710036 0xbc2021c0410006 0x1c40398039000a 0x34038801b0086))) (q (q (w 0xa2c39380e48073 0x191c06481c10e36 0xb9413f80150a9e 0xdec1be819d05a2) (w 0x19a42ca874b0752 0x164402080390eca 0x3400d807306c2 0x15bc03880050006)) (q (w 0x18c02581ea801b 0x14006856f09a2 0xad41de401b8006 0x6c1b085090156) (w 0x2b402381b88037 0x1b941b08509002a 0xe6370807b0d1e 0x6c01c807d02a9)))) (q (q (q (w 0x1424055800d09a2 0xea4311401b86c2 0x18c02a86e308ea 0x1a01cc19d050e) (w 0x26400980471246 0xcb42af835d0382 0x10cc1fa81c6800f 0xe400a80070dba)) (q (w 0x6c00684d100e2 0xc374868f000a 0x3cc1b085090156 0x16941434007801a) (w 0x4e03880050036 0x141411381790301 0x1241aa85711272 0x140068013002a))) (q (q (w 0xc374868f0dca 0x4e00385390d82 0xec43284039815e 0x1b8c14783cd0f6a) (w 0x18c419d83530222 0xe401e803f0f4e 0x14001832107ea 0x14e4360801b001a)) (q (w 0x87400a4003800e 0x1c36080130006 0x39a001c00d01e6 0x26b40724005834a) (w 0x15fc4a740078222 0x44453a8006801b 0x42003c0e504d6 0x3405840118952))))) (q (q (q (q (w 0x3609685550682 0x1e2a009c5550259 0x1cf200dc33b160e 0x16da01cc647073e) (w 0x17d424982d11696 0x177431a403f86aa 0x6c18140418afa 0x1a240bf89c88037)) (q (w 0x3e400040438d02 0x11e09a8000808b 0x2025c1670001 0x5c4000405582d6) (w 0x1ce07f800080d3 0x203cc1650001 0x3ec00040198032 0x1f60b0800080f7))) (q (q (w 0x2041c8b10001 0x2614000409590f2 0x2864e38000813f 0x2052c89d0001) (w 0x22f400040a9913e 0x2be0c38000815b 0x2058c8210001 0x2d6400040b396aa)) (q (w 0x2f630480008173 0x2062c1dd0001 0x62c00040c992aa 0x366098800081af) (w 0x2071c41f0001 0x1a9c00040ed9596 0x3de09b800081df 0x207cc87f0001)))) (q (q (q (w 0x18dc00040fb871e 0x40e587800081ff 0x2083cb4f0001 0x180c00041098306) (w 0x44619980008217 0x208cc1470001 0x121c000411f8296 0x4c621e8000824f)) (q (w 0x2099cb6f0001 0x162400041358f06 0x4ee0a68000826f 0x20a1c6610001) (w 0xec0004105820a 0x1b603680008077 0x20a2c4570001 0x224000400f801e))) (q (q (w 0x38607080008113 0x202dc15700b5 0x8400040db81b6 0x51e0e680008043) (w 0x20a5c2f50001 0x2c0004117822e 0x602c80008017 0x1a2202cc21900d5)) (q (w 0x2c743d7414d926a 0x213401580c100f2 0x138407381450012 0x28405e80230e22) (w 0x1384012400987e6 0x261f9800909ea 0x292011c2d90a61 0xc4904025811e))))))) (q (q (q (q (q (q (w 0x28600c81ae811f 0xad433780630cf5 0x1642b840c18006 0x8ec0e786e30102) (w 0x1acc02b80a50152 0x1a2a02cc2b50182 0xad435940c1856a 0x73c08586b8828b)) (q (w 0xad433783d30217 0x45a0a7c0590006 0x640a2811780ae 0x9202cc059029e) (w 0x15c05f402580ae 0xad40018306817f 0x15a4278814c829f 0x164001867106a2))) (q (q (w 0xcfc0f2806a829b 0x18e40f2865882a3 0x5415e827f0a26 0xd842b481e702a2) (w 0x1c41cb802506a2 0x15c4a1823d014a 0x53c0a6801900b2 0x274c089800482a3)) (q (w 0x5440548777005e 0x6402b80a51286 0x1602c814f029a 0xafa02cc019017d) (w 0x6408b40bf84ee 0x45e031814e8227 0x53600280030512 0x18120a8c4ef0009)))) (q (q (q (w 0x39405280590bda 0x6402b816d04d6 0x1b8411f86f080b3 0x34432d40e58dc6) (w 0x204031874b0e5e 0x39400a8057014a 0x53c0a8814d0296 0x14c1ad833481a3)) (q (w 0x2a4135802f04b2 0x64068816d00b2 0x53c0a68057014a 0x8a2029c00509e6) (w 0x2fc3fe80a90102 0x53c0a88053004a 0x2fa029c14d0032 0x11406c405988d2))) (q (q (w 0x2a40178777034a 0xbe00c8057014a 0x14017802500b1 0x53c029814d0032) (w 0x2e0a7800b00a7 0x86c47e84f30c4d 0x23c005810b0d12 0x1427780030ce2)) (q (w 0x53c089814f00a6 0x73c027400b80a6 0x1a2404781d10436 0x2c4212800509de) (w 0x14c0a7800b07f2 0x6bc00c80030ce2 0x53c02980730016 0xbe01780a28017))))) (q (q (q (q (w 0x134315857f0511 0x1a2433c819301f2 0x20442b3882d09de 0x7440e786710d12) (w 0x13bc00082cd002a 0x140058003005e 0xbc0508053029e 0x14c00580730006)) (q (w 0xefa000c14f000a 0x19f434080f3006e 0xc34286710cd6 0x2e0798016800b) (w 0x5e1a8805702b9 0x421b814f000a 0x1b042ec86d2800b 0xbe0028001056a))) (q (q (w 0x19c401bc5d90d05 0x13600280010006 0x1bac3b3800b0ebd 0x33c19685e50e9e) (w 0x562005c3510a7e 0x572027c3d301aa 0x14fc3fd823d00a2 0xbc005804d06a2)) (q (w 0x37a002c001000a 0xcb42af8671126a 0x514002c003000a 0x5e00b80008017) (w 0x4fa002c0050016 0x123c260847f0542 0x7dc2dd85e107da 0x14fc2fa81010a02)))) (q (q (q (w 0x85c0f1855f0bca 0xcb41a88355042a 0x2cac005c3bf07a6 0x19ac33e84370146) (w 0x1433880010816 0x2c0c33c402f8006 0x1a2410d861d07a2 0x28c33d8237005e)) (q (w 0xbe00180050ce2 0x10dc051800b0d75 0x102c338866b0cfa 0xbc0018001000a) (w 0xc0008671006e 0x1615a86b30003 0x12005c0c313c9 0x154c000c001002e))) (q (q (w 0x5e00087c6800b 0x1da017c00103dd 0xb1c002802f0002 0x1401780f30066) (w 0x433a810d000b 0x13bc00240038006 0x415a8624805f 0xcc005815e8067)) (q (w 0x86c254831a806f 0x18c371874b0c76 0x5e01b8033002e 0x1b8c3a583b50c75) (w 0x157c2d483cf009b 0x5c19680538002 0x5e001802f006e 0x195201bc0010c15)))))) (q (q (q (q (q (w 0x1940f9405984b6 0x1474223848480cb 0x39c08880c50862 0x140a18057028e) (w 0x11ba02bc0730006 0xb419a814700ca 0x108c08f805d0166 0x1cc02b83f90a3a)) (q (w 0x5c00180010066 0x402d4017800a 0xc0198017005b 0xdc1628058802f) (w 0x1405b80170002 0x132000c00509e6 0x157c04281ad00c6 0xb40014017865a))) (q (q (w 0xc00b814e805b 0xbc0af4017805e 0x2c0294017802e 0x5c00284ef065a) (w 0x25a005c14f0006 0x73c1d1863b02ea 0x14ec189821903ca 0x45c371800b0cb6)) (q (w 0xc0a7832d0abe 0x2e00284f3002e 0xb400581d90065 0x4377400b8066) (w 0x168c2b881cf0006 0xcc00284ef0016 0x7d4000c00509e6 0x414887568007)))) (q (q (q (w 0x414881db07ee 0x29ea005c553000b 0x12ec1c081990676 0x1a542b88213041a) (w 0x212409c82d5000e 0xe0409640078002 0x54000803112ea 0x1c2e38001041a)) (q (w 0xcb42d4884901e2 0x75c4b340078002 0x17f4369876b0c96 0x26c3444017865a) (w 0xbe0c48000805b 0x2019c22d0001 0x11c00040378456 0x1360ca8000808f))) (q (q (w 0x2029c0930001 0x82400040578122 0x16e046800080b3 0x202ec20b0001) (w 0x8340004065841e 0x206108800080ef 0x2042c00301a5 0x63c000408d825e)) (q (w 0x2461038000811f 0x2049c22f0001 0x1a1c0004097911e 0x28e4ba80008143) (w 0x2054c5bf0001 0xc49d40b192be 0x27e04f80008007 0x2059c90d0001))))) (q (q (q (q (w 0xf0c00040b78ef2 0x30e3d18000817f 0x2062c84b0001 0x2e400040cf96b6) (w 0x3463ea80008173 0x205ac0b50001 0x32400040d38966 0x35606b80008193)) (q (w 0x206bc0ed0001 0x3dc00040d981de 0x396269800081bf 0x2076c0fb0001) (w 0x1ef400040ef81fe 0x3ce1f7800081e3 0x201ac0350001 0x201c00040f78212))) (q (q (w 0x3ee140800081f3 0x207fc1190001 0x49c00041018396 0x42e09e80008213) (w 0x2086c1330001 0x1c8c0004113826a 0x46609b8000822f 0x208fc5f30001)) (q (w 0x14d400041278276 0x4ce54d8000825f 0x2082c1050001 0xec00041358c1e) (w 0x1b603680008077 0x2030c0610001 0x384000400f801e 0x4de4b6800081c3)))) (q (q (q (w 0x2092c1250001 0x4a4000411b8236 0x73c01581c48003 0x84c13f857106fe) (w 0x11cc03b85b701d2 0x14c3a287890c2a 0xabc01a823b011e 0xfa094c11d01da)) (q (w 0x1c7c13a817500b2 0x185423986bf01d2 0x1f5c3a28743023a 0x1c343c481c706c6) (w 0x2c1fa81290476 0x30408580c101da 0xfe2e380768017 0x1b62085c8870ae1))) (q (q (w 0xaaa094c7191552 0xcb42af82430156 0x2ae03883510fd6 0xe043574139807e) (w 0x5bc00a80310146 0x28c5108115002a 0x1640148031018a 0x49202cc1390122)) (q (w 0x160028053003a 0x39c51080e301b5 0x4cc04080310222 0x2c02c8053020a) (w 0x171c0694005800a 0x105a002c0050017 0xa54069821307ba 0x84c02e400f801e))))))))) (q (q (q (q (q (q (q (w 0x16029800480b3 0xad4368809b0db1 0x2461fb809e8103 0xa1204dc4ef0181) (w 0x3d4043856910fa 0xe1c1658351068e 0x19bc36486d90c3a 0x26c15a868d0d9a)) (q (w 0xa12043c5d5000a 0x8c41f580c708e2 0x1cc439a87370e7a 0x15a4364870b0d2e) (w 0x1f5c19685a906a2 0x73c516409b86c6 0x3a404783d30132 0x19ec1b187d70612))) (q (q (w 0x11641cd40998e8a 0x2142a1805f071a 0x231c1b6848f05ae 0x6dc277874b0952) (w 0xd542fa83510ad2 0x18543a2872f0e7e 0x18c3a1809901da 0x45c04380050232)) (q (w 0x16043811907ea 0x126405d809d0225 0x35c018802909ca 0x15c06f80d901de) (w 0x13bc02b80068053 0x1e00283f70052 0x1c02fc2b507b5 0x6a42d6400789de)))) (q (q (q (w 0xdec1c08341025a 0x29401e802b0d66 0x1401d8057002a 0xd041c58040810b) (w 0x17d42d48129078a 0xd5419682d110de 0x540038085052a 0xfdc01d802900ae)) (q (w 0x9fc11a4007800a 0x42c10980c50162 0xa400387430e8a 0x3fa003c00507ee) (w 0x2bc014c0910032 0x106002803b000e 0x1daa02fc4ef00bd 0xe2c01c40118022))) (q (q (w 0xa0c41a8a2f11ca 0x26c16c81290022 0x17c009800d08f6 0xcb42d4886f002a) (w 0xa41aa85f507f6 0xb64090400d8076 0x1d1438682630922 0x3436587430e5e)) (q (w 0x1041aa886f0bea 0xec0038029002a 0x16c0844007800a 0x47a006c007000a) (w 0x1e00683f5000e 0x1402b8025001d 0xc0c087400d800e 0xc052803d00a2))))) (q (q (q (q (w 0xd4031872f0e3e 0xdb2007c03b055e 0xb643ed8411097e 0xd8c08b83eb0fae) (w 0x98c39783f50e8a 0x322008c71f0e86 0x18c38680110006 0x1401d800d001e)) (q (w 0x171c09a4003800e 0x1e558849e800b 0x13c4006c4f30219 0x13c4001400f87ee) (w 0x1a0401686828023 0x7c04080168027 0xc0078011023a 0x192007c00309e6))) (q (q (w 0x1400780178b8e 0x19e40bf819a801f 0x7e34186890cea 0x1b240b980750c9d) (w 0x541b085090c22 0x1b642cc86c4804b 0x1b240b986d30c9e 0x4e00986848053)) (q (w 0x47400780110a66 0xb600184f3008e 0x1b4c36c830f0da9 0xb6016812e8073) (w 0x13c408d85330085 0xb4001832d0bca 0xc2798119001e 0xf601385ea805b)))) (q (q (q (w 0xb2003c00700b9 0x712007c00f00b6 0x9c0738045012a 0x34023805d0066) (w 0x23c064805d02a6 0xabc01a83f701de 0x36023800f0006 0x14c013c0c9001d)) (q (w 0x1f5c2b78264805b 0xfdc01e801506c6 0x34016809f07d2 0xc279802700e2) (w 0x2e005800e801b 0x4740088013037a 0x48c00683610a12 0x13cc005800d07ea))) (q (q (w 0x1641df40038006 0x248431640138006 0x9c299800a804f 0x34008801302ea) (w 0x64c31080068027 0xfd400780110026 0x2a001c003001a 0x2202001c00300b6)) (q (w 0x540e180cd0046 0xf8a003c3610b22 0xa52005c0b505e2 0x88c003400d85e2) (w 0x108c555864504c2 0x11c1fc89a509e2 0xbc073807b0062 0x1e001808d007e)))))) (q (q (q (q (q (w 0x1912007c31106f5 0x2694555800f004a 0x13d4018804707f2 0xbc073807b000e) (w 0x1e001803f011a 0x1e7443881d306c9 0x29bc21282610676 0x1ec42681030846)) (q (w 0xc4017829501ce 0x160c1fc808d0006 0x29ba007c04706c2 0xbe424a801506a6) (w 0x7c01481d71272 0x3c27a8031052a 0xd841a881e7151a 0xfc08e8175000e))) (q (q (w 0x5c01f804d008e 0x84c1188038800f 0x95c079400f80ca 0x4658381c9026e) (w 0xae403f82e90309 0x1532009c0550846 0xf3200bc23103ae 0x19ec15586890682)) (q (w 0x1ac00980e9002e 0xfe405e80e701a2 0x4e109808d008e 0x2204365839907a1) (w 0x120a00bc6d90c9e 0x5a00fc00300fa 0x2f407380d10026 0x84c046804707f2)))) (q (q (q (w 0x4400f84f3002a 0xc003804707f2 0x25a403c82be8023 0x235c053401384e2) (w 0x124472814903ae 0x3444728017030a 0x84c04680bd01ce 0x11c1fc8013002a)) (q (w 0x33c03b801109e6 0xfe400180bd01ce 0xbc0468007008e 0x1c00180bd01ce) (w 0x4602383f9011a 0x12456f83030825 0x5ec109806f002e 0x2f407381b1006e))) (q (q (w 0x54046804707f2 0xb4407282ed09e6 0x1c001829509de 0x39a008c0470022) (w 0x4e04680cf017a 0x2394256839d0db1 0x84c008803709e6 0x4c05e80e700ee)) (q (w 0xc003804707f2 0x167c3274011811a 0x1b4c36c86c50d92 0xbc07340138cde) (w 0xc00383f9017a 0x4bc0238011011a 0x2c1c2b284a08023 0x22c18c401f85de))))) (q (q (q (q (w 0x19c1f8801b01d6 0x32c25082b105a2 0x3840d981b111ca 0x47c04680e702f6) (w 0x88200dc0150426 0x1b6436486cb070e 0x2ac425082d10a62 0x36c242825908aa)) (q (w 0x10c4034808304c2 0x11c279840b0036 0x13bc00f80150426 0x189c0c2401b8016) (w 0x7c00a800b0036 0x13cc09a804d0426 0x1c001801109de 0x44023800d0017))) (q (q (w 0x6cc17784a0801b 0x39c00e80888037 0x23400380030036 0x4a00dc01100ee) (w 0x9742424013895a 0x20c1398253003b 0xdc073843100d2 0x84c006801b0026)) (q (w 0x1c00184ef00ee 0x134005808d008e 0x2ac00880a90022 0x11c0478126800f) (w 0xc003824d07f2 0x95427182b08017 0x2cc07380fb04e6 0xabc06180a101e2)))) (q (q (q (w 0x64c13a808d006a 0x4ac061400d80e6 0xc00380730016 0x4040d380be8017) (w 0xfe428e841d01ce 0x2c0398047011a 0x120a008c003000e 0x3dc0ea81070172)) (q (w 0x2c03980110096 0x32008c003000e 0x74405b81270262 0x2c27780110326) (w 0x12003c003000e 0x1c001808d00da 0xcb42af800e800b 0xec03080f90232))) (q (q (w 0x2a40018007000a 0xac0524005800a 0x3602d80068017 0x16003805b0009) (w 0x84c04984ad002d 0x192007c0f900ca 0x3c04b86950342 0x3401d8061011a)) (q (w 0x2007c0070006 0x641398253003a 0x22421880690106 0x2401d808d01ce) (w 0x1c001800f09de 0x16c0544001800a 0x600780070002 0x84c2b883c5110d))))))) (q (q (q (w 0x12840058361105a 0xdc279818d0366 0xec00a80dd01aa 0x1c00784ef0002) (w 0x6003805b000a 0x2b406480190281 0xec030808d001a 0xc0008073000e)) (q (w 0xc00380010042 0xd8c42788048003 0x19bc07e80008007 0x1615a86cd0d1a) (w 0x17408e80bf009d 0x23c00083bf0426 0x1600283510a7e 0xefc109800300c9))) (w 0x2805b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h60 h61 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2504811 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u73 Z645 73),Z1860,(R u128 Z2900 128),Z3975⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2148 98),Z3328,Z4093⟩,⟨(R Z1260 u9 9),Z2329,Z3684,(R Z1260 u9 9)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1510,(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z720,(R u40 (R u34 Z1917 34) 40),(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨Z1027,Z2185,Z3488,Z4116⟩,⟨(R u18 Z1303 18),Z2354,Z3745,(R u18 Z1303 18)⟩⟩,⟨⟨Z519,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 Z2013 40),(R u60 Z3086 60),Z4034⟩,⟨(R u18 Z1083 18),(R u60 Z2229 60),Z3553,Z4134⟩,⟨(R (R Z1367 u31 31) u59 59),Z2381,Z3787,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z604,Z1746,Z2776,Z3955⟩,⟨(R u82 Z910 82),Z2093,(R u128 Z3215 128),Z4055⟩,⟨Z1156,Z2278,Z3615,Z4154⟩,⟨(R u32 Z1411 32),(R u128 Z2473 128),Z3817,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1490,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u73 Z651 73),Z1875,Z2921,Z3980⟩,⟨Z970,(R u98 Z2158 98),Z3337,Z4103⟩,⟨(R u73 Z1267 73),Z2333,Z3699,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1516 32),(R u60 Z2656 60),Z3918⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1938 98),(R u60 Z2966 60),Z4020⟩,⟨Z1043,(R Z2196 u59 59),Z3495,Z4120⟩,⟨(R u82 Z1323 82),Z2359,Z3758,(R u82 Z1323 82)⟩⟩,⟨⟨Z531,(R u34 (R u1 Z1666 1) 34),Z2736,Z3940⟩,⟨Z816,(R u40 Z2025 40),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4040⟩,⟨(R u82 Z1108 82),(R u60 Z2239 60),Z3572,Z4138⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2392 63),Z3793,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z613 u68 68),(R Z1769 u36 36),Z2782,Z3960⟩,⟨Z917,(R u73 Z2100 73),Z3222,Z4059⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2299 u61 61),Z3619,Z4159⟩,⟨Z1423,Z2488,Z3828,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z660,Z1892,(R (R Z2935 u59 59) u61 61),Z3989⟩,⟨(R u82 Z997 82),Z2171,Z3456,Z4107⟩,⟨Z1274,Z2341,Z3722,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1535,Z2680,Z3924⟩,⟨Z751,(R u40 Z1959 40),(R u60 Z2978 60),Z4025⟩,⟨Z1053,(R (R Z2217 u111 111) u123 123),Z3517,Z4125⟩,⟨(R u82 Z1331 82),Z2364,Z3763,(R u82 Z1331 82)⟩⟩,⟨⟨Z544,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2750 u119 119) u125 125),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3177,Z4044⟩,⟨(R u82 Z1119 82),Z2254,Z3579,Z4144⟩,⟨(R u32 Z1395 32),(R u63 Z2399 63),Z3801,(R u32 Z1395 32)⟩⟩,⟨⟨Z618,Z1789,Z2789,Z3965⟩,⟨Z934,(R u73 Z2109 73),(R u128 (R u127 Z3293 127) 128),Z4064⟩,⟨Z1215,Z2309,Z3635,Z4166⟩,⟨(R (R Z1445 u96 96) u124 124),Z2513,Z3833,(R (R Z1445 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z346,(R u32 Z1503 32),Z2636,Z3879⟩,⟨(R (R Z695 u6 6) u16 16),Z1905,Z2948,Z3999⟩,⟨(R u82 Z1009 82),Z2177,Z3463,Z4111⟩,⟨Z1288,Z2345,Z3737,Z1288⟩⟩,⟨⟨(R u73 Z491 73),(R Z1552 u96 96),Z2706,Z3930⟩,⟨(R Z772 u111 111),Z1997,Z3001,Z4029⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2222 u111 111) u123 123),Z3539,Z4129⟩,⟨Z1355,Z2369,Z3773,Z1355⟩⟩,⟨⟨(R u73 Z551 73),(R u98 Z1739 98),Z2761,Z3951⟩,⟨(R u18 (R Z900 u2 2) 18),Z2076,(R (R Z3199 u61 61) u64 64),Z4049⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2267,Z3595,Z4148⟩,⟨(R u60 Z1403 60),Z2435,Z3809,(R u60 Z1403 60)⟩⟩,⟨⟨Z632,(R u98 Z1827 98),Z2805,Z3971⟩,⟨Z948,(R u34 Z2126 34),Z3318,Z4085⟩,⟨Z1239,(R Z2324 u111 111),Z3642,Z1239⟩,⟨Z1453,(R (R Z2539 u81 81) u97 97),Z3848,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z647,Z1866,(R u128 Z2903 128),Z3976⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2151 98),Z3331,Z4095⟩,⟨Z1262,Z2330,Z3686,Z1262⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u32 Z1513 32),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨Z722,(R u34 Z1922 34),(R Z2963 u125 125),Z4015⟩,⟨Z1032,(R Z2191 u59 59),Z3489,Z4117⟩,⟨Z1311,Z2356,Z3747,Z1311⟩⟩,⟨⟨Z522,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨Z804,(R u40 Z2019 40),(R u60 Z3087 60),Z4036⟩,⟨(R u18 Z1094 18),Z2230,Z3559,Z4135⟩,⟨Z1381,(R u63 Z2385 63),Z3789,Z1381⟩⟩,⟨⟨Z607,Z1763,Z2778,Z3956⟩,⟨(R u82 Z912 82),(R u73 Z2094 73),(R u128 Z3216 128),Z4056⟩,⟨Z1158,Z2281,Z3616,Z4155⟩,⟨(R u60 (R u32 Z1412 32) 60),(R u128 Z2477 128),Z3823,(R u60 (R u32 Z1412 32) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1495 u95 95) u125 125),Z2594,Z3868⟩,⟨Z654,Z1880,Z2922,Z3981⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),Z3339,Z4104⟩,⟨Z1268,Z2335,Z3716,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1532,(R u60 Z2665 60),Z3919⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z1948 98),(R u60 Z2968 60),Z4022⟩,⟨Z1044,Z2198,Z3496,Z4121⟩,⟨(R u82 Z1325 82),Z2361,Z3759,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z539 73),(R u34 (R u1 Z1668 1) 34),Z2745,Z3941⟩,⟨(R (R Z827 u72 72) u96 96),(R u40 (R u8 Z2026 8) 40),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4041⟩,⟨(R u82 Z1109 82),(R u60 Z2242 60),Z3574,Z4140⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3794,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z614,Z1777,Z2783,Z3961⟩,⟨Z922,Z2102,(R Z3228 u125 125),Z4060⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2300 u61 61),Z3620,Z4161⟩,⟨Z1428,Z2499,Z3829,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1500,(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨(R u73 Z663 73),(R (R Z1900 u69 69) u97 97),(R (R Z2938 u59 59) u61 61),Z3993⟩,⟨(R u82 Z998 82),Z2172,Z3458,Z4108⟩,⟨(R u73 Z1277 73),Z2342,Z3724,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 Z455 73),Z1536,(R Z2697 u124 124),Z3926⟩,⟨Z752,(R u40 Z1960 40),Z2990,Z4026⟩,⟨Z1058,(R Z2218 u111 111),Z3525,Z4126⟩,⟨(R u82 Z1332 82),Z2365,Z3764,(R u82 Z1332 82)⟩⟩,⟨⟨Z545,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,Z3194,Z4045⟩,⟨(R u82 Z1120 82),Z2256,Z3589,Z4145⟩,⟨(R u32 Z1399 32),(R u63 Z2401 63),Z3803,(R u32 Z1399 32)⟩⟩,⟨⟨Z621,(R (R Z1794 u67 67) u97 97),Z2800,Z3967⟩,⟨Z935,Z2117,(R u128 (R u127 Z3298 127) 128),Z4079⟩,⟨(R (R Z1234 u72 72) u96 96),Z2311,Z3637,(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R Z1446 u96 96) u124 124),Z2525,Z3835,(R (R Z1446 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R u32 Z1504 32),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨Z709,(R u40 (R u34 Z1906 34) 40),Z2958,Z4002⟩,⟨(R u82 Z1011 82),Z2179,Z3464,Z4113⟩,⟨(R u18 Z1293 18),Z2348,Z3738,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z511 u66 66),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2707,Z3931⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3015 u124 124),Z4030⟩,⟨(R (R Z1074 u69 69) u81 81),Z2223,Z3540,Z4130⟩,⟨(R (R Z1363 u31 31) u59 59),Z2370,Z3774,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z554 73),(R u98 Z1740 98),Z2762,Z3952⟩,⟨(R u82 Z906 82),(R Z2086 u9 9),(R (R Z3200 u61 61) u64 64),Z4051⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2275 u124 124),Z3596,Z4151⟩,⟨(R u60 Z1404 60),Z2436,Z3810,(R u60 Z1404 60)⟩⟩,⟨⟨Z633,(R u98 Z1828 98),Z2859,Z3972⟩,⟨Z950,(R u34 Z2128 34),Z3321,Z4087⟩,⟨Z1242,(R (R Z2325 u111 111) u125 125),Z3644,Z1242⟩,⟨Z1455,(R u34 (R u18 Z2551 18) 34),Z3854,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨Z648,Z1872,(R (R Z2908 u104 104) u119 119),Z3977⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2154 98),Z3333,Z4097⟩,⟨(R u73 Z1264 73),Z2331,Z3688,(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u32 Z1514 32),Z2647,Z3885⟩,⟨Z724,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨Z1038,(R Z2193 u59 59),Z3491,Z4118⟩,⟨(R u82 Z1316 82),Z2357,Z3752,(R u82 Z1316 82)⟩⟩,⟨⟨Z529,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z2732,Z3937⟩,⟨Z807,(R u40 (R u8 Z2020 8) 40),(R u60 Z3091 60),Z4038⟩,⟨(R u82 Z1103 82),(R u60 Z2233 60),Z3561,Z4136⟩,⟨(R Z1388 u95 95),(R u63 Z2388 63),Z3791,(R Z1388 u95 95)⟩⟩,⟨⟨Z610,Z1765,Z2779,Z3957⟩,⟨(R u82 Z914 82),Z2096,(R u128 Z3218 128),Z4057⟩,⟨Z1167,Z2287,Z3617,Z4157⟩,⟨(R u60 (R u32 Z1413 32) 60),(R u128 Z2480 128),Z3826,(R u60 (R u32 Z1413 32) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1496 u95 95) u125 125),Z2597,Z3873⟩,⟨(R u73 Z656 73),Z1881,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 Z974 18),(R u98 Z2163 98),Z3341,Z4105⟩,⟨(R u73 Z1271 73),Z2337,Z3718,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1533,(R Z2670 u36 36),Z3922⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R u98 Z1950 98),(R u60 Z2969 60),Z4023⟩,⟨Z1046,Z2205,Z3500,Z4123⟩,⟨(R u82 Z1328 82),Z2362,Z3760,(R u82 Z1328 82)⟩⟩,⟨⟨(R u73 Z541 73),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3943⟩,⟨(R (R Z829 u72 72) u96 96),(R u40 (R u8 Z2027 8) 40),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4042⟩,⟨(R u82 Z1113 82),Z2250,Z3575,Z4142⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3797,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z615 u68 68),Z1778,Z2787,Z3963⟩,⟨Z924,(R u73 Z2103 73),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4061⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2302 u61 61),Z3632,Z4162⟩,⟨(R (R Z1442 u96 96) u124 124),Z2511,Z3830,(R (R Z1442 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3877⟩,⟨Z671,(R (R Z1901 u69 69) u97 97),Z2946,Z3995⟩,⟨(R u82 Z1000 82),Z2174,Z3460,Z4109⟩,⟨(R u73 Z1280 73),Z2343,Z3733,(R u73 Z1280 73)⟩⟩,⟨⟨Z471,Z1546,(R Z2699 u124 124),Z3928⟩,⟨Z755,(R u40 Z1963 40),Z2997,Z4027⟩,⟨Z1064,(R (R Z2219 u111 111) u123 123),Z3536,Z4127⟩,⟨(R u82 Z1334 82),Z2367,Z3765,(R u82 Z1334 82)⟩⟩,⟨⟨Z548,(R u98 Z1736 98),Z2753,Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,Z3195,Z4046⟩,⟨(R u82 Z1121 82),Z2258,Z3591,Z4146⟩,⟨(R u32 Z1400 32),(R u63 Z2402 63),Z3805,(R u32 Z1400 32)⟩⟩,⟨⟨Z622,(R (R Z1795 u67 67) u97 97),Z2802,Z3969⟩,⟨Z936,(R u34 Z2119 34),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z4081⟩,⟨Z1235,Z2320,Z3639,Z1235⟩,⟨Z1447,(R (R Z2537 u81 81) u97 97),Z3837,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z1507,(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z713,(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨Z1023,Z2181,Z3465,Z4114⟩,⟨(R u18 Z1297 18),Z2349,Z3739,(R u18 Z1297 18)⟩⟩,⟨⟨Z512,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3017 u124 124),Z4031⟩,⟨Z1076,Z2224,Z3542,Z4132⟩,⟨(R (R Z1364 u31 31) u59 59),Z2371,Z3784,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z557,(R u98 Z1742 98),Z2767,Z3953⟩,⟨(R u82 Z907 82),(R Z2089 u9 9),(R (R Z3201 u61 61) u64 64),Z4053⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2276,Z3613,Z4152⟩,⟨(R u32 Z1406 32),(R u40 Z2446 40),Z3813,(R u32 Z1406 32)⟩⟩,⟨⟨Z634,(R u98 Z1839 98),(R u40 Z2871 40),Z3973⟩,⟨Z952,(R u34 Z2134 34),Z3324,Z4088⟩,⟨Z1248,(R (R Z2326 u111 111) u125 125),Z3661,Z1248⟩,⟨Z1464,(R u34 (R u18 Z2557 18) 34),Z3858,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1478,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨(R u73 Z650 73),Z1874,Z2912,Z3978⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z2157 98),Z3335,Z4101⟩,⟨Z1265,Z2332,Z3697,Z1265⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1515 32),(R u60 Z2652 60),Z3886⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1937 98),Z2965,Z4018⟩,⟨Z1039,(R Z2195 u59 59),Z3493,Z4119⟩,⟨(R u82 Z1319 82),Z2358,Z3756,(R u82 Z1319 82)⟩⟩,⟨⟨Z530,(R u34 (R u1 Z1663 1) 34),Z2733,Z3939⟩,⟨Z810,(R u40 (R u8 Z2021 8) 40),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4039⟩,⟨(R u82 Z1107 82),(R u60 Z2235 60),Z3564,Z4137⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2390 63),Z3792,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z612 u68 68),(R Z1768 u36 36),Z2781,Z3958⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u73 Z2097 73),(R u128 Z3219 128),Z4058⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2297 u61 61),Z3618,Z4158⟩,⟨(R u60 Z1414 60),(R (R Z2483 u104 104) u111 111),Z3827,(R u60 Z1414 60)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R (R Z1497 u95 95) u125 125),Z2598,Z3874⟩,⟨(R u73 Z657 73),Z1886,(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u18 Z985 18),Z2170,Z3445,Z4106⟩,⟨(R u73 Z1273 73),Z2339,Z3719,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1534,Z2679,Z3923⟩,⟨(R (R Z750 u7 7) u31 31),Z1958,(R u60 Z2977 60),Z4024⟩,⟨Z1051,Z2211,Z3506,Z4124⟩,⟨(R u82 Z1329 82),Z2363,Z3762,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 Z542 73),(R u34 Z1715 34),(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2031 8) 40),(R (R u60 Z3097 60) u64 64),Z4043⟩,⟨(R u82 Z1115 82),Z2253,Z3577,Z4143⟩,⟨Z1394,(R u63 Z2398 63),Z3799,Z1394⟩⟩,⟨⟨(R Z616 u68 68),Z1780,Z2788,Z3964⟩,⟨Z926,(R u73 Z2106 73),(R u128 (R u127 Z3292 127) 128),Z4062⟩,⟨Z1212,Z2307,Z3633,Z4164⟩,⟨(R (R Z1443 u96 96) u124 124),Z2512,Z3832,(R (R Z1443 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3878⟩,⟨(R Z694 u16 16),(R (R Z1903 u69 69) u97 97),Z2947,Z3997⟩,⟨(R u82 Z1007 82),Z2175,Z3462,Z4110⟩,⟨(R Z1283 u81 81),Z2344,Z3735,(R Z1283 u81 81)⟩⟩,⟨⟨(R u73 Z486 73),(R Z1548 u96 96),Z2700,Z3929⟩,⟨Z761,(R (R Z1984 u7 7) u55 55),Z2998,Z4028⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2221 u111 111) u123 123),Z3538,Z4128⟩,⟨Z1341,Z2368,Z3771,Z1341⟩⟩,⟨⟨(R u73 Z550 73),(R u98 Z1737 98),Z2755,Z3950⟩,⟨(R u18 Z891 18),Z2070,(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨Z1129,Z2262,Z3594,Z4147⟩,⟨(R u60 (R u32 Z1401 32) 60),Z2404,Z3806,(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨Z628,(R (R Z1796 u67 67) u97 97),Z2804,Z3970⟩,⟨Z938,(R u34 Z2122 34),Z3317,Z4083⟩,⟨Z1236,(R (R Z2323 u111 111) u125 125),Z3641,Z1236⟩,⟨Z1452,(R (R Z2538 u81 81) u97 97),Z3841,Z1452⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z1509,(R Z2644 u123 123),Z3882⟩,⟨Z719,(R u40 (R u34 Z1916 34) 40),(R (R Z2960 u123 123) u125 125),Z4009⟩,⟨Z1025,Z2183,Z3467,Z4115⟩,⟨(R u18 Z1299 18),Z2351,Z3741,(R u18 Z1299 18)⟩⟩,⟨⟨Z518,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u60 Z3085 60),Z4033⟩,⟨(R u18 Z1081 18),(R u60 Z2226 60),Z3543,Z4133⟩,⟨(R (R Z1366 u31 31) u59 59),Z2380,Z3786,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768,Z3954⟩,⟨(R u82 Z909 82),Z2091,(R u128 Z3214 128),Z4054⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2277,Z3614,Z4153⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z2458 u16 16) u64 64),Z3816,(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨(R Z643 u9 9),Z1852,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3974⟩,⟨Z961,(R u98 Z2145 98),Z3327,Z4091⟩,⟨(R Z1256 u9 9),(R (R Z2328 u111 111) u125 125),Z3665,(R Z1256 u9 9)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3859,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
