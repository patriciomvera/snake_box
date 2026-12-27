import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2576631 : Store4 := (node (node (node (node (node (lf 1138823) (lf 132505178595529) (lf 12214255644) (lf 1138823)) (node (lf 1876137) (lf 8634112179769926238370) (lf 131955220676686) (lf 1876137)) (node (lf 132503030849705) (lf 7449731119) (lf 132503030849705) (lf 132503030849705)) (node (lf 1646787) (lf 139104664527037) (lf 1646787) (lf 1646787))) (node (node (lf 13355901063) (lf 16443416787) (lf 16644333688) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 15504007335) (lf 16913309820) (lf 8486322024707295297670)) (node (lf 12685090997) (lf 16443662547) (lf 12685090997) (lf 12685090997)) (node (lf 127007486173319) (lf 909375) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 360314359609671688) (lf 14430134423) (lf 113261912113206) (lf 360314359609671688)) (node (lf 129204361715851) (lf 1925227) (lf 129204361715851) (lf 129204361715851)) (node (lf 66524279136281) (lf 9298276040562678857908) (lf 66524279136281) (lf 66524279136281)) (node (lf 15772262603) (lf 3342709) (lf 15772262603) (lf 15772262603))) (node (node (lf 48932092846103) (lf 1810645) (lf 16241279040) (lf 48932092846103)) (node (lf 97318524477583) (lf 139104127639757) (lf 97318524477583) (lf 97318524477583)) (node (lf 16980091053) (lf 576527280542253112) (lf 16980091053) (lf 16980091053)) (node (lf 4058707078566841466894) (lf 16912449552) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 1204363) (lf 1080978823360118984) (lf 16107044892) (lf 1204363)) (node (lf 1026919682631073954) (lf 958565) (lf 15369683030) (lf 1026919682631073954)) (node (lf 11289920812058490978322) (lf 132507057660081) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1876169) (lf 139104597409980) (lf 1876169) (lf 1876169))) (node (node (lf 13624270987) (lf 1761367) (lf 13087653934) (lf 13624270987)) (node (lf 15637749927) (lf 66528037642343) (lf 136354877866086) (lf 15637749927)) (node (lf 1499191) (lf 16309182643) (lf 1499191) (lf 1499191)) (node (lf 8486466157489704943750) (lf 8658067569) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 14161207443) (lf 14564384981) (lf 128655075131446) (lf 14161207443)) (node (lf 12684992683) (lf 4501501008774590709802) (lf 12684992683) (lf 12684992683)) (node (lf 136351858475188) (lf 2039991) (lf 136351858475188) (lf 136351858475188)) (node (lf 129206509461643) (lf 11677319184) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 417827) (lf 16980353229) (lf 14362894422) (lf 417827)) (node (lf 96768768655502) (lf 8855504637150434525356) (lf 96768768655502) (lf 96768768655502)) (node (lf 4228309039) (lf 16712016089) (lf 4228309039) (lf 4228309039)) (node (lf 114912858267791) (lf 12214255640) (lf 114912858267791) (lf 114912858267791)))) (node (node (node (lf 1597587) (lf 14295916691) (lf 1335360) (lf 1597587)) (node (lf 96218610196615) (lf 2007269) (lf 133055269191766) (lf 96218610196615)) (node (lf 12282388627) (lf 132506990543024) (lf 12282388627) (lf 12282388627)) (node (lf 1026937276964864194) (lf 1056891) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 11745222795) (lf 423386749323493398) (lf 126455514972206) (lf 11745222795)) (node (lf 15637881001) (lf 136905372803273) (lf 136355146301546) (lf 15637881001)) (node (lf 101717107957911) (lf 139104933028083) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564335817) (lf 8657969217) (lf 14564335817) (lf 14564335817))) (node (node (lf 1237015) (lf 16711885001) (lf 138550679928886) (lf 1237015)) (node (lf 15906349229) (lf 129758144512202) (lf 15906349229) (lf 15906349229)) (node (lf 12617924778) (lf 1892567) (lf 12617924778) (lf 12617924778)) (node (lf 14832738507) (lf 13825064976) (lf 14832738507) (lf 14832738507))) (node (node (lf 1466531) (lf 1810649) (lf 16107724912) (lf 1466531)) (node (lf 62126769446959) (lf 7584211047) (lf 62126769446959) (lf 62126769446959)) (node (lf 576496490592567344) (lf 8389615723) (lf 576496490592567344) (lf 576496490592567344)) (node (lf 114363102478478) (lf 14362001432) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 10134610055) (lf 8929188018558074372242) (lf 15436374118) (lf 10134610055)) (node (lf 127005338427527) (lf 495453140528185382) (lf 15705350250) (lf 127005338427527)) (node (lf 7852171315) (lf 67627817787443) (lf 7852171315) (lf 7852171315)) (node (lf 127007486189767) (lf 1007727) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 13892706439) (lf 14564384967) (lf 136351119769646) (lf 13892706439)) (node (lf 11611234443) (lf 9150666052579048063144) (lf 138554572243056) (lf 11611234443)) (node (lf 828762948696850582) (lf 139104664330421) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8560262142083443769480) (lf 3326245) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 12282159239) (lf 1802450) (lf 1876032) (lf 12282159239)) (node (lf 4058562945784431820814) (lf 68727060930667) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 1548349) (lf 2039929) (lf 1548349) (lf 1548349)) (node (lf 15906611405) (lf 15704342544) (lf 15906611405) (lf 15906611405))) (node (node (lf 1417379) (lf 1859683) (lf 117661569302606) (lf 1417379)) (node (lf 35737416572945) (lf 7449960527) (lf 35737416572945) (lf 35737416572945)) (node (lf 1630403) (lf 4722929499901061333052) (lf 1630403) (lf 1630403)) (node (lf 62127843434513) (lf 16241279000) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1204359) (lf 16174948559) (lf 13825064988) (lf 1204359)) (node (lf 1482925) (lf 8929260084949279064226) (lf 133054732320846) (lf 1482925)) (node (lf 97318457409704) (lf 1974385) (lf 97318457409704) (lf 97318457409704)) (node (lf 1679555) (lf 139104664395965) (lf 1679555) (lf 1679555))) (node (node (lf 13356032135) (lf 14832836821) (lf 16912769148) (lf 13356032135)) (node (lf 11879653543) (lf 15503777959) (lf 128658296356966) (lf 11879653543)) (node (lf 16443187381) (lf 16443662515) (lf 16443187381) (lf 16443187381)) (node (lf 7896134315035445444742) (lf 778303) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 3422740499) (lf 972895731106496662) (lf 117659958689846) (lf 3422740499)) (node (lf 15771984011) (lf 4501501009324950700106) (lf 15771984011) (lf 15771984011)) (node (lf 66524816023577) (lf 2040051) (lf 66524816023577) (lf 66524816023577)) (node (lf 13758980235) (lf 196624) (lf 13758980235) (lf 13758980235))) (node (node (lf 48932092846089) (lf 1810637) (lf 16643981376) (lf 48932092846089)) (node (lf 96218744414351) (lf 139104127639725) (lf 96218744414351) (lf 96218744414351)) (node (lf 138551150149804) (lf 576527279736946744) (lf 138551150149804) (lf 138551150149804)) (node (lf 4058707078016750108686) (lf 229400) (lf 4058707078016750108686) (lf 4058707078016750108686)))) (node (node (node (lf 1335435) (lf 1728595) (lf 16643981340) (lf 1335435)) (node (lf 1368103) (lf 1876195) (lf 126458199326806) (lf 1368103)) (node (lf 12282405043) (lf 132506789224625) (lf 12282405043) (lf 12282405043)) (node (lf 1745101) (lf 139104597278908) (lf 1745101) (lf 1745101))) (node (node (lf 13624500363) (lf 48934106587207) (lf 113261375242286) (lf 13624500363)) (node (lf 12416589993) (lf 136905372803303) (lf 138553901154406) (lf 12416589993)) (node (lf 279253966913945638) (lf 1099011914909499570) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 14027399367) (lf 8658067521) (lf 14027399367) (lf 14027399367))) (node (node (lf 14161436819) (lf 14564384969) (lf 131953610063926) (lf 14161436819)) (node (lf 15906218155) (lf 130307900334283) (lf 15906218155) (lf 15906218155)) (node (lf 136351858475176) (lf 1990887) (lf 136351858475176) (lf 136351858475176)) (node (lf 15772246155) (lf 12214255632) (lf 15772246155) (lf 15772246155))) (node (node (lf 811043) (lf 16980353237) (lf 1876163) (lf 811043)) (node (lf 96218677297294) (lf 9298226494919463764140) (lf 96218677297294) (lf 96218677297294)) (node (lf 292768064666533936) (lf 136905641238745) (lf 292768064666533936) (lf 292768064666533936)) (node (lf 113813078204559) (lf 524312) (lf 113813078204559) (lf 113813078204559)))) (node (node (node (lf 873787397950750854) (lf 16309215443) (lf 1597603) (lf 873787397950750854)) (node (lf 127005338443943) (lf 1892455) (lf 136353804124246) (lf 127005338443943)) (node (lf 16308953267) (lf 132506722107568) (lf 16308953267) (lf 16308953267)) (node (lf 1630279) (lf 1056879) (lf 1630279) (lf 1630279))) (node (node (lf 13892706443) (lf 423386199232135190) (lf 128654538260526) (lf 13892706443)) (node (lf 1400875) (lf 136905372803241) (lf 138554169589866) (lf 1400875)) (node (lf 12416639155) (lf 139104664576213) (lf 12416639155) (lf 12416639155)) (node (lf 15638077641) (lf 3285391) (lf 15638077641) (lf 15638077641))) (node (node (lf 47832447000599) (lf 1117012018962530504) (lf 1597504) (lf 47832447000599)) (node (lf 1433647) (lf 129758144512170) (lf 1433647) (lf 1433647)) (node (lf 1540274) (lf 1892535) (lf 1540274) (lf 1540274)) (node (lf 15906480331) (lf 14362001424) (lf 15906480331) (lf 15906480331))) (node (node (lf 1859747) (lf 1810641) (lf 16241942642) (lf 1859747)) (node (lf 62125695688721) (lf 7584211023) (lf 62125695688721) (lf 62125695688721)) (node (lf 576496490592534576) (lf 8255332459) (lf 576496490592534576) (lf 576496490592534576)) (node (lf 114363102445710) (lf 1875992) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 11208351879) (lf 1744981) (lf 15704809578) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 128108608643239) (lf 16108003440) (lf 6715398561535624495238)) (node (lf 12416622771) (lf 549502933931933778) (lf 12416622771) (lf 12416622771)) (node (lf 113812943986823) (lf 1007711) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 113811198697607) (lf 14564384919) (lf 138550143057966) (lf 113811198697607)) (node (lf 15772000427) (lf 8855486620552901755048) (lf 136355683172466) (lf 15772000427)) (node (lf 1515577) (lf 9298276040563618513076) (lf 1515577) (lf 1515577)) (node (lf 1663051) (lf 3277107) (lf 1663051) (lf 1663051))) (node (node (lf 14429642887) (lf 1802442) (lf 15435874368) (lf 14429642887)) (node (lf 4058562945234340462606) (lf 139104396091627) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 68723839311925) (lf 70926621122649) (lf 68723839311925) (lf 68723839311925)) (node (lf 1695823) (lf 16107044880) (lf 1695823) (lf 1695823))) (node (node (lf 1482915) (lf 63229100089443) (lf 15369617486) (lf 1482915)) (node (lf 62126769446953) (lf 7449960495) (lf 62126769446953) (lf 62126769446953)) (node (lf 1663171) (lf 4722929499901061201980) (lf 1663171) (lf 1663171)) (node (lf 14027448525) (lf 16643981336) (lf 14027448525) (lf 14027448525))))) (node (node (node (node (lf 1335431) (lf 16174948557) (lf 14362001436) (lf 1335431)) (node (lf 1876141) (lf 8929278099347788546210) (lf 136353267253326) (lf 1876141)) (node (lf 131953275011240) (lf 132507057856721) (lf 131953275011240) (lf 131953275011240)) (node (lf 1679561) (lf 139104127525053) (lf 1679561) (lf 1679561))) (node (node (lf 11275411590) (lf 16443449557) (lf 100067235512366) (lf 11275411590)) (node (lf 12416524455) (lf 1044962122311188646) (lf 131956831289446) (lf 12416524455)) (node (lf 16443220149) (lf 16309313747) (lf 16443220149) (lf 16443220149)) (node (lf 8486430125394151096454) (lf 576527829895462974) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 14161191059) (lf 1777753) (lf 15369420854) (lf 14161191059)) (node (lf 8633859947400709554314) (lf 4501501009324950700074) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136901614297257) (lf 2040039) (lf 136901614297257) (lf 136901614297257)) (node (lf 15772278987) (lf 229392) (lf 15772278987) (lf 15772278987))) (node (node (lf 1237135) (lf 2072797) (lf 16912449600) (lf 1237135)) (node (lf 96768768688294) (lf 139104396091597) (lf 96768768688294) (lf 96768768688294)) (node (lf 4362592311) (lf 16712114409) (lf 4362592311) (lf 4362592311)) (node (lf 114912858300615) (lf 1335320) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 1597579) (lf 14430150867) (lf 11678277678) (lf 1597579)) (node (lf 56628540203047) (lf 1908965) (lf 128657222615126) (lf 56628540203047)) (node (lf 12148170899) (lf 132506990739664) (lf 12148170899) (lf 12148170899)) (node (lf 1876173) (lf 139104060407996) (lf 1876173) (lf 1876173))) (node (node (lf 1171471) (lf 423386749323591750) (lf 117659421818926) (lf 1171471)) (node (lf 15637815465) (lf 132506789404873) (lf 131957099724906) (lf 15637815465)) (node (lf 279253966913945622) (lf 68727597867123) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 14564270279) (lf 8658034801) (lf 14564270279) (lf 14564270279))) (node (node (lf 945853788350218387) (lf 16711885015) (lf 133053121708086) (lf 945853788350218387)) (node (lf 12685025453) (lf 130307900137643) (lf 12685025453) (lf 12685025453)) (node (lf 136351858458792) (lf 1990871) (lf 136351858458792) (lf 136351858458792)) (node (lf 8634004080183119200394) (lf 524304) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 1368227) (lf 16980353229) (lf 15436636262) (lf 1368227)) (node (lf 1450033) (lf 9298240007367613317292) (lf 1450033) (lf 1450033)) (node (lf 4722659250934311747632) (lf 1121530463204868280) (lf 4722659250934311747632) (lf 4722659250934311747632)) (node (lf 114363102478534) (lf 1597464) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 9597689991) (lf 14430134419) (lf 13825761358) (lf 9597689991)) (node (lf 100617059360903) (lf 495453140528414790) (lf 138552827412566) (lf 100617059360903)) (node (lf 16308920467) (lf 1085497268139327664) (lf 16308920467) (lf 16308920467)) (node (lf 56630687948871) (lf 1056863) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 113811198697611) (lf 14564384979) (lf 131953073193006) (lf 113811198697611)) (node (lf 11745468587) (lf 132506789159081) (lf 133057014022256) (lf 11745468587)) (node (lf 100617327796375) (lf 139104933028053) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638143177) (lf 3350935) (lf 15638143177) (lf 15638143177))) (node (node (lf 12282159251) (lf 14832787659) (lf 13825065024) (lf 12282159251)) (node (lf 4058562945784431853606) (lf 129207784521898) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 1540266) (lf 1761463) (lf 1540266) (lf 1540266)) (node (lf 14832771277) (lf 1875984) (lf 14832771277) (lf 14832771277))) (node (node (lf 10773348927599370633250) (lf 1777873) (lf 16644595832) (lf 10773348927599370633250)) (node (lf 35737416605713) (lf 7584210991) (lf 35737416605713) (lf 35737416605713)) (node (lf 576496490458316848) (lf 2072701) (lf 576496490458316848) (lf 576496490458316848)) (node (lf 113813011087502) (lf 15704342552) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 13355835527) (lf 14564368595) (lf 16107462768) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 15638257863) (lf 16242221170) (lf 8486285992611741450374)) (node (lf 12685058227) (lf 549502933931933746) (lf 12685058227) (lf 12685058227)) (node (lf 127008023060679) (lf 1007679) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 13892968591) (lf 14430134471) (lf 12214337590) (lf 13892968591)) (node (lf 11745452171) (lf 9150634525732254580904) (lf 138554706460786) (lf 11745452171)) (node (lf 35737953558553) (lf 9150688575524852891828) (lf 35737953558553) (lf 35737953558553)) (node (lf 13893214411) (lf 3260771) (lf 13893214411) (lf 13893214411))) (node (node (lf 14429905047) (lf 1720522) (lf 15704342592) (lf 14429905047)) (node (lf 97318524510375) (lf 132507057873101) (lf 97318524510375) (lf 97318524510375)) (node (lf 68723839311901) (lf 576527280542384216) (lf 68723839311901) (lf 68723839311901)) (node (lf 4058707078566841499718) (lf 16241278992) (lf 4058707078566841499718) (lf 4058707078566841499718))) (node (node (lf 1417385) (lf 106994141370980030466244642) (lf 126457662455886) (lf 1417385)) (node (lf 62126769446929) (lf 7449927759) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 4722929499900524331068) (lf 1728707) (lf 1728707)) (node (lf 132505178595533) (lf 16912449560) (lf 132505178595533) (lf 132505178595533))))) (node (node (node (node (lf 1597575) (lf 16174948553) (lf 1875996) (lf 1597575)) (node (lf 1876149) (lf 827491) (lf 138552290541646) (lf 1876149)) (node (lf 1466419) (lf 132507057856689) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 139104597410012) (lf 1745097) (lf 1745097))) (node (node (lf 11476787339) (lf 16443482325) (lf 11677466670) (lf 11476787339)) (node (lf 11342766217) (lf 1908841) (lf 133056342933606) (lf 11342766217)) (node (lf 9002857885867424759956) (lf 16309313715) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8486466154191170060422) (lf 8658067577) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 12013723795) (lf 66526426882073) (lf 126456051843126) (lf 12013723795)) (node (lf 11879686315) (lf 4501501009324950503466) (lf 11879686315) (lf 11879686315)) (node (lf 1116994424628740264) (lf 2040023) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 13893197963) (lf 1335312) (lf 13893197963) (lf 13893197963))) (node (node (lf 1228942) (lf 16980353237) (lf 13826023502) (lf 1228942)) (node (lf 96768768688270) (lf 139104396091565) (lf 96768768688270) (lf 96768768688270)) (node (lf 4362592303) (lf 16712114393) (lf 4362592303) (lf 4362592303)) (node (lf 114912858300559) (lf 11677319192) (lf 114912858300559) (lf 114912858300559)))) (node (node (node (lf 1335443) (lf 16309199059) (lf 12215148598) (lf 1335443)) (node (lf 100617059377319) (lf 1941733) (lf 131955757547606) (lf 100617059377319)) (node (lf 16308936883) (lf 132506990739632) (lf 16308936883) (lf 16308936883)) (node (lf 1876181) (lf 1139544861982818492) (lf 1876181) (lf 1876181))) (node (node (lf 43433863553039) (lf 423386749323591702) (lf 15369355310) (lf 43433863553039)) (node (lf 12416524425) (lf 132506789404841) (lf 133056611369066) (lf 12416524425)) (node (lf 279253966913847318) (lf 112434676557187076642734132) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 15638012103) (lf 8658034753) (lf 15638012103) (lf 15638012103))) (node (node (lf 117110136283283) (lf 16711885013) (lf 136351656640566) (lf 117110136283283)) (node (lf 15906250925) (lf 129207851638955) (lf 15906250925) (lf 15906250925)) (node (lf 12685041835) (lf 1990839) (lf 12685041835) (lf 12685041835)) (node (lf 14027432139) (lf 1597456) (lf 14027432139) (lf 14027432139))) (node (node (lf 1400995) (lf 6376054863) (lf 15705071722) (lf 1400995)) (node (lf 35737416622097) (lf 7584211051) (lf 35737416622097) (lf 35737416622097)) (node (lf 576496490592567352) (lf 8389615731) (lf 576496490592567352) (lf 576496490592567352)) (node (lf 936862535504150670) (lf 13825064984) (lf 936862535504150670) (lf 936862535504150670)))) (node (node (node (lf 11208302727) (lf 16309182611) (lf 14362632278) (lf 11208302727)) (node (lf 127005875364007) (lf 495453140528414758) (lf 15436914790) (lf 127005875364007)) (node (lf 8929043885775664726162) (lf 1990771) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211393167559) (lf 1056831) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 11745222791) (lf 119311441748119) (lf 133052584837166) (lf 11745222791)) (node (lf 129204361732267) (lf 136904835670185) (lf 136355548954736) (lf 129204361732267)) (node (lf 12282388631) (lf 139104933028021) (lf 12282388631) (lf 12282388631)) (node (lf 15638012041) (lf 3260709) (lf 15638012041) (lf 15638012041))) (node (node (lf 14429642899) (lf 14765670602) (lf 14362001472) (lf 14429642899)) (node (lf 4058562945784431853582) (lf 1941613) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 1458346) (lf 1117025763931635894) (lf 1458346) (lf 1458346)) (node (lf 15906513101) (lf 15435874320) (lf 15906513101) (lf 15906513101))) (node (node (lf 1384611) (lf 14765719760) (lf 16913031292) (lf 1384611)) (node (lf 62126769446957) (lf 7449960551) (lf 62126769446957) (lf 62126769446957)) (node (lf 811075) (lf 4722929499901061333084) (lf 811075) (lf 811075)) (node (lf 1712209) (lf 16107044888) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11208417415) (lf 14832804051) (lf 16241680498) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 15638257831) (lf 16644874360) (lf 8486322021408760414342)) (node (lf 16443154611) (lf 549502383035138098) (lf 16443154611) (lf 16443154611)) (node (lf 118210990497927) (lf 909407) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 927837190347636870) (lf 118211661586583) (lf 13087719478) (lf 927837190347636870)) (node (lf 15772016811) (lf 9150666052578913616040) (lf 138555109113976) (lf 15772016811)) (node (lf 66524816023607) (lf 9298262528114529304756) (lf 66524816023607) (lf 66524816023607)) (node (lf 129206509478091) (lf 3285391) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 963870385950048390) (lf 1810525) (lf 16107044928) (lf 963870385950048390)) (node (lf 97318524510351) (lf 132507057873069) (lf 97318524510351) (lf 97318524510351)) (node (lf 16980091061) (lf 576527280542384184) (lf 16980091061) (lf 16980091061)) (node (lf 4058707078566841499662) (lf 16643981328) (lf 4058707078566841499662) (lf 4058707078566841499662))) (node (node (lf 1482921) (lf 133606435250403) (lf 128656685744206) (lf 1482921)) (node (lf 132503030849709) (lf 7449927727) (lf 132503030849709) (lf 132503030849709)) (node (lf 1859779) (lf 139104664527069) (lf 1859779) (lf 1859779)) (node (lf 14027448521) (lf 11677319196) (lf 14027448521) (lf 14027448521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130607980fd084d 0x13041e480f10799 0x130e17981dc8983 0x131617882f308f9) (w 0x7c2263c1b10321 0x10c2264c1f50356 0x10d2265c4a505ea 0x132e26582f105fe)) (q (w 0x5ca266c0ef02e5 0xaa41ae44cf81fa 0x59c0b2842489a3 0x13560a1817289a7) (w 0x4aa26bc2f10749 0x95a26cc165027e 0x5fc16844db838a 0x73c26344dd82f6))) (q (q (w 0x2fc07544df83e6 0x138e078817289c3 0x1292272c2170025 0x7d2273c2ef05ee) (w 0x45400944df89be 0x17403344e980e2 0x13b6154836289d7 0x7f40c844ef874e)) (q (w 0xe22278c1ab034a 0x1192279c0c90196 0xb6c18644f584ca 0x13e6101830c89ef) (w 0x13ee23484170025 0x13f6212803d0881 0x10fc20780310025 0x11dc00944ff884a)))) (q (q (q (w 0x104400945018846 0x7fc0c8450388a6 0x9ac0c8450584c6 0x6f412d450784da) (w 0x642285c2690a13 0x116422a850d83f6 0x5ec0be82568a1f 0xa3c14883868a23)) (q (w 0x10fc20780128a27 0x110c09f8492881f 0xf4033451588ae 0x146613081908a2f) (w 0xeea28dc36f06f5 0xece1db81090766 0xede24484170111 0x105e25084230111))) (q (q (w 0xed603a83b50771 0x140a1dcc04904b1 0xc421544238066 0x2fc072451d8066) (w 0x148601880668a3f 0x109a211c42308a9 0x10f401e852382d2 0x59427e452588aa)) (q (w 0x962292c52502ce 0xe9c231452784ca 0xebc24945298756 0x121c10184b88a57) (w 0xeb41d884628a5b 0x14c60bc81a68a5f 0x10ea299c36f0749 0x115229ac3ff02ba))))) (q (q (q (q (w 0x10a400945378602 0xbf4245440d881a 0x1054009453988f2 0x2f4073441588ce) (w 0xc4a29ec0350a77 0x1b404e44f189e2 0xc3c0d982bc813b 0xbc4256453f8622)) (q (w 0x6d4189454185ee 0xbec21a45438362 0xbbc2194545895a 0x6e22a2c54505ea) (w 0xd822a3c201055a 0x6840f94549865a 0x15360ae816e8a97 0x5260a5807f0291))) (q (q (w 0x52e1d183950999 0x5bc2a7c15902a5 0xc3c0eb82ea8aa3 0x154e04080b10626) (w 0x51e03e8083028d 0x40a2aac11102a5 0xb641bb45578156 0xc76083831c8ab3)) (q (w 0x156e0bd817d04b9 0x157602d80570025 0x7f42afc28f05d5 0x13b22b0c313061e) (w 0x4840a94563872a 0xe540b945658236 0x32406245678746 0xcc2b4c15302ae)))) (q (q (q (w 0x15b6153835e8ad7 0xc4a2b7c0b302ad 0x4442b5457183ce 0x12a41a884928ad7) (w 0xd141a3848a8ae7 0x5740b845738ae6 0xd0c1a384908aeb 0x12ec1a684928aef)) (q (w 0xd3c24845778aee 0xd3422645798886 0x14c22bcc57906aa 0x7c41a9857b8356) (w 0x240e3805f03ea 0x154009457d8002 0xb641be457f80b2 0x160e2be80668b03))) (q (q (w 0x19a2c2c02103e5 0x16403343b98772 0x16260a0812e8b0f 0x15ee0fa857b03e1) (w 0x5640b7458b838e 0x163e2c1857e8b1b 0x5ca2c8c51502dd 0x1bc075459381da)) (q (w 0x4fc1fd459580da 0x9ec1644597827a 0x109409f84268b33 0x1676015825c8b37) (w 0xe540a9815906f5 0x96412f831d0736 0x234097431d8736 0x16860a083608b3f)))))) (q (q (q (q (q (w 0x36a2d1c2010321 0xa2c14140db811a 0x5640aa45a580e6 0x16a60e281f48b4f) (w 0x16ae013802905a9 0x3622d6c04b02ad 0x4fc0b945af811a 0x16ce16d82d28b63)) (q (w 0xe2a2dac0bf01cd 0xb6c1c345b782b2 0xd141a182828b73 0xd3c1a982828b77) (w 0x16fe11e825c8b7b 0x9722e0c24100cd 0xe7c06d45c3842a 0xcf427945c58746))) (q (q (w 0x89419e44f38106 0x172615381b88b8f 0x39a279c4f30189 0x39a2e5c0c9019a) (w 0x173e04f85cd8146 0x3ac051801f013d 0x90412e45d181ce 0x83c12b45d380ce)) (q (w 0xc841c345d584ce 0x64413481d704ae 0x88410c45d58baa 0x176610081f28baf) (w 0xa922edc30905d1 0x29c15245dd8116 0x29e2a382ad004a 0x177e0aa815902e1)))) (q (q (q (w 0x14122f0c2270719 0x80c13b450584c2 0xe401e840c8bc7 0x179e0e2825c8bcb) (w 0x58a1b1c2a706c5 0x4142eb807f070e 0x9cc10185db04b2 0x840fa81f3037a)) (q (w 0xd5a2f4c55b0006 0x6642b2812506da 0x7cc0c88163035e 0x9cc130826504c6) (w 0x17a402f83b904e2 0x5cc22c8153017e 0x3ac07480ed018e 0x156c03383a3072a))) (q (q (w 0x7c4139825a8bd3 0x55c03785688bd7 0x17a42f581c50bdb 0x133a2bec0670afa) (w 0x109a267c3a3072a 0x3bc1ed45e9807a 0x34c07883db886a 0xf6e26083da8bdf)) (q (w 0x17c6208858f0879 0x4140aa80e90189 0x45c03f8083023a 0x19c2f58047038a) (w 0x11542c184110afa 0xb1a2bec22904de 0x13d40ab82d90166 0xe7c1cd83b9008e))))) (q (q (q (q (w 0x45c2b745f380ce 0xaec13d807f0592 0x118c1a2836d08b6 0xe7c1cd813b0282) (w 0x15f4230841108b2 0x143c12c820f0442 0x7cc0ff827504e6 0x17cc281801f0042)) (q (w 0x163c0dd81c508ba 0xc0c03385eb0be2 0x160c1f5841108a6 0xaee114826f08aa) (w 0x12c2b7c16302a5 0x27412e807d00fe 0x6640f8803d0846 0x98c132819103fe))) (q (q (w 0x114c011825b04c2 0x9bc22a81c508b2 0x146412d457d88ae 0x163e0f681ff03f6) (w 0x116422981c50afa 0x15f622b826f08aa 0x115422c84530b1d 0x117a2c7c45704de)) (q (w 0x17ae16b82d9061a 0xcb412384d108bd 0x28c23084630ac2 0x27410b834900fa) (w 0xe5401e84230142 0x99427a825d0afa 0xfac0cc845b035e 0x96c13082630322)))) (q (q (q (w 0x114c208858f0046 0x115c137845508b2 0x98c0c881ff03e2 0x9bc22a825b04c2) (w 0x158622c845308ae 0x118a2c7c4c101b1 0x7c03345f18282 0x1f403f856e8be7)) (q (w 0x9cc0f982a3013e 0x154023825904ca 0x17cc00980670092 0x15840e3841108a6) (w 0x17d622b826f08aa 0xc4c2c7c58f08bd 0x28404d829f0146 0x22c20883a3073e))) (q (q (w 0x17a401c803d005a 0x9bc22a85f503ce 0x10442b5856108ae 0xe4211803d0afa) (w 0x115c13784550bea 0x15f601c85f28ac3 0x143a2f4c3550ac1 0x143e22a845303fe)) (q (w 0x95a2fac2630321 0xf40f845f784c6 0x115401c84228bf3 0x17ee01885c08847) (w 0x140c2fd83510141 0x97410a85e90822 0x6c2e945fb8ac2 0x19a2fdc5610bf6))))))) (q (q (q (q (q (q (w 0x173c05045fd8aba 0x17fe13082588b9f 0x70c2e7819d0322 0x19c11f855d0056) (w 0x1584208845908a6 0x67601185fb0bd2 0x169413282ed05a5 0x7341a6825909e2)) (q (w 0x6bc07180e100fa 0x28404f8185030e 0x4c10a81eb034a 0x6741a880230052) (w 0x1584208845908a6 0x962050c5fb0bd2 0x157410a824304e2 0x104422980290026))) (q (q (w 0x28605085fb0ac2 0x104405085fd0ac1 0xd442e7419d88a6 0x2842fd819d0056) (w 0x28620885610bd2 0x17ca0cec0830209 0xaf2050c0a10036 0x15861868311015a)) (q (w 0x173e124824b0321 0x90a2f4c2510321 0x29c22f45f38b9e 0xb1c13d82d908b6) (w 0x6ec1cf839b0592 0x117a053c03903d6 0x33406883110b02 0x2cc0aa815902c6)))) (q (q (q (w 0x4342308285014e 0xe6c1ca856909d2 0x11740f380290822 0x99427a825f038a) (w 0xe401e82610322 0x114c22c81bd0846 0x29e13881db00ce 0x6d4152859908b5)) (q (w 0x84423082850322 0xe7c1cd825909ca 0xa40dd80a10822 0xe40e2845d03d6) (w 0x6f413b81db0846 0x79c053845308b2 0x12c12c40a180ce 0x2840598157058f))) (q (q (w 0x19c0ed80a70846 0x29e03e814c8143 0xdda164c1d104b1 0x117c186837785ae) (w 0xcb40a0835f0552 0x6bc12f84f507d6 0x740d282590356 0x114c1cd8395047a)) (q (w 0x11841aa843d00ce 0x116c1a38463069a 0x1154137845706a2 0x9542f9423d8142) (w 0x15a612c84e583a2 0x109c103808d0b1d 0x140c0e780370322 0x8d4106821504ee))))) (q (q (q (q (w 0x116c11e84e50ad2 0x115c1aa8351087a 0xa4050845504de 0xe8c1cf8067005a) (w 0x96c050c45908a6 0x2fc2e28426847b 0x9ec22e82d50166 0x116c016832d0636)) (q (w 0x11842d2843d08c6 0xd541a383510b82 0x98c2f9820b0426 0x1164229839b09ea) (w 0x7b22c7c23d0142 0x9bc22a82610a1e 0x28411e858f08ae 0x171613085f48b1f))) (q (q (w 0x28413785bf08ad 0xb6422f45bf8b1e 0xb5c168830d08ba 0x6642d2854f06fa) (w 0x85c0258191035e 0x13d412e826104c6 0x114c1cd83950846 0x11540f8825f08b2)) (q (w 0x96c2c780a10b7e 0x75428c40a18142 0x114c05081ab047a 0x1572050c58f08b2) (w 0x3aa11ec41108a6 0x72c12e458f8182 0x1044229855d0b7f 0x7b22aec0a10482)))) (q (q (q (w 0xcb418e45f5838a 0x118c050824109ea 0xd4422d827b068e 0x117412c834d08c2) (w 0xc7605082410aba 0x11c2a785eb06f9 0x7cc01081af0026 0x11741cd839500ca)) (q (w 0x104405081c7038a 0x64428784f504be 0x9bc22a81bd04c2 0x115c12c845908a6) (w 0xaec22f454f863a 0x8421181f30406 0x15fc2a7804900be 0x115c1378455038e))) (q (q (w 0x28418e84530822 0x7c2208c25b0577 0x143c05080490846 0x9bc22a841104c2) (w 0x97415d831d08ae 0x7fc28640a18576 0xc7601e81f48577 0x4a208c20303d9)) (q (w 0xd021f2c3ed07ca 0x4a1a0c383024a 0x81c0c8407780ee 0x153e07980d88a1b) (w 0x1576244826f08f5 0x15fe20a826f09f5 0xe1a2f5c11302ad 0x9bc2334225844a)))))) (q (q (q (q (q (w 0x9bc1e845fb88d2 0x9bc21645fd87a6 0x9bc24046018856 0xcc41c34603891e) (w 0xe0c09281628c0b 0xa0614582808c0f 0x5ba304c1c104b5 0xe2a305c39d0722)) (q (w 0xecc03a460d84ca 0x97203ac1190632 0xd4414142c98592 0xeac2a64283869a) (w 0xece1d7816e8633 0xe92175c1d905d5 0xb3c0ab454d8762 0x17a612785e88c1f))) (q (q (w 0xbaa286c2050a19 0x1846189830d019e 0x184e08f812502a1 0xb522e6c5cd01d5) (w 0x14411846158396 0x186615382948c2f 0x8c230dc0a30139 0xbf41d2461d832a)) (q (w 0x134626884348c3f 0x132c310c2a90529 0x19a311c431086a 0x134421846258066) (w 0x189e18c83fe89a3 0x10aa314c24707cd 0x7b2311c623032a 0x1682315c1f1003a)))) (q (q (q (w 0x80c31545a1848e 0x7b431581a68c5b 0x18ae1268276834f 0x6440ec81d304ad) (w 0x18be21784290bfe 0x9da318c1950459 0x642319c1d903ae 0x6ec0ee4635841e)) (q (w 0x180431486308c6f 0x74c0eb81a70856 0x10e421684310852 0x82c214842f0c6a) (w 0xd0c1a6834b0c5e 0x10ec28386048c53 0x1816214842f0752 0x64415d81bf034d))) (q (q (w 0x17de0e085f68c5f 0x18c615483ad06b9 0xa5230cc6190619 0x9ac1c34639832a) (w 0x95a31dc33304d7 0x69c31146378c6e 0xb4412b827903aa 0x10b421884290382)) (q (w 0x73c0ea825684f3 0x17fc0c882790ac2 0xd343148429085e 0x9e61a583430872) (w 0xe92311c2ab0619 0x50c1d9463d8752 0x190609e81728c7f 0x181630283ad0871))))) (q (q (q (q (w 0xa022d2c17f0b49 0x1b404d428180e6 0xcf6148833c8137 0xa1219fc291067d) (w 0x5e40d4428580e6 0x68e0bc81a28353 0x31208bc071022d 0x5f410c40c580de)) (q (w 0x27e036809e8433 0xcea0d2c1790349 0xa3c174433b8522 0x7360bd81cc85d3) (w 0xafa15cc28d0571 0xa3c17642bf851a 0xaf614682bc85db 0x175a2f2c0330bc9))) (q (q (w 0xa442e345d782fa 0x16ee03985ba8b8f 0xd022dec0730b79 0x1cc1414341844e) (w 0xcbe144832e8507 0x9f2084c0690211 0x6642a3406b80d6 0x151e14785da84fb)) (q (w 0x17422c7c0310b1d 0xcc2c145958b2a 0x1d614480748b07 0x13c2272c17b09c9) (w 0xeac29944f182f2 0x13ce03784f28ba3 0xef22b5c00f0ad5 0x1b400943bd877e)))) (q (q (q (w 0x1ee03d801280db 0x4a039c0730025 0x1c4009406f80de 0x1e603c801280e3) (w 0x4a1dfc4190025 0x10740094419883e 0x107e2108012883b 0x4a20dc41b0025)) (q (w 0x140444013878e 0x2e0058088800b 0x222007c00f0111 0x5dc03540898826) (w 0x5fc140406b850e 0xa16145828482ef 0x16f2143c17f0b75 0xa441a043c782fe))) (q (q (w 0xa0e0bf82828683 0x222039c17f00e5 0x75c2a3408988d6 0xefe23683be8827) (w 0x107220cc4730831 0x11d420f441d88e2 0x106e237841a883f 0x1d2009c3cf0025)) (q (w 0xf42b5407580d2 0x10860bd8568879f 0x18d22a3c4d3084d 0x15a613c842f0852) (w 0xc940e0c1c105a1 0x9e613c86290ad2 0xc4a2b4c2f70749 0x157c067807d057a)))))))) (q (q (q (q (q (q (q (w 0x1c22ddc5610ad7 0x10ea2dec00b000a 0xc422dbc16f0b6e 0x242f645db83b2) (w 0x18d60e1825a8c53 0x8ba321c25304ed 0x44e089842500a6 0x75c10286050869)) (q (w 0x19160de81a68c0b 0x10bc0c8820f0bfd 0xb942b045ff8852 0xeb421d84350c8f) (w 0x10e42178605074e 0xe92302c5ff0686 0x1754300843b06e2 0x10bc21481cf03f6))) (q (q (w 0xd3413c843305ee 0x98c321834f0a8e 0xd0c2ff818b0c0a 0xe9213cc431069a) (w 0xbe41d245d58a8a 0xc4c067855e8bff 0x3441744605861a 0x14d40b846498716)) (q (w 0x312326c4c10c97 0x5741be464f804e 0x164e2c9831086fb 0x2c00780050819) (w 0xd860a183608ca3 0x109a329c2170bc9 0xd2c13c46558762 0x195e13d831a84f3)))) (q (q (q (w 0x146231cc2f70c71 0x103228cc429085e 0xe2a32cc05900aa 0x32c176465b8442) (w 0x197e16882d50cbb 0x1522330c2f30749 0xd4c26846638286 0x13b60a184ec89a3)) (q (w 0x16de0a186630b6d 0x91c2a3832d09a1 0x71412d44d187ce 0x344333c2e90ccb) (w 0x10ec334c60d070e 0x10b412c822109a2 0x151c13b820906aa 0x10bc0c88279086e))) (q (q (w 0x18c2268c5190852 0x87412c4631865a 0x10bc0c884d10cd7 0x134621c85190852) (w 0x65431b820b0459 0xf9c1aa842d048e 0x178c13b842b03ee 0x151c1a984310742)) (q (w 0xb0e13d82c28c6f 0x644268866b0c6d 0x10e428c8429085e 0x10cc1b985d489a3) (w 0x19b610682588c6f 0x16da337c51904b1 0x88421383e7048e 0x10a421781910cde))))) (q (q (q (q (w 0x16de28c8279086e 0x6442db866d0859 0x10e428c8429085e 0x163430644d189a2) (w 0x19b60a184ce8b6f 0xf9c21383c9086a 0x96410686010bc6 0xde616c83788cdf)) (q (w 0x644268866b0cdd 0x10e428c8429085e 0x19be196843a89a3 0x151a330c6610869) (w 0xe1a2a3c4d10692 0x19c619a86498c92 0x19ce21983730bfd 0x95a33ac335070d))) (q (q (w 0x8cc0ee820b0376 0xbf40ca83e700a6 0x93c13b81f70856 0xd2421283450862) (w 0x197a33bc347085a 0xcd4334465f838a 0x178c26585330876 0x10dc2a383450cee)) (q (w 0x1344127851904f2 0x14ce214842f0322 0x10ca2a3c2df061d 0xd1c30045ff8bfe) (w 0x19de09e84ce8cd3 0xd2421283e7084e 0x19a42f184350792 0x1464268824f0a66)))) (q (q (q (w 0x134621784290322 0xe1c1c681250679 0x14ce21786508a33 0x1464112c2230449) (w 0x6bc0d5830c8ca3 0xc440d9830e8cd3 0x19ee0e981cc8cf3 0x15620e0c2dd0381)) (q (w 0x72c12d4559865a 0x19fe08f833c8cfb 0x962340c15f02a5 0x58406246838442) (w 0xac0e6468582ae 0x1a2608e81168d0f 0x1a360ab868b82aa 0x1a3e0d881b509ed))) (q (q (w 0x109a304c2630c11 0x9dc12283e70cc6 0x10e421784290a1a 0x18242684663830e) (w 0x198c21b45ff8bfe 0x146c29a84268cc7 0x10dc196866304be 0x17fe21d85ff0872)) (q (w 0xd3c2cd8319084d 0x10ec1ff86638872 0x12c31445ff8bfe 0x109a348c2190c53) (w 0x17fc330464d8c9a 0x10e42cd86268bff 0xdbc2138437069e 0x5522ffc43b0bfe)))))) (q (q (q (q (q (w 0x193421a46278176 0x81c10284d08c9b 0xab4302466184ee 0xb9431b42ad830a) (w 0x10dc2ff851905c2 0xf9a170c4d10316 0x109c26081730286 0x73412d46378872)) (q (w 0x96410c80090d27 0x18de31b84348d2b 0x76c28c869505b6 0xb840c381850bfe) (w 0x92c33086368d2f 0x17fc13282e10d2e 0x44e105811285c3 0x44c12d868702ad))) (q (q (w 0x1a3c21683e704b2 0x76c33082450496 0xb8413c81850bfe 0x5cc1a7859a8227) (w 0xb8421c84270982 0x5ca089c113086a 0x99408942e187b6 0xd1421841138bfe)) (q (w 0x19722cdc1130c3e 0x17fe16882d503b2 0x131a30fc2e5070d 0xc32263c22303aa) (w 0x57c1c5463785ba 0x6ec12d465d866e 0x10c4216819503ba 0x9dc0fb8399068a)))) (q (q (q (w 0x166c1b7843b04ca 0x44c1a38113086e 0x17a430486728b37 0x44c21784290b36) (w 0x49419f459b886e 0x19ce06381028cc3 0x1a1e0c3818b09a1 0x5141f380530849)) (q (w 0x18de28686368d2f 0xe2a34cc1b10559 0x7540c8469b81a2 0x1a7e17383888d3b) (w 0x44e08983430b35 0x96a2cdc26504ed 0xaac21845ff8bfe 0x1a8621982f70a8a))) (q (q (w 0xe1a26dc21d09b5 0x46419746a383a6 0xed2197c31b063e 0x19c40c840f981f2) (w 0x141c33a8190876b 0x15a61b985688ce3 0x54a2ffc1c50bfd 0x88c26d4125824a)) (q (w 0x19d60cc81ec89b7 0x7c228dc32d0a35 0x85c12e46a58392 0x1aa60e9830c8d4f) (w 0x168a355c1bf03d9 0xac430241fd83fa 0x6422d1c1910402 0x1ab616d868f044a))))) (q (q (q (q (w 0x18122b5c1d30ad5 0x15ac2b046af8d52 0x1ac608a81568ad7 0xd72359c20f04b1) (w 0x84412c46b5865a 0x62c17285188d6f 0x26e051809a8d73 0x175235dc18b05d1)) (q (w 0x181235ec1ed038a 0x13440da81ad0bea 0x10a421786870576 0x142613185088d7f) (w 0x44c215864d0d7e 0x7b403284e48c9b 0x1a1c15d819703e6 0x10a421781130856))) (q (q (w 0x175235fc26309a2 0x10ac18b85a50bfe 0x175621d836f0226 0xdbc2ea81990d79) (w 0x9dc13184d10876 0x10bc34382bb0c9a 0x1756089842b0852 0xc4c076864b084d)) (q (w 0xddc334464b8562 0x1a1c15d81c503da 0xcb41b78429085e 0xc6c115835c86ef) (w 0xa9c17b827b052a 0x10cc15686110862 0x192c21c832d06ee 0x13442ea86bf085a)))) (q (q (q (w 0x193413b825f04c6 0x44c21586870576 0x10ec1b78429085e 0x10ec1a186628457) (w 0x8ae115843707fe 0x17a41bbc26304b5 0x18bc35083a487ff 0x934172830d0556)) (q (w 0x1a1c15d82510bd2 0x10ac1158429085e 0xcf430645d58226 0x1464174808301a2) (w 0x142c13285e90c5f 0x8ac132866504ee 0x10a421786870576 0x10c2325c1130856))) (q (q (w 0xe9405182f7054a 0x6d40d685430206 0x142c28c84d105ce 0xa141b9864b0baa) (w 0x19942198277086e 0x1a1c15d822b04ca 0x44c2158429085e 0x7cc32982588867)) (q (w 0x9dc2198279035a 0x1a1c15d822b04ca 0x10a421781130856 0x8ae1b383868227) (w 0x10ce172866b0321 0x862268c3ab084d 0x31412c81570096 0xec421a8315019a))))))) (q (q (q (q (q (q (w 0xe341c3836b084e 0x182412d81d30386 0x17a4126824f04f2 0x994217842904a2) (w 0x70e08984d10876 0x10a413c84330ca1 0x109a13cc265085e 0x70c18ac439075e)) (q (w 0x73c12d41c38226 0xeb421a44338bd2 0x6c4219843904f2 0x134421d82650386) (w 0x70e089842f0852 0x99413cc4d10875 0x70c089843384ee 0x9e613c811289a3))) (q (q (w 0x44c2eac6550869 0x14cc34b82328c97 0xdb40ca820b0242 0xb9c182843104b2) (w 0x19c41a2860d085a 0x8141038335068e 0x9e4132864b0a1a 0x10ac0e1842f0852)) (q (w 0x9e6089831509a2 0xc5621982030ba9 0x9e2217c2650bc5 0x44e08981c3062a) (w 0xb941c3836b0619 0x9e61cb851a8387 0x1b218ac0b30589 0x1102219c01f0092)))) (q (q (q (w 0x71c268c44905f2 0x2f40aa45d58396 0x19360a1844e8c97 0x55a329c0bf02ad) (w 0x3f40b846558186 0x16061b885808cc7 0x1a5e116820b04b9 0x554350c11d02ad)) (q (w 0x3c005840e8d7b 0xd841f446bf888a 0xcb41c98245087a 0x13dc2288251089e) (w 0x11340d882f30896 0x111c17c84490696 0xa92360c1b505fa 0xd2c26f828501c2))) (q (q (w 0xbec17b8425088e 0x10fc27b84490a86 0x6b40da8187088a 0x1b0e36084410362) (w 0x26e00d80e10135 0x1a62362c5f50881 0xbdc22584470d86 0x1b04362844905de)) (q (w 0x3e234cc1ad0362 0x13f40f940f581ea 0x112417c844105f6 0x1afe00286be81f3) (w 0xa9c1c982450d69 0x1ab428386b88d6b 0x2641dc840e8d83 0x175416582a50136))))) (q (q (q (q (w 0x644111821d04ae 0x1ad4189830d05ba 0xbf41808447084a 0xd643608451089a) (w 0x10fc222869901f2 0xbf42238345089e 0x95e07c85f50882 0xd2c22382fd0d89)) (q (w 0x110212bc25701f2 0x642165c2f30d56 0xbcc22082cb09b6 0x1a6407c82570896) (w 0x96a07cc43f088a 0x73c21f8445098e 0x131c12c425781f2 0x95c0c8821d01f2))) (q (q (w 0x3e621f84450d32 0x39a12bc0bf02a9 0x27c07542cb81fe 0x4741c542dd8b9a) (w 0x136e01180ea898f 0x19aa1bbc3770321 0x10fc0c882238446 0xdda2eac699088a)) (q (w 0x10fc2ea818b037a 0x17a21bbc699088a 0x111a2eac24f0c6e 0xddc22082fd068a) (w 0xa7413a830c8c6f 0xbf422382f30896 0x3e607c83770882 0x113419683610879)))) (q (q (q (w 0xb6c228834b07d2 0x112c31b844f01f2 0xbf41798449088e 0xe4c1bb844105f2) (w 0xf40f940f9848a 0xb40dd81e2853b 0x8c402880670d2e 0xd8607c8245032a)) (q (w 0x6b41bbc0210a61 0x1104292829d00ce 0xe8c1b0463789a6 0x137c0d8837686c3) (w 0x1104292863700ce 0x111421f822906c2 0x9721b0c2930446 0x8d411d82390842))) (q (q (w 0x12c32981cc8473 0x94c12c825b030a 0xc401b84ff04e2 0x8ee1118067007a) (w 0xb2412e80bf0399 0x13fc023804902ae 0xdde01e8031006e 0x9c412c83b90431)) (q (w 0xd2c1a2823b06ee 0x8e42218361088e 0x134c0b384450446 0xa0419583568473) (w 0xa0622286be8477 0x111a1b0c11502a5 0xbbc17b844b04fa 0xdde151809e84fb)))))) (q (q (q (q (q (w 0x392210c0a9013d 0x33418846378126 0xc84110833c8d2f 0xe8c1ca816e8d33) (w 0x1ad628382588d57 0x19a162c2d70589 0x4f40b746bf80ae 0x1b0e08e81628d83)) (q (w 0x11c03846c5819a 0x96c10f869c8d8f 0x1b260d5869d84ba 0x5ba365c0bd0d19) (w 0x1b361d183950b2e 0x1b3e037806d01d5 0x1b460bc817b0639 0x1b4e2f2814b0025))) (q (q (w 0x7c236ac51502e5 0xb52364c1f50d92 0x5742c046d7838a 0x1b6e07886408db3) (w 0x1b7608b811f0711 0xa5a14cc08d0531 0x36236fc08d04f6 0xe0c33040d9805e)) (q (w 0xbb606882ec8cc3 0x19a370c0f101ad 0x1a140a946e38092 0x86410f825a8d0b) (w 0x2402f46e584ba 0x66c2ec46e78002 0x18140d781f28bb3 0x196c35a46e98402)))) (q (q (q (w 0x196e2ad818704ce 0x1622375c2010a61 0xe42a5458980a6 0x1bb607781708a97) (w 0x14c2377c39b0cad 0x6b429846f1835e 0x1bd61d183188de7 0xe5426a46f7827a)) (q (w 0xac418644d58746 0xb4c0e982d48df3 0x134c291843c8df7 0x148e16f82d289a7) (w 0x78a37ec3b10971 0x1bfe24084a5032a 0x1bec16982ed02a9 0x2c002841885db))) (q (q (w 0xc442254701893a 0x1c160fb81f90e07 0x14037806d01c9 0x55a383c0890016) (w 0x3c383470980e2 0x1c2e05a81548e0f 0xe341c482270679 0x1c3e00785028e1b)) (q (w 0x116405a80bd000a 0x14005870e8e23 0xdc281470f88b2 0xc4c0eb855e8e27) (w 0xc43894715861e 0x1c5e025825c8e27 0x1c6622d819508ad 0x118a38dc5cb02a9))))) (q (q (q (q (w 0x4840a8471d84f2 0x2ac05280e482a3 0x1c860b081548e3f 0x974164803d0399) (w 0x17862f0833c8e47 0xb4a34dc69b070d 0x19a171c0b705c6 0x2d438d4725806e)) (q (w 0x46e08d81508e37 0xc4a0a8c5e10675 0xb6c187433b8a1a 0x97416481cc8bc3) (w 0x1c92393c04b0593 0x1c8c35f472980b6 0x156c394806f042a 0x522395c0bf017a))) (q (q (w 0x13fa0a4c355068e 0x34c01b871302ca 0x1c3c0b3853289ff 0x1c4e00e80668a67) (w 0x1c4a396c03f00cd 0xcb41ee471380b6 0x45c0ab472f87c2 0x110c0b4842c8e63)) (q (w 0xcc619883888e67 0xb2239ac1d905d1 0x59422347378092 0x2fc16a473988b6) (w 0x1cf600f84e08e77 0xd5a11dc34b0475 0x1cd41c5473f854a 0x2fc38a47358712)))) (q (q (q (w 0x264074474181ca 0x6400f80e88e87 0xe36283838c8e8b 0xc3a3a3c0b70a45) (w 0x143415647498156 0x9da156c1870302 0xc141c3474b8a1a 0x1d3e0e281f08e9b)) (q (w 0xd5421c82470859 0x1d4621283e70692 0x1d4e1f4835507e1 0x1d56227824707d1) (w 0xafa3abc03d0411 0x91c20f41b38366 0x62c10442bf87ca 0x9c0724759830e))) (q (q (w 0x2a4074475b81d2 0x61437440a9815a 0x1d7615987148dd3 0x44403380e302ad) (w 0xc429d475f80aa 0x55405e86c68a77 0x59422b476182a6 0x2fc30947638886)) (q (w 0xa160bf82848ecb 0xf1a143c28b050d 0xa2c14143c78516 0x33e06784128507) (w 0x1982209c17d0865 0xa3c1754433844e 0x8e60b2823885d7 0x16f2011c02306ed))))))))) (q (q (q (q (q (q (q (q (w 0x80437c4377801e 0x146e1d3851a8403 0x134a2c0c3a90b01 0x3e413e44ff89fe) (w 0x15261d3854884fb 0x1a722dec3730ab1 0x59436d46618ab6 0x1b6e0b386e08d3b)) (q (w 0x1d7232dc18f0cb5 0x61432246e180fa 0xdee1d5837a8c8b 0x35a133c2670d65) (w 0x594320475d82ce 0x18f6177863c8c83 0xdda271c16709c5 0xeb42de43778112))) (q (q (w 0x1b2e00486ca8b7b 0x18f234ec3b10d39 0xec4271463d86e2 0x1d9e06582e889c7) (w 0x1da615083270b49 0xdea33fc3230cfd 0xbc4310476b82ba 0x1db6132825a8c43)) (q (w 0x1b223b7c25f04f1 0x6142af4771838a 0x1c8e39180668ee7 0x1bae2fc86eb0639) (w 0x1dd6146828f061d 0x1dde24381950955 0x27603f83530139 0x15ea15ec7730579)))) (q (q (q (w 0xe8c30b47738056 0x1de602a806e8c2f 0x9da30ec3a30c39 0x61c0c5821f0412) (w 0x1dee01c85d88413 0x1df602a80590d9d 0x1b3a3bfc03b0b09 0x3c20f4781801e)) (q (w 0x1e0e24f80050016 0x72600081c90af5 0x12523c2c1c70d91 0x1aa23c3c491065a) (w 0x54434f4789839e 0x91c30e415185ce 0x127419684a08c3b 0x42c1bb469f893e))) (q (q (w 0xf740fc84828f17 0x12e419684b48f1b 0x1d563aa84428f1f 0x160238bc71702a5) (w 0x1aec19e458182ba 0x55a35dc7350e1a 0xaf438a47358222 0x15261238548857b)) (q (w 0x7142fa8179034d 0x10cc138836c8f23 0x16f41a583f88f27 0x14122dec3f504be) (w 0xfea3cac3ed07e6 0xab41fb85bd068a 0x6441fe81990bea 0x1e54130826304ca))))) (q (q (q (q (w 0xfaa2dec3ed07e6 0x168c1fb80f30aea 0xe8c1ca83ed07e6 0xf0c01e83e707fa) (w 0xf3c358835681e7 0xfac077875d0166 0xf9c1f283c301e6 0xe7c016803d0072)) (q (w 0x15d60ae866281e7 0x1ba41fb83c307d6 0xe540e281c701e6 0x6441f185bd0746) (w 0x98c1f683f304c2 0x1bb2079c26507fa 0xf9c1e183eb02ba 0xe8c1ca80f30bf2))) (q (q (w 0x3ce13283fd07c6 0xfec0a981590a35 0x71c00c86c7068e 0x97c0f681f309ca) (w 0xd341fc826507fa 0x9840c880f3032e 0x3ce13183ed07e6 0xfac196876b07c5)) (q (w 0xfec1cd834d07f2 0xe8c1ca857489cb 0xfcc28280f28a37 0xcb43b540f387da) (w 0xfc41a384e487db 0x15d60ae86cc89cb 0x9bc13284e507f9 0x3ce12f80f307de)))) (q (q (q (w 0x139602a805907c9 0x3c00580050835 0x1403745bd8932 0x1420a46cd801e) (w 0x1bb623d800f0016 0x1e5623e808d0881 0x1e5e17f82fb0945 0xefa31cc27b0c71)) (q (w 0x125c005800f000a 0x1c0600787008f33 0x117a3cdc08d0b11 0x11fa260c5ef0982) (w 0x12da2f7c30105f6 0x7823cec3b1075e 0x29a3cfc19505fa 0x24407440a78106))) (q (q (w 0x1e863c3835e8123 0x5523d1c0d102a9 0x85c12c47a58186 0x1ea601a80e68f4f) (w 0x16423d5c1c703e1 0x14541d945918686 0x3fc1db47ad8926 0xd0c28a47af8202)) (q (w 0x1ece0fd86448f63 0x10823dac6790a0d 0xbdc24547b78036 0x15b628a856c8f73) (w 0xe923ddc2b10675 0x1eb422b47bd85fe 0xbfc1a5848a8f5b 0x136604684d88f7f)))))) (q (q (q (q (q (w 0xc4a3e0c2db0621 0x16ac36447c38406 0x48c09083888f8b 0xe260e086708247) (w 0x1d723e3c2b50321 0x1504251475d805e 0x4fc0b744e789ce 0x12bc17c84828a83)) (q (w 0x1f2e05a87148f93 0x58a3e6c0ef0b61 0x1f3e0a981570192 0x1d0a3e8c03b01d1) (w 0xdbc25747438076 0x57420147d386e2 0x1f5e06881628fab 0x5543ecc6c302ad))) (q (q (w 0xec07547db817e 0x1f7e01d85cc8fbb 0x1f8617c82ef0901 0x1f8e18082ff08f9) (w 0x182a3f2c37108a1 0x4f41e147e7827a 0x19341f447e98796 0x17c41f5464d8b2e)) (q (w 0xbe41fa45978b2e 0x2ec29145f187de 0xfac0b383e68fd7 0x22400586cc87cf) (w 0x16be17f85ae8d9b 0x1fb623f83730905 0x1d72380c49d0e01 0xbd4240475d81de)))) (q (q (q (w 0xb3433d47ef8602 0xf323f8c02b0cf7 0x12623f9c455005e 0x59c28147f586e6) (w 0x57425c440d881a 0xdbc24847f78812 0xa660ca82988ff3 0x1fee005878b0d01)) (q (w 0x1ff625c83710959 0xa06140813f0f05 0x2c002800f0839 0x12441b9848c8fff) (w 0x200e1b984b29003 0x12923ffc49b0ffd 0x200c25e4805832a 0x89c19f47d38fa6))) (q (q (w 0xde61968378867f 0x1302401c36f082d 0x62415644c181a6 0x1e7e137879e855b) (w 0x54a322c1830c89 0x60c3d94807808e 0x13360b384cc8307 0x54229fc7750a7d)) (q (w 0x87410441518106 0x1ece0c387ba8413 0x16ba3ddc1670f99 0xc043ae45af82d2) (w 0xa6617e82988ebb 0x5b2278c77509e1 0x5942d8416d82ce 0x1ece0c087b28b63))))) (q (q (q (q (w 0x16c23ddc3af0f75 0xa437245b1875e 0x1de602c87788f9b 0x86410f818b0d25) (w 0x156420c46938592 0x107c20d841d0a02 0x202606586cc8ab3 0x1f32405c0c70189)) (q (w 0xd4c265480d8012 0x47404e81388997 0x203e0fc879e813b 0x147a408c2650a25) (w 0x4440384813811e 0x129417e8480902b 0xbdc25344c5898a 0x1ee42464817895e))) (q (q (w 0xaf615e853e8f73 0x12fa40cc36f0971 0x207625d881b86de 0x1041af806306b9) (w 0xbe423e404183f2 0xd76132866480c7 0x1d6a40fc0b50d99 0x50c2714821811e)) (q (w 0x208e281841d07ca 0xf96281814307c9 0x4e2412c1c704b5 0x1d7e08880550ebe) (w 0x1072413c0bf05d9 0x10d2414c75f0a42 0x1fea21ac45f02ce 0x1c42415c15502c2)))) (q (q (q (w 0x1b3a416c1570d02 0x2f40ab482f8da2 0x20ac05c87fa9063 0x54c088806e8173) (w 0x1fd424e47fb82aa 0x185606086148feb 0x55a415c0bf0e69 0x20d6038883380de)) (q (w 0x20de22e837308c1 0x69241cc03109d5 0x15428b483b8356 0x20fe0e2857a907b) (w 0x1c204ec5650139 0x2fc0ab82d502f6 0x3b427848419056 0x191c0c8484382e6))) (q (q (w 0x208608088208c8f 0x2116080808f01c9 0xac423c0090dc9 0x156c0aa87fb1093) (w 0x213632587fa9097 0x1ed2427c0710d09 0x61c2b547b5870a 0x47c2634851831e)) (q (w 0x148428b81cc823f 0x1c6638c8454898f 0x1252031c0630945 0xdcc1fc47f98ff2) (w 0xdcc251485387ea 0x40418944a3894e 0x215e0fe81ec90ab 0x18c17b82fd08fd))))))) (q (q (q (q (q (q (w 0x444314804c80c7 0x21660dd8598809b 0x17a242dc1ff04ed 0x19842fa485d837a) (w 0x43494661838a 0x82410c485f8006 0x218e0a184cc90c3 0xe54137848507de)) (q (w 0x124c431875290cb 0xdc050860110ca 0x4a41ca85fd00ce 0xff2300c0590692) (w 0x19a3a9c4bf09aa 0x16430088658072 0x3ac055881e8c03 0xf6c2b3481f81d2))) (q (q (w 0x18061aa860090cf 0x9da417c03d105d 0x44434248698a0e 0x964106862e90d7) (w 0x940dc462f84ca 0x1bba15cc2b9004b 0x91431846ef8416 0x5e40bd81ec8c63)) (q (w 0x188613d862090db 0x20c06885c70c19 0x199c2e3c2650ca2 0x199e28482650ca2) (w 0x79c37186cf109d 0x144412d8259038e 0x199c300826504ee 0x7fc2988661069e)))) (q (q (q (w 0xd3c300866704ee 0xd241aa82650a26 0x199e0e9825a8cc3 0xfa26ac4d507dd) (w 0x72c2bf83b91082 0x171c33382e910df 0x198412d85a50ca2 0x21c6300834f04ca)) (q (w 0x73c3ac886f0d29 0x96c2d2887104ee 0x18041a782650cc2 0x124c13784848cc3) (w 0xd541a486608eb3 0xefc31884188cc3 0x1406280841d083e 0x180428083cf0771))) (q (q (w 0xd3c2d286610bfe 0xafc2b14501904a 0x13ec20f83bf07ca 0x79c1dc42bf883a) (w 0x140413b82bf04b6 0x156215fc601104a 0x19a1f2c39b072a 0x19842ff8055079e)) (q (w 0x1b92280c34f0b4a 0x180428083e5038e 0xd3c2d286610bfe 0xafe1aa82bf04be) (w 0xd3c1f2c86104b1 0x73c3214501857e 0x13542424559830a 0x1e1c02044d584de))))) (q (q (q (q (w 0x124c23c83f10552 0x17f407e84d50916 0x154033802d0142 0x180c330834f072a) (w 0x58c42544d5857e 0x9cc15c807f00fa 0x6a4330834f04e2 0x140413082630322)) (q (w 0x180426a857f001a 0xd241aa82bf0aba 0x92412586468573 0x15ac14686ae8493) (w 0x181414685ba857f 0x80c126824889ab 0x186c2ab81388493 0x86402582530a86))) (q (q (w 0xa7403282590446 0x178c37985c703e6 0x80c30082650692 0x20d2280c2b9069e) (w 0x13540c086e9079e 0xd242c181830c02 0xf3e15c82030a02 0x2ec425809d02c5)) (q (w 0x20fc37582d500ca 0x18041e785a5038a 0xd5428082b9069e 0xa34147830c879f) (w 0x96410e869489ab 0xd241a786b90d5a 0x157415c82650a22 0x214434a4501879e)))) (q (q (q (w 0xee4415803e8ac7 0x14042b181cb0afe 0x18041a7825b0692 0x1562280c3cf0572) (w 0xd2412d85010316 0x442bf450184e2 0xbac1884559801a 0x2d406f882b0ac7)) (q (w 0x4440338157007e 0x994300857f00aa 0xf3c15c850104ee 0x15ae09b81568a03) (w 0x16ee3e6802b00ce 0xd3c28080090dca 0x1adc2dd857e8a03 0x1404286826104b6))) (q (q (w 0xd3c30085590aba 0xae61aa83cf0572 0x1a921e7c17b10b9 0x85412c45018066) (w 0x16ee18c83c48ab3 0x9342e781d70ca1 0x171e10682ba83af 0x18ba15cc3530571)) (q (w 0x17fe28685190c66 0x17de2e782350bed 0x12b425a878f0cad 0x211a300c39b094a) (w 0x9540f74605838e 0x136608384d883df 0x9620a0c1410de9 0xf1211ac271046a)))))) (q (q (q (q (q (w 0x9da30dc409099e 0x1a7c1bd462f846a 0xe6c250840702ba 0x156c0c846318142) (w 0x98c130834d0c62 0x8d42cd862f04be 0x17ec2e28642846b 0x121a317c2350aba)) (q (w 0x19ac317463184de 0x15742fd85c504ee 0x133c1f0462f846a 0x18ce15c8451027e) (w 0xae41d1864d0631 0x102a32bc0a10c87 0xf12330c4bf0c86 0xe6c39783e10ed6))) (q (q (w 0x10a420888228d4b 0x440bd86d108ea 0x18bc0038179001a 0x128437b84068823) (w 0x166c20885c5088a 0xae413b80a101e6 0x1bae37380668823 0x104411a866b04a5)) (q (w 0x18be317886d0b8a 0x94a335c21d0d69 0x8d4208862f031e 0x10460d78842846b) (w 0x159a317c66f086d 0xdea2b3c2b90c9a 0x3bc21d85350c5e 0x97401585950ace)))) (q (q (q (w 0x16c1208065106a 0xae4352839b00ae 0xc401b88348acf 0x19340a5862e8cdf) (w 0x1704337835f0572 0x1a942b38243042a 0xae4326825f072a 0xd340d786610acf)) (q (w 0xd441258181054e 0x16542ce88348b83 0x15c02d824100ca 0x854164459d8572) (w 0x167403380310cde 0x170430888670302 0x284326859b0312 0x92c13b83510572))) (q (q (w 0x16fc41a459d846a 0x90602b805b0482 0xdc10a84110485 0xe8c1ca80670cde) (w 0xd4412581870302 0x159a208c2b90c9a 0xfc0cf80150b92 0xa0c1a880670b56)) (q (w 0x9dc2ce8241069a 0x604125859b0142 0x19b43c7419f846a 0x170639581548acf) (w 0xdee1cd837b02b2 0x159c1bd866d0971 0xd34352819f0822 0x97c079859d0482))))) (q (q (q (q (w 0x92c2cd80a104ee 0x166c33082350302 0x67e11a824b0142 0x28432684cf0bf9) (w 0x18c424a42418572 0x1046267860286f7 0x100e202826f0805 0x2840cf837b0c86)) (q (w 0x12c329803e8acf 0x96419085b68b3b 0x193413283a3072a 0x10422dbc2b90142) (w 0x16dc328869505b6 0x19342fe8187030a 0x166c13282b90142 0x67e0cf82350ace))) (q (q (w 0x186a208c3a30765 0x52c21d45678c86 0x90c12a82768b6f 0x92c0f681f300ca) (w 0x92e11a819f032e 0xae4050864d0d55 0x14d40a583c48b93 0x1ba401e85c902ba)) (q (w 0x99415c80a10c9a 0x1da0a5c235033e 0xb7c12e8103042e 0x6640d7866909e2) (w 0x7142fa85010bf2 0x67c3bd81870302 0x16dc1f04501846a 0x1404374814b007a)))) (q (q (q (w 0x284326819f046a 0x19a0a5c2650572 0x193420845018d8e 0x1fda208c2b90142) (w 0x5741e280a10cda 0x52c07984110142 0x3f43a9441184ca 0x52c20883e10972)) (q (w 0x102a0a5c2650142 0x52c22784bf0aea 0x52e15c80a104ca 0xe412c82170da5) (w 0x209413b81ad09be 0x6240c381810296 0x284326819f046a 0xab4170414b8572))) (q (q (w 0xe540cc85f5053a 0x19340cf82350746 0xd5c13282b90142 0xab612582b90296) (w 0xa9404d854305c1 0x28432683a3072a 0x137c14281b50572 0x6040c48187035a)) (q (w 0x6b42fa829d06ae 0x8d40a582ad04ee 0x26e15c824b033e 0x1b020a5c64d02e5) (w 0x9bc220419f82ba 0xfc211ac2b90886 0xc62125c3ef04de 0xd0c04d426f827a)))))))) (q (q (q (q (q (q (q (w 0xdec0cf8234855b 0x3cc13283470806 0x28404d83a3072a 0x8640258550833f) (w 0x92c127813d04b2 0x67c3158277046a 0x28404d83a3072a 0x13542d1419f855a)) (q (w 0x58c09087928633 0x145c02381530e36 0xa740cd81af0d9e 0x160c13282ad007a) (w 0x67c436809b068e 0x21b418c886687df 0x67c132826304c2 0x112a205c0a10136))) (q (q (w 0x114422484010db2 0xae41ca840b027a 0xc64079825f0142 0x994131826110da) (w 0x145a079c09b033e 0xa741f785310042 0xd141a3819f01e6 0x1e4c38b40f38136)) (q (w 0x1ecc065806f0aae 0xb5416881af09aa 0x197c3c885f90c5a 0x21b407981c50bea) (w 0xd1c2c18287068a 0xab404d826504c6 0xb6416140f3833e 0x144c24b849b082e)))) (q (q (q (w 0x21426a8499093a 0x6ec1e780870102 0xe6c1cf834504b6 0x3cc13b819f055a) (w 0x67c07986650136 0x3ce1cd876a8137 0x67e1ea866d07e5 0x5c409e815d07c5)) (q (w 0x3f41d18395099e 0xb0e05e82dc855b 0x3ce12f80f3080d 0x8342868601096d) (w 0x9cc28882590416 0xb661a8834d0136 0x125c07986ef04b1 0x1264250849d0d3e))) (q (q (w 0x2841a6835105b2 0xae4326856681e7 0xb6605080f30606 0x3cc16c8633097d) (w 0x75c2ff40f38142 0x144c12c8213041a 0x26c07982650a22 0x11c40c840f3868e)) (q (w 0x9cc04d41d78936 0xc66014806685b3 0x217c372857f00be 0x1acc07982b90d6e) (w 0x15742fd850d05b2 0x180a1cdc0f30136 0xe6e079839b0482 0x10241fb86f70141))))) (q (q (q (q (w 0x14b410182b90896 0xe6c1cfc1db0136 0x192411086b487ab 0x126c23881d707aa) (w 0x7fc10181fb05b2 0xf0a1eac09b0736 0x67c0c843ef855a 0x2441ed419f841e)) (q (w 0xe540d98173015a 0x6421f9c09b0746 0x67e107819f093e 0xfcc0cf82850e7d) (w 0x28402f84130c9a 0x79c0f280670dc6 0x2094288825904b6 0x7ec16c80f30572))) (q (q (w 0x26c1cd81ff0406 0x1b9c18c419f87aa 0x73c18cc1cd03cb 0x26c15c827304b6) (w 0xe6e1cf80f381e6 0x4f41d182ad0b75 0xab61cd80a107de 0xab41e5851b0801)) (q (w 0xab61cd80a10572 0x11441f0867707f9 0xae4050839b055a 0x80c0ff83b4855b) (w 0x67c289809b03f6 0xab407982650a22 0x1d640a0823481e7 0xd341bd84030142)))) (q (q (q (w 0xb820a0c34d0496 0x143414182ed017e 0x156c04d83a3072a 0x15ba0cfc20d01e6) (w 0x67c0438085022e 0x85415c80a10c9a 0x195c201419f84b2 0x50416c819f06f6)) (q (w 0xdec13784028283 0x2841a382350496 0x2192050c3a30282 0x171412d414180b6) (w 0x71432f817f0516 0x7fc10181fb01e6 0x1432050c09b0142 0x144404d85b90666))) (q (q (w 0x28407982650a26 0x180c1a182408137 0x1a3204dc34d0136 0x83410a8519059a) (w 0xae41a3825b04b2 0x26c050826501e6 0x175c2dc8860833f 0x7ee050826501e6)) (q (w 0x7ec001859d0771 0x994079867d04b2 0xd7404d819f0142 0xe9404dc0f30142) (w 0x3ce2cb843c8143 0x67e3f082f30959 0x11720fdc05b0d8d 0x176a11ac45505f2)))))) (q (q (q (q (q (w 0x67c23f41d583aa 0xeac22f42418fc2 0xebc242424b8752 0x1e7422f426f88aa) (w 0xb6c33c42ad8a5e 0x12fc1d784648573 0x1f5424342d98a52 0xf5c04683ca85c3)) (q (w 0x43c05a83768667 0x17b21bdc15502a6 0x404048439589d2 0x92c37e84648737) (w 0xe7e05e806e8497 0x112a1d1c5a702dd 0x3621d2c4a5011a 0x12c206cc3cd0982))) (q (q (w 0x12ca1d4c48505f2 0x8b21eac48705f2 0x26c118422d8136 0x8ce04d82328463) (w 0x77a117c09b045d 0x26c0f041df8136 0x77604d81dc83c3 0x17420f1c09b03c5)) (q (w 0x26c26143d78136 0x44e04d811287df 0x18f21f9c09b0dfd 0x26c2b444038136) (w 0x102e04d854c880f 0x1ef2208c09b09ad 0x64075409b8136 0x12fe088813500e2)))) (q (q (q (w 0x1182261c1c30bd1 0x99425ec4bd0756 0x1712267c2510bc6 0x1aa226bc473093a) (w 0x146e10185e906d2 0x69c28d84d70bc5 0x12741a38345099e 0x166a267c20308e6)) (q (w 0x11cc43444d784a2 0x135c28384c3093a 0x130e25e8473093a 0xb4017881f0225) (w 0x48438080a50f3e 0xe2c18282e706da 0xd641cb8577070e 0x129c0fb8483093a))) (q (q (w 0x133c2838335068a 0x143412783dd040e 0x12f42618473093a 0x1c6414a845a8987) (w 0xeac22b42958726 0xeac21e44cf892a 0xeac1fe44d788a2 0xeac22d451b87d6)) (q (w 0xeac22c45298956 0xeac22944a18942 0x14c118447788ee 0x14be0c982308a5b) (w 0x1152298c5110e95 0x130a2a6c4870756 0xeac25944c38686 0x15760dd81dc8aa3))))) (q (q (q (q (w 0x6e2012c1a90049 0x77a2b3c01d002a 0x6c04f45698376 0x654296456f81ce) (w 0x15fe2ea836c8aeb 0x160e07287b701cd 0x167610382050ce1 0x2822d1c2e70d2d)) (q (w 0xc0405045a785ea 0x16ee17980a08b6f 0x59c20545c98906 0x17460fb82768817) (w 0x117a2eac8170141 0x9943e745db901e 0x7860fc81e08bf3 0x1594426826502c5))) (q (q (w 0x4cc0ab45fb84b6 0x29405580e88267 0x11c0ab85650e22 0x17f602a806509a6) (w 0x17143c981af0539 0xd0c22984590a0a 0x118413c84f48bff 0x17fc231823b04f3)) (q (w 0x2d40ac87370c0e 0x55c0a9825f017e 0x24114845304b2 0x1542698049008e) (w 0x45c3e745fd8bfa 0x964110807f0c92 0x80c139850f020a 0x1c6c0ed877f0a12)))) (q (q (q (w 0x1b2c281874509fe 0x8a4365869309a6 0x143a2ffc4d30bfa 0x76c3bf82730d66) (w 0x17f428185ff09a6 0xd2c38c82328a1f 0x82c2ff80510452 0x2a287c50f0592)) (q (w 0x180605e871b0b9a 0x143c05e8157021e 0x13fc26984590bfe 0x43c005450f8bfa) (w 0x173400f806d0d12 0x138412b86530e36 0x134c27f850f017e 0x143e2fe845308b2))) (q (q (w 0x8a442345ff869e 0x143c2fe80590a06 0xac2b545ff8bfe 0x17f402c85030bfe) (w 0x1f34038450f8a1e 0x212c06481570222 0x2ec29185da8bfb 0xe42118693079a)) (q (w 0x114c2fe80010006 0x143c033802d0452 0x148e1a985a508b6 0x16cc1f2c26507c9) (w 0x16940ab810b02c6 0xe4349852306a6 0xc000850f00ce 0x17841f245ff8452))))))) (q (q (q (q (q (q (w 0x155c0a680b102c6 0x53c09c83490aca 0xdc00d85230bfe 0x143c03380390d26) (w 0xf9611480030002 0x99430685d704b1 0x96c0dd81e28aaf 0x143c033802d0742)) (q (w 0x118c196804083c7 0xad415b845f0982 0x9cc2e281b9054e 0x155c23281e304e2) (w 0xf940a9878b07d6 0x108c38c83cd084e 0xe401b801d002a 0xe5c22984590006))) (q (q (w 0x143c033802d0452 0x56291846106a6 0x1d7a020c7cd0a05 0x1320f1c09d0aca) (w 0x146416681d3098e 0x96c12c86b7008a 0x78c1a4816304ca 0x212c020811102ae)) (q (w 0x19c1148523002a 0x1d2a00ac34f0a1e 0xac41b4819103aa 0x1164407845f0e2a) (w 0xf34292802d08a6 0x145c01882c90422 0x19c00a84ff09a6 0x74c18740418a1e)))) (q (q (q (w 0x1ed4159825b0d2a 0xd5c020882d0bb6 0x37c1648211042e 0x55c0a98653016a) (w 0x13fc016845308b2 0x134c1e685170062 0x54292822908b6 0x1b0a020c50f00ce)) (q (w 0x95c16980d1070a 0x169412c82c9017e 0x13fc02081150096 0x134c28b80670062) (w 0x1c72020c50f002a 0x96412f84f5068a 0x1ac40ac804b08c2 0x13fc05f82570ca6))) (q (q (w 0x143c033801509a6 0x56413c40458082 0x12c1a2846302a6 0x145c01882c9042e) (w 0x143c033804509fe 0x97c020801509a6 0x11941bc845e809b 0x74c0e785190622)) (q (w 0x118c026825b0d2a 0x118406f8159068a 0x84410b815702a6 0x11422e82c90096) (w 0x13fc01885170082 0xe5c033801509a6 0x562878229073a 0x115a020c80f0799))))) (q (q (q (q (w 0xbb2022c01506aa 0x1c8c026c2d305be 0x85412c82650d86 0xd34365868903f6) (w 0x1cac0aa81570506 0x134c00a845708a6 0x20ec13b4015808a 0xc6a022c3510486)) (q (w 0xf3c16c41158722 0xd140d341d58942 0x814128824d03aa 0x128416c84770bd2) (w 0x11dc1ff41a78496 0x18620eac4a105b2 0x130c1c984b304f6 0x74c31187770956))) (q (q (w 0x11dc2f4820503aa 0x934267824b0942 0x17a430481a705b2 0x69e25082d908ee) (w 0xb6423b86090bd1 0xa9c14a41d58942 0x1714126825b0d5e 0x11dc2f4820504a2)) (q (w 0x117422d827b0942 0x130c0d383ab03aa 0xb641a282d90496 0x128423b85e90a12) (w 0xcfc2bf41a785b2 0x19ca0eac07f0156 0x7143a782d501be 0x1f0c308847703aa)))) (q (q (q (w 0x12842f183450b4a 0x80c16c84c3062e 0x17120f1c24b034e 0x11dc2f181e30562) (w 0x69c16c824b0942 0x8cc029851a83c7 0x8c0dc41fb89ae 0x40a00bc09f002e)) (q (w 0xb7c0ea801709c2 0xac437c87b30692 0x9dc1a284770b8a 0x69c26183170942) (w 0x117200bc2d90496 0x184415386390aa2 0x14a40f1854d099e 0x130c2508277068a))) (q (q (w 0x27e16c824b034e 0x1ecc2b381d50049 0x27c00b85c50562 0x128423b8277068a) (w 0xb6412584c3062e 0x14a200bc1e3034e 0x1e02012c195068a 0x7ea005c00b000a)) (q (w 0x171412c820b0692 0x11dc10384cf05b2 0x9412580170942 0x78c2a684cf05b2) (w 0x10ba00bc2d9068e 0x80c26a886d0492 0x5c1a88347055a 0x11841d784ba804b)))))) (q (q (q (q (q (w 0x5c21782ac813f 0x193c0008772834f 0x80c26a41d5818a 0x7ee2b780e483c7) (w 0x81615980ab0625 0xed2103c07f0209 0x144428981ff0cca 0x5c13282770306)) (q (w 0x960d38025068a 0x69e159820506d9 0x9600b842f0049 0x1da0ffc2510559) (w 0xf412c81030c52 0x61c26f85430ef6 0xc3417381810312 0x6b42fa81ff036a))) (q (q (w 0x9400b82650362 0x12c41d7845c80ef 0x1e0c1d7870e8363 0x215c0e38076840b) (w 0x61c0c481ad03fe 0x64203bc0250302 0x1dc01281e30cd6 0x1de0de817b002e)) (q (w 0xab413285130bd1 0x940bd81bd00ee 0x1db400b4025802e 0xebc2814025804a) (w 0x114c0c84077883e 0x6060eb83b108b2 0x123a08ac27b0229 0x115a0d6c4570762)))) (q (q (q (w 0x212406242498a56 0x12a423685e88497 0x1da13cc45b075e 0x1de003800d0022) (w 0x8ee19583c70475 0xa561f580530879 0xebc1fd8053089d 0x19340794295852a)) (q (w 0xad6132869481e7 0x1dc01280170b9e 0x2040428204856f 0x9b435c4205810e) (w 0x113c1d7843c85b3 0xb6435682b685db 0x88c00b8077040a 0x9415a8016856f))) (q (q (w 0x93615b824d0446 0x5c13682750385 0x16e20e1c2b7049a 0x1374146836b0a0e) (w 0x5c0e182db09ee 0x70e15b825104ea 0x130c111834d04a5 0x9360da81c3062e)) (q (w 0x94625483af08b5 0x93613a824d0619 0x9142ba834b04f1 0x924176802504de) (w 0x130c03b82050b9e 0xfec13ac1c3062e 0xd3c0e183170986 0x70c00b824d05ca))))) (q (q (q (w 0xfac1a7827484f3 0x9341728279075e 0x12920e1c1c3002e 0x8aa126c45b0762) (w 0x7fc0c0826d03a6 0x70c00b82ad049e 0x93c0c0826d04b6 0x5c0e181ff055a)) (q (w 0x11541d884808303 0x6540ee41c3804a 0x6542ae825a83bb 0xd141a3824d035a) (w 0x6041c9827703ee 0x6b600b8265055a 0x9620ffc527002d 0x6042cd820b04e6))) (w 0x22b802e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,68915929865478614002499726),(7,1026919682631073939),(9,80273610948624),(10,524351),(11,2064513),(17,109413622153383),(18,1695873),(32,4169428079254035759118),(34,66498890040633829566365830),(38,1135036313881649322),(49,128658297176175),(53,194621209395299),(54,873790146729820294),(55,873792345753075846),(56,873796743799586950),(57,124804368777350),(58,4538425991329451671570),(59,16644595841),(60,873793445264703622),(61,873797843311214726),(68,107214464712872),(72,792729753027199111),(77,576527829425438767),(78,6973693518111499796614),(79,136355683246194),(80,70376932360254),(83,16644513965),(84,128104850071694),(92,1139536062332600459),(98,1053937981860438154),(103,130307833077937),(108,72539607816393525679218726),(109,33249260347934903093248014),(121,16644489273),(122,123616354697173141394046993),(124,119309226336310),(132,1378164161628233746),(137,11677450286),(138,4759782451802939383890),(139,1089971177462849682),(141,12416622762),(143,139102986346675),(145,139104060121269),(146,16443154610),(153,12416639146),(160,14430101639),(163,136351858475181),(164,1761465),(165,9150404786065225793584),(168,9335169527061702738093),(182,4722659249834531618863),(187,15705358563),(192,1777793),(193,126458200187085),(206,131953543487656),(207,1080992567254704207),(209,963883583378350214),(210,1035941177416278150),(211,9187577559522083471529),(212,1035945575865442438),(214,16107184207),(216,136355146375274),(217,1117024664621293736),(224,132506923581645),(225,16107184206),(228,8671005660219421343883),(230,1053955576194228362),(234,70730646913613844503167147),(235,1080980472493310064),(238,4058747614811845681226),(239,495439944778072078),(240,4169459600052776476686),(241,16175112399),(242,117661368762507),(247,8154411254464099434638),(253,8486322025807343861928),(254,8892357580805304344770),(255,1720449),(256,1121528814205788361),(258,16644874369),(259,131953543487660),(260,131955691249870),(268,1089988771796639890),(273,1777877),(274,139104060383445),(277,1056851),(278,48384350765126),(279,48384350765078),(280,48384350666774),(281,47834259308566),(282,128656685785152),(284,119309225959487),(285,614092012926716688527108096178),(286,118207634554944),(288,131957100494959),(292,136353804197974),(293,8929278091647650201771),(296,136354877939814),(299,15772123311),(307,16980533461),(309,139104597410005),(311,136353267327054),(318,62569327575904597452873782),(320,74960116241692341310070841),(321,1859799),(322,16242262243),(323,2040035),(330,1116992771803766807),(332,3837386685927263756335),(334,114363102445743),(346,76473487368716945500782796),(348,1139543212648112304),(349,1026937277300465858),(350,623996742093032377854448730280),(351,623996742093032377856596467912),(353,8486322025255373201542),(354,8744306190573187645482),(355,14765416595),(356,128656954998922),(357,1085463729074946190),(366,8486322025257252274310),(368,1135020361030049853),(369,1139539913509036205),(372,1080994218401956012),(373,1135037413930541228),(374,136351656714294),(394,6309335972843594014818),(396,8634040110079716974774),(398,113813011087535),(407,921064870430277027198275321938),(408,1139547611231781052),(409,1035927973007777808),(413,8892375604000108069040),(414,1117027414004367540),(416,136355885326525),(430,16980467919),(432,16308994195),(433,1049409090042396728),(443,1026919683100868776),(445,1094500066394497192),(446,38690238463185095320150045),(452,5132066196709925290091024949510338),(454,9335115476166841483452),(458,8966171568799952748678),(461,1085463728806281351),(463,873794546454118534),(465,765682309759746104),(466,8855473083357954695207),(468,1117021364273741935),(473,544971293200973880),(474,5132066196407620016681475903127746),(475,963869287847886934),(476,14765154446),(478,3285347),(479,1035908187906162790),(483,1859767),(490,1135035762783256687),(491,563013182722416702),(493,131953072807985),(499,11677458456),(502,37783433413509929845137437),(503,508950743660183622),(505,594280739692173395134704599054),(513,68727060914238),(515,576523981403512894),(517,549501284328677423),(518,783706608773414975),(519,819735405792378934),(520,576527830096863294),(521,116009685147786),(522,927821796849270862),(523,1135006073687965820),(524,1089951383434608754),(525,1053922586415644778),(526,1080944184179867760),(527,1116972981198831736),(528,1049465169229701254),(529,80273946034240),(535,139104395919567),(537,134706416558269),(538,131953073193023),(593,1089999768120156262),(606,138554706501746),(607,58639654565881044645634186),(608,16106528815),(609,136905371951218),(610,131956832059503),(612,113813011112078),(613,131953677680751),(614,576496490189807633),(616,1053955574717079606),(617,12215238719),(618,16175112400),(620,6604479370572142665775),(621,896312544523829383),(622,15839617219),(623,68916778559838786648817806),(624,129204361674894),(625,62126769504303),(626,100615448510488),(627,131957100691567),(628,1094481374092542086),(629,14429905038),(630,38690090848697359949897753),(631,4612231016111619637304),(632,72846340956976084891861126),(633,5132063721132004355723840632217738),(634,14832074816),(635,1139543212648366288),(636,132506990739663),(637,963850593868234838),(638,819733752497750062),(640,873796743531151494),(641,80273610948672),(642,1026942225102790850),(643,1139536064882999490),(645,16980238541),(646,1085492868750647490),(648,1802435),(650,1117010367546572857),(651,13892968598),(652,9335169527061367455956),(654,78624410157102),(655,129204428857510),(656,11745280139),(658,100065155334207),(659,2072786),(662,396364600662482969),(663,109407313256470),(664,1085492869287575764),(665,810743601982406719),(666,1135002767971557422),(667,113257147269167),(668,1035945575864721494),(669,11812593803),(670,113811266068619),(671,9150670557827942449320),(672,4722911454162846187575),(674,131957100232815),(675,1085496718383251629),(676,4612231017210057261081),(677,127007553347719),(679,34156212967058508257304590),(681,76171219020309195453202601),(682,12617965715),(683,1139543760994533522),(684,14765711507),(685,195),(687,1135037413930401964),(688,74962293209726508034818248),(689,76171219020328988810018988),(690,1515701),(692,914291202865094670),(693,12282314903),(694,614088687310567357556127072342),(696,8892375592454631850127),(697,8053899350),(699,8053997654),(700,7651115062),(701,8486466158039661658246),(702,13892903047),(703,616567892931504986278508118200),(704,4612194984015327404061),(705,8597218666330316988586),(706,936862532081139847),(707,12282085511),(708,4464503913093844484121),(709,8486466158035635101830),(710,851250702679785528),(711,129204361674891),(712,601703543339235547127763943484),(713,72846488431803294284234808),(714,8486322025257252348046),(715,16643465271),(716,36876480744837932821069866),(717,16980312272),(718,76473745654671270527770818),(719,3800308533151081553942),(720,4722911482202070376473),(721,1139543210836074669),(722,16242229475),(723,576527830096527407),(724,129206509420686),(725,129207784038539),(726,14161363091),(727,463901001410535438),(728,66524816007216),(729,1139543212648317098),(730,129204428857486),(731,576527827814826031),(732,1139544862318485724),(733,576527830096666686),(734,1053941280395296874),(735,15772303499),(736,14429946031),(737,14430060691),(738,125359158264002),(739,8412683687543944372418),(740,73147612721771263569043518),(741,103915594293390),(742,96218677321870),(743,1026940026482163906),(744,14765719633),(745,14430060686),(746,73148646198809852367487038),(747,1103514963975757970),(748,1085481323139809415),(750,1044962122311188519),(751,765682309759746096),(752,1139543212648366256),(753,132505916866767),(754,113809252540462),(755,15772303567),(756,1121521666105114818),(757,16308953258),(758,128654807253130),(759,128656685785135),(760,128656685785112),(761,68916704763853643288428694),(762,129206576603334),(763,1058471271322017986),(764,14832533682),(765,61057912060505920751632518),(766,73147908166947557392638086),(768,1026919682832187531),(770,133055269953675),(772,1925325),(773,67624327675960),(774,16980541628),(775,129207851638962),(777,16443154602),(778,129207784300683),(779,680091928083611711),(782,36573806464478319221088278),(783,1139544862318362829),(784,4464630041924447559750),(786,13892763787),(787,15772123309),(788,128657021845651),(794,14765629579),(795,1040428282691272873),(797,139104530301141),(799,544971293200973849),(800,576496490122706969),(802,1035945575999725773),(803,5132063720829625326867595944067266),(804,9335151511563212128460),(805,12617900171),(807,1053937981860438159),(808,9335169527061367455961),(809,15772041391),(810,15772041355),(812,824254399454986286),(813,16980287676),(814,139104932823221),(815,9298240006267967496396),(817,4722875425365827223569),(818,15772385487),(819,15906603213),(820,132506990485703),(824,76473745632148872733720770),(825,97318457401512),(826,1040445877025063113),(828,132506990485680),(829,1067466375008968842),(831,136355885252787),(832,16980025522),(833,16443474133),(834,1139539360531988618),(835,117109666349102),(836,1089975025887764626),(837,1089971177395667090),(838,133053122166930),(839,1139543212648243401),(840,8929278091650200658094),(841,8929278091649797472394),(842,73148646153821141134328012),(844,136355885244596),(845,139104597278893),(846,508942495712141337),(848,12685058218),(849,1139544860908953803),(851,16309108883),(854,76473450479740094625972418),(856,16308846739),(857,16309256405),(858,1139536064144801986),(859,14765695123),(860,9335169527061703000269),(861,626472622208523650349258932396),(862,1482922),(863,14429610126),(864,4722659250934311739417),(865,138551150141612),(866,138551150141617),(867,873796744135131270),(868,1026934528051527822),(869,133053122207883),(870,1026919682631098536),(871,7158124910807975280774),(872,13893132463),(874,614082943732089349876755185712),(875,129207784562858),(877,4169459592354651783182),(878,76473487377709849090875538),(879,34760676079559146520109103),(880,9298280541963685331113),(881,14161174670),(882,133055269912722),(883,117659959222411),(884,9298244509316563935374),(885,117659959148683),(886,927840490828922958),(888,1049465171377447046),(893,129207784546474),(896,1089970077414260850),(897,8707800051580771631158),(898,71333338764784021524627473),(899,8412526042313250930856),(900,873791795997261958),(901,12617900205),(902,9335169527061367193780),(903,98967590600768),(905,14430036103),(906,9298244509318241452204),(907,13557530771),(908,1035945575864393792),(909,11745468558),(911,101716571013289),(912,16979959978),(914,11745280135),(915,1053955574516048010),(916,14429839495),(917,14429839531),(918,927837190817398918),(920,1089971177462775954),(921,963870387493060671),(922,12282314899),(923,1053955572636999818),(924,126456051843135),(925,129207784521903),(926,1058442129834098823),(928,76171219011297048329027750),(929,1040445325188653191),(930,96768768532615),(931,1085496717980590253),(932,1085497268139139241),(933,8892357585203820658882),(934,9335151512112900833489),(936,95663484747822),(938,1117010367546597430),(939,8855378519866314449039),(941,96768768655499),(942,355820107844632593),(943,101167352111251),(944,873801693548175494),(945,117659958689855),(946,134705946468527),(947,1080994218401956011),(948,15235178663),(950,2072778),(951,8154023897061214642236),(952,1058471270650757262),(954,16175112368),(956,873798944500670602),(957,132505044328583),(958,7158160955548516860042),(959,936862533691826311),(961,1116991675178483832),(962,1026934527514230923),(963,9298249001915302977622),(964,132506722083019),(965,1026921332368310440),(966,1089984367172657233),(969,9187568547375361794232),(970,8486430115490425069607),(971,128658296397871),(972,1035926881885814886),(973,36573806464468972835561497),(975,463918595744325646),(976,623994927707701334441653354552),(977,15906218154),(978,15772123275),(979,16309256339),(980,932341891634380939),(981,114363101986955),(982,9150548930941524885564),(983,8892294512816187367510),(984,1094492369409720377),(986,76473450448211047400054960),(988,1053968771004096598),(989,544971292731105297),(991,1094492364644991023),(992,1139543212648169648),(993,132506722099376),(994,71032804635584404366311563),(995,72846377841457033391915177),(996,1089999766509469807),(997,76171219020335033976479915),(998,1089988767366897803),(999,16912908466),(1000,932341891634348167),(1001,138554707361915),(1003,138554371449012),(1004,138551150084266),(1005,138554237116588),(1006,932341341542989959),(1007,932341341543014535),(1009,126457662529583),(1010,1135007169910759478),(1011,553978492321456153),(1012,100059920670736),(1013,132506923581613),(1014,1089999766509543502),(1015,131955220668463),(1016,130305953980587),(1017,113253993013263),(1018,133056612311163),(1020,1135040161366630486),(1021,873801694084939910),(1022,1135039063197180016),(1023,1080962878159519856),(1024,1089999767046414422),(1025,9297969755651815989363),(1026,8855473044873370263623),(1027,12617703571),(1028,1067478468093370536),(1029,1053939631262097546),(1030,133055269429387),(1032,2072805),(1033,1058446529558601897),(1034,873798945037435014),(1035,1089999768120082543),(1036,1135039055748030576),(1037,1135043453794582643),(1038,1135043461780562040),(1040,1085468127255666827),(1042,14765645963),(1043,1135039063265132719),(1044,72542338402951824741023856),(1045,129204898619539),(1047,932341339932147846),(1048,11946811531),(1049,873796194043773062),(1051,133056611442752),(1052,118209782341771),(1054,113811735830675),(1056,8670987628776334114950),(1058,1085468127255675049),(1059,133055269912715),(1061,1089988770185797766),(1062,873801694085243014),(1063,76473192040645786390839430),(1065,133056611442712),(1066,1085495067505189033),(1067,72846193301955953345216706),(1068,61357486868970853215559722),(1069,120960776265929),(1071,1089999767047094407),(1073,4722911454161839267857),(1074,13892763783),(1077,9335106444226829901962),(1078,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576631,get4 s2576631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x936004802b0e61 0x1a4a127c3050b35 0xdb4090825b049a 0xcd435b820d0c1a) (w 0x144412c874b0692 0xa3c16d824f04ca 0xc5c00b8181004a 0x9aa126c1ad0986)) (q (w 0xa44298424f866a 0x5c132824f070e 0x93612681ad0302 0x8cc09781930bb9) (w 0xe5c17680f3052a 0x64e126822b06a6 0x1841e080f502d5 0x118c1fd83df065e))) (q (q (w 0xc7c1ad80690232 0x4541448233045a 0xe5c1c8819504f6 0x5c126822b06ea) (w 0x1840c9825080c3 0x5640d88285060a 0x18342dc83870492 0x1d2c10d8221041a)) (q (w 0xc5c13281ff04ee 0x6b4126820500ee 0x1d2a030c0170302 0x6b410280770d66) (w 0x934030809f0302 0x1d2a030c01704ca 0xb6c1c4406984ca 0x27e3a6836c80ef)))) (q (q (q (w 0xcdc13b838b0242 0x119c2ce827681eb 0x9bc0c0801708f6 0x45603081c3004a) (w 0x1c7a08cc0ef02d5 0x4ec08c8113062a 0xb9c18286ed06da 0x56413d811505ae)) (q (w 0x16e41c5847d08fe 0x3d419a834507a2 0xe4c1c882770e96 0x9bc2618455072e) (w 0x70c012846708f6 0x99400b818100c2 0x960508017802e 0x3c1dc837f034d))) (q (q (w 0x101c20d406189aa 0x69a07ac419077e 0x17640028191066a 0x103407a400589aa) (w 0x71c03080050d9e 0x19141a1801703e2 0x16ba002c2db068e 0x140c207801301de)) (q (w 0xe040aa4013877e 0x754009800f034e 0xf401980390226 0x1354002802d0a4a) (w 0xb6c1a283470692 0x64428386b6800b 0xac42b2836c8027 0x191426a807b0026))))) (q (q (q (q (w 0x1419b8345068e 0x4e01987aa800b 0xe40f9802100cd 0x19c2002c013000a) (w 0xb9c00240138402 0xd141a386450026 0xdb2002c86d09aa 0xe32009c2b30e92)) (q (w 0x44a030c2db09ba 0x80c002407b89a6 0x1f8c3a3842a800b 0x1dc3f640f580c6) (w 0x28208ac47b08ce 0xd24220845502ca 0xdb208cc017000a 0x1bb403b81230562))) (q (q (w 0xb6c23d84670026 0xacc08085e08027 0x3d400983370dda 0x18c3f1842b050e) (w 0x4e1a280050232 0x2fc215879501a9 0x45405982b901da 0x11040b283430b66)) (q (w 0xd24143839908aa 0x1de0098345000a 0x4c03b83430fd9 0xe1412d4005800a) (w 0x1de1a787b08027 0x18dc14d8547076d 0x3d605f87af01ca 0xc4a08ac5b708f1)))) (q (q (q (w 0x193c3754119855e 0x740d14123818a 0x5ae10b806e803b 0xfc20c0c7630141) (w 0x115c07880170c82 0x153a078c42d0886 0x12c08b419385ea 0x69e39980a08347)) (q (w 0x3ec07b807506bd 0xd0c24982a902e6 0x1d624584910086 0x4ba07bc0bf0745) (w 0xbc4050812b00ea 0x12441a580770916 0x115c3b180170886 0x1de14382d280eb))) (q (q (w 0x115c221813d07e1 0x200417780a081f7 0x3ec07b81ad891a 0x1d8c22b8075062e) (w 0xf4a03ac0f1002e 0x1d8c22b817301fa 0xb040d687b1002e 0x177a07dc763002e)) (q (w 0x3b422b8763002e 0x1d404580bf01ca 0x1d607880fb091a 0x3a418981e90549) (w 0xedc3d782af0126 0x3ee05f85b281e3 0x3c20d6c5b10885 0x6b422b41b18aca)))))) (q (q (q (q (q (w 0x123c0a381b0835b 0x13c093414780ea 0x3c40af810d0672 0xc4c18781fd05ce) (w 0x11a404c829f09f6 0x54a027c53d0912 0x3c427d815f021a 0x39407480b50076)) (q (w 0xd6429e8147009e 0x6b40768075091e 0xa940d5801c809f 0xabc049811901d2) (w 0x11e417c80a0803b 0x3ec400848d009e 0x1d8c00b8075091e 0x3c63dc80a0809f))) (q (q (w 0x200400b8763009e 0x13e03a848f01f6 0xd143b1801701e1 0x3ec400804f0926) (w 0x15ca027c075091e 0x1b5422b41278526 0x6ae0768763028f 0x4760aa811d0ca5)) (q (w 0xd640d541ad817e 0x6b41db41ab874e 0x1d1c05f81ab0c6e 0x1c520d5c075091e) (w 0x115a0d6c30f0f46 0x6c622180ed0b62 0x123c0d8856d0359 0x12541d3835900ea)))) (q (q (q (w 0x3a20e1c4950356 0x123c38a803d053e 0x6020eac0b500ea 0x6c40ea847905f2) (w 0x1e1c0d5848d0386 0x1fe424a8127074e 0x1ee40c04127809e 0x60624a83a7017e)) (q (w 0x6ae093835906ad 0x46c30983070afd 0x1ebc244846905a6 0x124c24780f1017e) (w 0x11e429c81de8363 0xb540fb81e70376 0x39c3708313005a 0x1d424781fb0b06))) (q (q (w 0x70c05f80f08387 0x1d400b87630362 0x124c093804f0ff2 0x47407a404f8356) (w 0x2fc03a848f0b4a 0xae2027c04f050a 0x1224234838d0206 0x57c03a848f05b6)) (q (w 0x4fc1d940f1876e 0x4763dd83d281eb 0x13c21684cd07a5 0x115c221813f002e) (w 0x57420241278926 0xd1409341ab82e2 0x1ccc08a41278b4a 0x69a08ac04f085a))))) (q (q (q (q (w 0x80c08a41a7809e 0xf4a08ac075091e 0x2cc21684570eba 0xb6c16881c508f2) (w 0x45440087f90b66 0x49c0278075091e 0x2ec05680f0822b 0x1fe42d987c109ee)) (q (w 0x49c0278075091e 0xdcc0d340f18142 0x3c424641278922 0x4540278733024e) (w 0x13c39986d4824f 0xbfc245834508ae 0x123c18980ed024e 0x454027842d00ea))) (q (q (w 0x200417d80a0824f 0x1e8421682db091a 0x1ccc22b85150b26 0x124c1538115009e) (w 0x1d424781270556 0x124436f848c834f 0x122c17f80f105fe 0x45409382a7034e)) (q (w 0x13c21687330886 0x1fc1bd404f802e 0x13ec01b809081e3 0xedc3d78155017a) (w 0x13c244836101e2 0x13a048c075091e 0x115c3b180170b22 0x24604880f182b2)))) (q (q (q (w 0x10b208ac11d0925 0x115c18b8577023a 0x2460488443009e 0x1c2c19881150859) (w 0x110c048816105ce 0x115c0278075091e 0x1ac1de83ba8123 0x4bc14b80430212)) (q (w 0xaf2021c08d0256 0x54a035c0bf0696 0x189c246410981e2 0x43c1db80a106e2) (w 0x5c02787bf0212 0x1d8c0788091092a 0x1c2c03581548213 0x24402781090226))) (q (q (w 0x1d8c0788075091e 0x2440c0815480d7 0x123c157849301e2 0x26a084c06b00ea) (w 0x4242168763002e 0x1d424782af0916 0x56c021409b80d6 0x123412b842d0f5a)) (q (w 0x145404d839906e2 0x1ac157848b08ae 0x125402783170886 0xa9c03a848f0122) (w 0x13a021c76301e2 0x10e021806b8686 0x10c076806b028d 0x124a021c0170ec6))))))) (q (q (q (q (q (q (w 0x110c22b83430b62 0x6aa035c0ed009e 0x24424a8169002e 0x3bc1e9409b8886) (w 0x6b204dc4570136 0xc9c2d540f18f96 0x39c00d865309d2 0x10c07880bf01ca)) (q (w 0x123c234804f0122 0x26c216806b00ea 0x99c3bd81908087 0xdcc22687a7081e) (w 0x209407c82390142 0x1114132842f05ca 0x80c4368449002e 0x8e4050404f887a))) (q (q (w 0x1ae00b85e301f2 0x1ac12f837d0801 0xb5c027845106e2 0x13e21e8449002e) (w 0x6dc292827d0141 0xdc403585c50dd2 0x112400b844508a2 0xc3421e886d03b6)) (q (w 0x191a035c203009e 0x194411281b50696 0xc340358265085e 0x80c4368445009e) (w 0xd1c1a18692809f 0x1a4a035c0030002 0x1d6001800103b6 0x2461a8852f0085)))) (q (q (q (w 0x1d54048827303e5 0xd141a8806700a2 0x1142048c1d1039a 0x99421e84d307ae) (w 0x24401e84fd05f6 0x11340e881cd03b6 0xd440f284490696 0x194c00f86c68123)) (q (w 0x1b2c207409b89c2 0x3c61a6805b00ae 0x2f4365834b0b29 0x4561a082588213) (w 0x216208ec3430476 0x2cc223857b05ee 0x474226837302ae 0x1d84363840f0092))) (q (q (w 0x42404d844901e2 0x3c621f8517007a 0x10fc22280910d91 0x103c02480f104b2) (w 0x10fc28b81090136 0x2a40824091807a 0xa1415240f18616 0xdcc2cc41058696)) (q (w 0x47622382f7089a 0xaea027c343009d 0x112c27784510c76 0x113c3aa80f3009e) (w 0x414223811d0686 0x26c22480cf01e2 0x6ec28b843f088a 0x31c059803d03ea))))) (q (q (q (q (w 0x843a2877f0fba 0x428b857d00b6 0xc2c05481b2809f 0x3aa054c345054a) (w 0x31e01e82dd0546 0x8c2027c04f0121 0x26c16440918eaa 0x10fc00486e300ce)) (q (w 0xac2e940f1809e 0x103c0848520820b 0xd2c03a40f181e2 0x1ac04840758882) (w 0x1d422381950086 0x4220843f0136 0x19c02d804300a2 0x6e2035c0f1009e))) (q (q (w 0x1d6139850704e2 0xd4422382fd0141 0x13c2048c04f0882 0x6940d7844b030e) (w 0x5d412180ed01fa 0x5540ab81590096 0x24411c872b06a2 0x19401b8031081e)) (q (w 0x1ac1e5843d002e 0x246027834701e6 0x8542fb82650089 0xdcc1b7844908a2) (w 0x111411485790122 0xc4207804f087e 0x1160358065006e 0x11442af85810e05)))) (q (q (q (w 0x97c139826504c6 0x73c34a40918892 0x37c048825b04ee 0x8440258157016a) (w 0xdc018840f0592 0x13c200806b087a 0x392048c317008a 0x1b14026809b8ed2)) (q (w 0x12c12c826502c6 0x2fc12b8653021a 0xc401b840f0122 0x85c164409180d6) (w 0x1c12078c6b1017e 0x55c0e981df01be 0x96c02586950376 0x13c22082c90446))) (q (q (w 0xc420783cb005a 0x194a07cc0f9006e 0x24413880f9058e 0x103c02280f1089a) (w 0x13c0358031006e 0x13e16d8518808b 0x23c3ff81211051 0x17f4033406b812a)) (q (w 0x1ac06485eb06aa 0x2132035c09508e2 0x1ae035809508e2 0x24609083490299) (w 0x99434c86a30399 0xdc0b182c90bf6 0x204c0a2851700ce 0x484048807d0156)))))) (q (q (q (q (q (w 0x3aa048c52108e2 0x53c20e8095806e 0x1ac04881390222 0x1c9420e406b8a42) (w 0x1ac0a985210222 0x164418841c80d7 0x12fa048c06b00aa 0x24409a80eb0062)) (q (w 0x1de2048c06b08e2 0x2440358471017a 0x1954061868a80d7 0xc8408a81528123) (w 0xbaa078c3430646 0x1c207cc0d1070a 0x173208ac1cd0fbe 0x14fa014c1150052))) (q (q (w 0x18da08ac07d05ce 0x91c296411d8202 0x4ae0e287c4824f 0x4d600486290591) (w 0x51e3e080ad09ed 0x2fc07380a309c1 0x56e07f83768147 0x5d61fe836f07f1)) (q (w 0x10da0b3c1670029 0x60625a84610816 0xb4a0d2c15d0789 0x59400a41a7817e) (w 0x13ac02c884a8357 0x13ac2ab41ad80ce 0x6c60a981110bca 0x13ac0dac6050cb1)))) (q (q (q (w 0x6de08885e500ce 0x193a0dac1b500cd 0xd540ab81b506ba 0x10ac0d88161036e) (w 0xc5c30241b1869e 0x6d6212865900ba 0x10940da834f086d 0x44404e87ce836b)) (q (w 0x19c01c85e50ff6 0x109421481b50c4a 0x6ac212842b0362 0x6ac02241b182ce) (w 0x162a0dbc1b1036b 0x1b443be805906a6 0x6dc28b805d007a 0x1d5c13b41b98362))) (q (q (w 0x62c0c38651061e 0x1adc33d85188387 0x2bc3e7807504b6 0x159406486cd0162) (w 0xd3c2aa83490266 0x4443af83530352 0x119c0338037082a 0x6c40dc835508f6)) (q (w 0x147403341d1836e 0x7460d880d303a2 0x15420a80bd0ad5 0x6c40db81d100b2) (w 0x5ec0fa41b18372 0x73c0f9417982f2 0x216c15a41b783ea 0x6e60c882650bd2))))) (q (q (q (q (w 0x1f4c28586830c91 0xcf433f8124839f 0x4920e8c683024b 0x1c02092c1d1044e) (w 0xdfc38586790202 0x74623985070866 0x74412d87890d29 0xcd419b800503b6)) (q (w 0x4941a3836706ca 0x4a092c7d30fea 0x29438f875b0cf6 0x96434a821d013e) (w 0x187c1c3838b068e 0x4e15981010626 0x76c0fe82230009 0x40415983130026))) (q (q (w 0x11cc32e869b0e02 0x4e13287d2800b 0x1f4c00987f50009 0x79c12d4005824a) (w 0x46400e809301d2 0xec34940138202 0x73401d839a813f 0x296365825b0832)) (q (w 0x2942ac801306ad 0xf40744013850a 0x4c410808f039a 0x40400286b904b6) (w 0x4941c581610e02 0x4941c540058fa6 0x9943e9800502be 0xe441b140058fa6)))) (q (q (q (w 0x217c42981430f86 0xfe2009c355106e 0x4a40098579048e 0x19a009c3490976) (w 0x18a42b584190f9a 0x454125826504b2 0xd24009835306aa 0x45a009c0050fa6)) (q (w 0xac34280a5823e 0x96c314868d022b 0x18a408a411984b2 0xcea08ac25904b6) (w 0x4540aa411f8f8e 0x4563e980050026 0x4540ac8541106d 0x4c226839d0722))) (q (q (w 0x193c08241158976 0x5440aa824b018a 0x1fd43e981150f6a 0x92a082c00508e6) (w 0xd1c33c815505ce 0x11cc08c85070f6a 0x1fd40028013020a 0x33c13b40138fa6)) (q (w 0x175c1118105870e 0x9641aa86290d22 0x1400987d30232 0x734015868c800b) (w 0x9940024013826a 0x1c8417440058fa6 0xd5434941158ece 0x402c80670072)))))))) (q (q (q (q (q (q (q (w 0x20c08b41198006 0xc0008685018a 0x1a4c15d877e824b 0x49401b872b00ce) (w 0x1f4c0c381190d1a 0xc00084730fea 0x175c2c6838e8233 0xc1ce83910d6a)) (q (w 0x4642838837027e 0x12ec23987d30fea 0x141c00283b5022a 0x11cc3e987f50232) (w 0x86412c41cd889a 0x141c00181cd0316 0x11cc3e987f50232 0xc092868c8317))) (q (q (w 0x1a320e6c7d3024b 0x7340c580030e56 0xc000869306aa 0x7363e9850b0317) (w 0x7340c881cf0315 0x1fd43e981190a0e 0x106208cc00508e6 0x1a64324418b90d6)) (q (w 0x1413282590c6a 0x62c3fa80b900fe 0xd243e9811901a6 0x7360b087008317) (w 0x12d4271813d07f1 0x11840c5844d000a 0x18d4014825a8317 0x2f405c815704ca)))) (q (q (q (w 0x1fd43e980090d96 0xe740c5811308e6 0x2e62e881dc8053 0x1fb41a283670946) (w 0x200412d81bb0732 0x1a04108833d0ab2 0xa420c82590096 0x6e20c5c1190fa6)) (q (w 0x1fd419e818b0a16 0x1a042ac821108e6 0xa420c82590096 0xe1a014c7d30232) (w 0x1f4c01486490cce 0x163e98265000a 0x1ad2014c63f10a5 0xa208cc187041a))) (q (q (w 0x12c441b8159073a 0xa600283730692 0x112441b81590fcd 0xa600283730052) (w 0xfd20c5c2550485 0xa600283730052 0x54a0dcc0370b0d 0x27c1cd41cf8052)) (q (w 0x32c06286bb06aa 0x4443fa81551012 0xa4085870d0002 0x27e1a481cf0fa6) (w 0xa404f83551095 0x1a4c2e08124813f 0x43e9809f0052 0x45436e41258006))))) (q (q (q (q (w 0x49401c85d902a6 0x9a4014809f0006 0x1f4c23787f50a0e 0x19a08ac00506e6) (w 0x181420d8125900e 0x45400283730052 0x132426f818a83a3 0x756283865b032e)) (q (w 0x13240e388070835 0x141c01481d103aa 0xdcc23787d30fea 0x12b20e8c115000a) (w 0x71c42b83d90326 0x196c23787f5073a 0x74401687d30052 0xdcc04f8449011a))) (q (q (w 0x13cc0aa4193800a 0xd442518193068e 0xa432d839d0226 0x1f4c3fa8507032e) (w 0xf4002837308de 0x1b6c256419383a2 0x202c06280cb0cf2 0xa41cc81550166)) (q (w 0x1f4c23787f50a0e 0x181401e8113005a 0x141b981d10326 0x1c9c20d40cb873a) (w 0x4d40c9c6cb02a6 0xa404f81150196 0x128a09ac00506e6 0x4c423835109b2)))) (q (q (q (w 0x73c3e9841b04d2 0x32c0c98113026a 0x11241ce8029022a 0x65e0028373013e) (w 0x65c0e7c3470961 0x4d420d8013108e 0x9a408a80cb0326 0xa400283730fa6)) (q (w 0x12c0524013813e 0x1f4c009825902a6 0xdcc22e809f0052 0x4e1a78005800a) (w 0x8ba014c28f1011 0x76c0cf409f848a 0x32e17981e0814b 0x1cda08ac1d90ccd))) (q (q (w 0x63c08c41358012 0x64e26a85608233 0x6c20cbc4c507e5 0xbfc06d419f8c3a) (w 0x2e044800a81b7 0x24200ec1010039 0x5406c40898012 0x3661d780a08123)) (q (w 0x5c20e1c1c30a31 0xeb420841d1802e 0x36e0b480da83ab 0x1802006c00d0255) (w 0x54012412b8062 0x246180809082d3 0x1122026c0bf0099 0x3442af41d98fca)))))) (q (q (q (q (q (w 0x77e078832a83bb 0x7861fe86c108c9 0x11720f2c3430009 0x165c0f0837102de) (w 0x5640ec839d0722 0x7860f2801302a6 0x8bc12282650209 0x8ec10581e101d2)) (q (w 0x144114800501e2 0xd0c033801f000e 0x4c114805f000a 0xe0c12c400780ce) (w 0x1c00880490476 0x141a1822900ce 0xb22003c1e102a6 0xf401b855b02d6))) (q (q (w 0x55c05e8005000e 0x55c0b08122800f 0x784009800702a6 0xd3402140078452) (w 0x1e0028013000e 0x4040ad40f18142 0x121417e84a8820b 0xb4401482d48247)) (q (w 0x3cc028859e8053 0x542758067087a 0xf43bf806682b7 0x1dfc282825882d7) (w 0x78622c84530a2e 0x79622c84530a09 0x17143e78669040d 0x3e40f2829d04ca)))) (q (q (q (w 0x3a40928259016a 0xf422c845301d6 0x145c28180470bce 0x1fc01140f983c2) (w 0x99428287cf053a 0x20f422c845304b2 0x78428b8503008e 0x100c232402381f2)) (q (w 0x80c110845f0c92 0x16a412a845d0576 0x145c010831d036e 0x5ac22c8453002a) (w 0x8c01e86e30a06 0xf422c84530f0a 0x11e01e85b48047 0x2a616780dd0151))) (q (q (w 0x2a407582a105a5 0xa7418e80470612 0x20142404047807a 0x37600280a08153) (w 0x188207cc2f1092d 0xbe42de416b832a 0x140878006836f 0x1f040a38102821f)) (q (w 0x7860fb879e828f 0x5a20f2c4e90ca5 0x7a61a8845b05fe 0xd4422d834702b5) (w 0x6f40f585f282b7 0x108c11e85c3042a 0x114c22c815b0066 0x234048415b83b6))))) (q (q (q (q (w 0xd5421e835108b6 0x19a40c5409188aa 0x46411e8191009e 0x16cc16d82d10186) (w 0xd1c22984590d5a 0x24414181c1069a 0x7a4002836f08ca 0x13e0ad834d08c2)) (q (w 0xad40a281150a31 0x58c108879904ca 0x17f40a982c90242 0x444033834f1056) (w 0x76c23683bf0ebe 0x148439c83550362 0x10c40dc81670862 0x2192048c73902ce))) (q (q (w 0x642c240c380b2 0x4561aa86048033 0x46616a873500e5 0x156c12e804900dd) (w 0x71406181150232 0x58a0adc34f000a 0x2741e382d1070a 0x2ec2ad825b0ff6)) (q (w 0x56c08a8119017e 0xd3c00280c3038a 0x401a82c2822b 0x46603f819c806b) (w 0x1d8409580bd0d41 0x138401b807082b7 0x62e329882b0b1e 0x4f425d83490899)))) (q (q (q (w 0x26404a41438286 0x5c28b85c8812b 0x106401e8005026a 0x124209ac031006e) (w 0xd4c1aa84a70f3e 0x1e3409a8165089a 0x1184016803d0906 0x5940d6844c826b)) (q (w 0x4d4033419d88c2 0x194c418844d0ef2 0x11cc230818102ca 0x55c18183a1073a) (w 0xdc0188418826b 0x12ec0cf83f88303 0x604033834900a2 0x4442488353094e))) (q (q (w 0x59421b844d06aa 0x4d609a846102ce 0x159406f85530e01 0x55c3af86e30192) (w 0x54c41882c90d26 0x11341aa81b103b6 0x4d425a846102ca 0x6b60b384370ca6)) (q (w 0x4e405881e10625 0x19c080808f005a 0x4ac0b087790e02 0x6b4340815302ae) (w 0x11cc24e8353094e 0x11341aa84910362 0x4d425a846102ca 0x39a047c167086e))))))) (q (q (q (q (q (q (w 0x604082819d029e 0x23c24e81110216 0x1182047c135096a 0x23e047844d02ca) (w 0x23e0478167086d 0x4d600b80e78142 0x11840c0c0170999 0xfe41ee8143086e)) (q (w 0x14073414388c2 0x6762b4825c81cf 0x51e0a385a302a1 0x5640a8c2570285) (w 0x6f620884b4835b 0x50c23986c70ca5 0x78601b873c8383 0x56a0e0c1430382))) (q (q (w 0x11820adc473093a 0xc2c25a417182e2 0x205c1778019054a 0x8425782850f92) (w 0x7a60a18745003e 0x7040a181e102b5 0x39e00b80e702b7 0x12ec0e0c54108c1)) (q (w 0x205c1a98345089a 0x1d840ac801701ce 0x56c0a1808f08e6 0x39c0ad81e881cf) (w 0x786002813481cf 0x1d1a073c15b01ce 0x3b40b8415b8542 0x7360af81cc82e3)))) (q (q (q (w 0x1820b8c08f02e1 0x23c06c40618572 0x50c04780f681b3 0x179a0f4c13f01ef) (w 0x7ae00281150346 0x392073c0e70a2d 0x10842b8415b82b6 0x147c2da873b0036)) (q (w 0x6b404781c083ff 0xeb41a9844d0383 0x80625a83450976 0x7020f4c1e90975) (w 0x11340a881cd097a 0xd141a9811d0976 0x5461008143017e 0x2de05b80ff02b5))) (q (q (w 0x5440a180e70f91 0x544002808f0142 0x6b433140e7802e 0xf7425a808f08c2) (w 0x1a20a8c01703c2 0x1f6a034c1870d1e 0x12740a880690fd6 0x78407385a508e6)) (q (w 0x4fc23041518286 0x11841c880f682b7 0x3de0f0815b026a 0x6ec2f480b90905) (w 0x1cec2bb86fb0dae 0x11cc24e85c5017e 0x78407385a5094e 0x3dc25d81510286))))) (q (q (q (q (w 0x3de18385828173 0x1d9408d857f03d1 0x3dc0ff81010e02 0x127405f81a70fd6) (w 0x4a42d2814308e6 0xbf424188170726 0x129c05c82f1096a 0x64a05cc46101ce)) (q (w 0x1a616d80690692 0x11cc24e82030baa 0x45400b80e7011e 0x4540de80b9089a) (w 0x5c07384a7011e 0x118207bc0b9089a 0x3dc24182fd01b2 0xd2425d80e7094e))) (q (q (w 0x1206cc0b9089a 0x16940a180d901f6 0x6ec1f740fb81ce 0x6540fb826504b6) (w 0x3dc24184a70af2 0x2e407380fb096a 0xfe427684b481ef 0x9dc03484bb048a)) (q (w 0x36400282650692 0x129c239849d01ee 0x1134230801701ce 0x1e2c32940698172) (w 0x2fc41382df108a 0x50c24e8005034e 0x2e422680e70b4a 0x36609a80b980d2)))) (q (q (q (w 0x39c06c81ad102d 0xc4416f87da81ef 0x50c034801702e2 0xbf42418203102e) (w 0x3dc07384a701b2 0x5c07384a7037a 0xf0a034c0b9011e 0x894129408f81fa)) (q (w 0x1a205cc2db0d1e 0xd3403440d98686 0x5fc0bd873a81cf 0xfdc029844a81ef) (w 0x3ee38b86e480a7 0x7c207ec34b00d1 0xc5c1ab411b8406 0x50e1328510826b))) (q (q (w 0x145a0a8c03d0b99 0x240ab815b8d8e 0x1e20b8c4750006 0x3342e587a90076) (w 0x11d435e81550f06 0x182a03cc17102a2 0x118c0b280a101e6 0x5540ac8017089e)) (q (w 0x54603c81230bd6 0xc0a881b90d11 0x48c050417182aa 0x962050c01700f2) (w 0x20741698123870a 0x5442d280a1000a 0x5540b8841f0096 0x107c088844f0356)))))) (q (q (q (q (q (w 0x1af409540a182e2 0x2860ab849f0142 0x1af40aa81610f05 0x4742dd84b682a3) (w 0x2fc0508079090a 0x33404d4171802e 0x1af40ab81550f06 0xd4c227409b817e)) (q (w 0x26c0b8846302ca 0x2fc050827f103a 0x28c38d87828137 0x1320b8c0bf0d7a) (w 0x1af40a887830136 0x68c0ce409b817e 0x1af40ab84750316 0x24c1a58171005a))) (q (q (w 0x47425b81f905e6 0x121404d80a107be 0x70a03cc0bf00f2 0x2bc3e78075058a) (w 0x155409086cd0162 0x6a413d80b301be 0x29c03484a90142 0xd543af834f06a6)) (q (w 0x118c0b2844f0222 0x76c01b8031083e 0x127c1ce83a10362 0x26e03c84b108ea) (w 0x5c1d4836101b9 0x2840a780f08143 0x1e401e83a90136 0x5c0188037083e)))) (q (q (q (w 0x29e2d682c88143 0x107c03c803d0142 0x1203cc031006e 0x24001800709d2) (w 0x37640686928143 0x117a078c6b100d1 0x446232845d0806 0xff208ec6530225)) (q (w 0x1e52090c3f506e2 0x1a2017c333005e 0xd3c03441518426 0x5c618b833c82cb) (w 0xa120bfc4e900d1 0xc94034418b862e 0x5ce00b81728327 0xd7a08bc317022d))) (q (q (w 0x83c034419d802e 0x6f618b8218835b 0x1a20e0c21700d1 0x5c0b741c38652) (w 0x73618b85d682df 0x1a20f0c3170b49 0xc5c28c41e98c76 0x7de00b85a083e3)) (q (w 0x1a520fcc0170d0d 0x1a9c03441ff862e 0x81613380688403 0x10ca103c3170d95) (w 0x5c203420f862e 0x5b600b816c8427 0x203210bc3170f25 0x5c0a54219862e))))) (q (q (q (q (w 0x86e1ca80688297 0x222111c3170d25 0xc5c3464089862e 0x1618b8004844b) (w 0x1a20bac31702e9 0xc5c37241df83be 0x8a600b8862844f 0x51a00bc0170b4d)) (q (w 0x7940344147862e 0x68e18b81a280d3 0x3ea0f2c31703d5 0xc5c06e40fb862e) (w 0x7ae3f7802481bb 0x6fc0eb80f90321 0xa627384c50052 0x9207cc0630049))) (q (q (w 0x1401241bf8356 0x8ae120802483af 0x10540d582f90049 0xb22116c729105e) (w 0x894034422f82a2 0x106c118c0bf01ee 0x8b60948729045a 0x13143a385b30d85)) (q (w 0x145c0df835103c2 0x8b402b815702aa 0x5bc09f81ce8467 0x5540ac823308ba) (w 0xd4403141cf8356 0x8b402b8517037e 0x6fe07381cf017e 0x3e20e7c13d02dd)))) (q (q (q (w 0x8b402b851706a2 0x15e0d581bf0582 0x11207cc355081d 0x11202bc05706aa) (w 0x3e400880a11056 0x1f6a07cc0570e52 0x7840d3838501a2 0x1a412b855906a2)) (q (w 0x15c39480110142 0x8c4002822e81a3 0x3e409480d1105e 0x42202bc72900ae) (w 0x15c41c85210062 0xc406082dc80af 0x151401240c18002 0x1f405a81fa81a3))) (q (q (w 0x3e609e818080fb 0x1b203dc35300f5 0x38c09241098ab6 0xa040b7413d82aa) (w 0x4f40ac815f0e1e 0x2640d582070212 0xd4c02283450126 0x9640e884f48213)) (q (w 0x55432981590096 0x2fc07681ab06ea 0x2fc07b80950e12 0xd4c02282070a3e) (w 0x6dc37641bf8212 0x8aa0dbc2410202 0x7438341fb8356 0x1a0406f81fb0eea))))))))) (q (q (q (q (q (q (q (q (w 0xb2406e804b014e 0x141a98207007a 0x16c40b4401d8316 0xd4c022815f036e) (w 0x3a407681bf000a 0x49411140a78212 0x6fc00e8207014e 0x92053c353008a)) (q (w 0x140d580a70752 0xd4c1a28045037e 0x19c0248526814f 0xc2c05681b2836f) (w 0x2b62a581a1054a 0x2b40bc81b7073d 0x7407580e9014e 0x11408481bf0316))) (q (q (w 0x7603d8353068a 0x3cc0ac816f0045 0x76c0d8803d024a 0x1d0c04c80ac814f) (w 0xd140c580a7105e 0x209a053c353040e 0x25406382a1008e 0xd4c01e80bf09c2)) (q (w 0x68c1644047814e 0x54c06e810d014f 0x11c07280bf06a6 0x552056c031003a) (w 0x1f62056c0ad01be 0x672063c0ad003a 0xcb43a082a701e6 0x6ac07a84650222)))) (q (q (q (w 0xd4c1a2804500f2 0x56406380bf01be 0x105a056c01d015a 0x1af43ff85bd0806) (w 0xa7c0d587db0e2a 0x38c04b8093008a 0x24e00e80ad01c2 0x16d403384130591)) (q (w 0x1204bc0e90a76 0x1f6c11a40ad8fb6 0x3b4056802503a2 0x11c0da8159012e) (w 0x140da8024812f 0x4f404a806c815b 0x2fc07b84e10f4a 0x22c097840e80db))) (q (q (w 0x19c0798051027a 0x22e3258099036a 0x8d204ac06d0159 0x3a407680950296) (w 0x25c03681b50116 0x7600e8093008e 0x11e03d8353068a 0xbf401484f908f5)) (q (w 0xa340c781890516 0x2143cc846b051e 0x92014c0870102 0x204043806d9006) (w 0xd14014807b810a 0x6ac222402981b2 0x22c40880288117 0x19cc3ba40298692))))) (q (q (q (q (w 0x197c24c40958102 0xa2c17982ef08f6 0x1ec04bc303031a 0xa40ea849e80f7) (w 0x44c14c847a8133 0xdc424c81a70cbe 0x1e6402182a90132 0x4a403d80fd01ce)) (q (w 0x127c147818d0516 0x21404084170052 0x592014c303010e 0x25c014844500da) (w 0xa604380850102 0x126416981a70129 0x105c147828b06e2 0x126c04380850102))) (q (q (w 0x69c24c406d8052 0xa2c01282f90206 0x1dd414780850102 0xa424d81e308f6) (w 0x58c426402980da 0xa404585330372 0x11ac0428081010e 0x7bc13b40299022)) (q (w 0x1ee1ed81d080db 0x6601481fd0031 0x5f410682bb00d9 0x5f42e340818052) (w 0x45c3e740858052 0x1f440678119070e 0x80c02f8771003e 0x5f415d821f0442)))) (q (q (q (w 0xa40248085007a 0xa40be82bb035a 0x5f40d682ba803f 0x5f43b840858052) (w 0x22e0148065010f 0x80c045854503ad 0x2140ed81b1003e 0x17e024805e803f)) (q (w 0x8dc11f80650101 0x8404f806c8103 0x204021805f0072 0x7e00f820b00a2) (w 0x87c010c1bd02c9 0x7c02e804904ee 0x17c10e802080bf 0x8600f805d0092))) (q (q (w 0x4540ed81b10049 0xa4043405f8a8a 0x17e101805e80db 0xd4c0be858b0d9d) (w 0x84032806d00be 0x12400f805900ba 0x35401780d6803f 0xa40c840218fc6)) (q (w 0x17601482ba805f 0x143202fc0290b9d 0xa400740658052 0x1b60148670801f) (w 0x1412040c0290e95 0xa419d40858052 0x22e01486cc810f 0x171204ac0290f69)))))) (q (q (q (q (q (w 0xa400540978052 0x266014812a8017 0x3203ac02900e9 0xa408f400d8052) (w 0x2b60148104813f 0x182063c0290ee1 0x3d407681590052 0x962014c13f02e6)) (q (w 0x202030c2650386 0x33e0c382650d1e 0x2a06ac06f0449 0x2fc051871b0d7a) (w 0x1ae03584348147 0x10b206bc21900cd 0x65406b81670c2e 0x1d440d88167085a))) (q (q (w 0xd4c21883550356 0x1f5a06bc16702ca 0x3860aa82d30a4e 0x96421d85350edd) (w 0x53c00a81670c1a 0x7e40b881bd01c2 0x19c00d81390216 0x19641a981e106aa)) (q (w 0xd2421c80d7081a 0x19a00ac16702ca 0x3860d881db01ba 0x59406b8659002a) (w 0x1cb200ac16706aa 0x54001800900aa 0x38200ac1b103b6 0xd541e381651082)))) (q (q (q (w 0x5401b875f0a42 0x5f416440d780ce 0x15ac05e822281c3 0xd540d881db0ca6) (w 0x4dc0b280150ebe 0xe7c0ab401581ae 0x11a403380550262 0x5240b3842d0372)) (q (w 0x1fc40f840d7802a 0x1d43b686b701c7 0x53405880af0f9e 0x13ec1a485650266) (w 0x76c0d48469102a 0xa4c06b80310362 0x5240b3842d0372 0xd4c2458165002a))) (q (q (w 0x1ba03ac0150292 0x2be0d881db01c2 0xf62065c0cb0361 0x21c03580cb02d6) (w 0x76c0ca82c90422 0x4401680750362 0x3c05883490136 0x15404880150aca)) (q (w 0x59c06f8093015e 0x2d40dc80150292 0x21e0b280bf017a 0x107a048c5650029) (w 0x13941df8145033e 0x22c033805100aa 0x59404380470122 0x59c0dc80b5017a))))) (q (q (q (q (w 0x21e03a80150292 0x4c401585f904b5 0x59c03385650cb2 0xf22015c087002a) (w 0x10ea045c1670196 0x22c03585e10a92 0x51405580b10872 0xf9c09d80bb0a66)) (q (w 0x10c40ca8165002a 0x1ae0d8807502ce 0x314064855501b9 0x59400a814903b6) (w 0x6c4043802b004e 0x21c015802d00d6 0x4cc00a83530aca 0x6d42694015802a))) (q (q (w 0x9e0128015802a 0x54096402b80c6 0x1ae0f5811280c7 0xc0bf860f03bd) (w 0x240e0825d0022 0x77c07e817680eb 0x44001817f00ea 0x34203ac0090382)) (q (w 0x240ad4087802a 0x79404380110006 0x12c08680750bce 0xfb41a284b6810f) (w 0x117c25c825f0812 0x1d4035882703c2 0x12c04382c904b2 0x12c29380150012)))) (q (q (q (w 0x1ac293881880d7 0xe1a035c0750096 0x99412d86650fe2 0x44050806b02ae) (w 0x472045c0751032 0x24600a80a50602 0x34c0ab80b5008d 0x25a049c06b00ea)) (q (w 0x84402e81ed0332 0x46008825d04b6 0x71404980870bd9 0x1292008c0090022) (w 0x12428b40878426 0x12c0a9815900f6 0x9a024c45f002a 0x44043407b89ce))) (q (q (w 0x1d402485e7095a 0xd440434011802a 0x1242f384ad00ea 0x54a008c0150022) (w 0x244012404980d6 0x21e00a80110902 0x962049c015039d 0x1d4043808b041e)) (q (w 0x6ec0cb40878092 0x1b8c12d8345005a 0x83c10a848f0022 0x21c108808b02e2) (w 0x12403a881902be 0x442408091004a 0x1e6a008c06b002a 0x540e84025802a))))))) (q (q (q (q (q (q (w 0x1ae00a812e8093 0xeca03ac01502dd 0x540894087802a 0x24600a85888117) (w 0x5a04dc0150295 0x540104017802a 0x5600a80288043 0x112c04583a500d5)) (q (w 0x1ae0a180ce8053 0x72026c2e30099 0x7c12e401d80ae 0x9a052c1c70c4a) (w 0x1401340ab8f2e 0x2c63f18026815f 0x9a05ec2090379 0x90401340c986de))) (q (q (w 0x2d605a808a8197 0x112a067c71b0115 0x28c04540d189c6 0x35e165808a8147) (w 0x1f206ec73b0115 0x49c1f5407d81fe 0x25c042867481c3 0x146028806281d3)) (q (w 0xf82002c0050195 0xafc08d40638eba 0x202065c2030dd2 0x136c16e40eb83d2) (w 0x2e407540f583ea 0x89a05cc26505b6 0x22a004c0090396 0xec04540bf817e)))) (q (q (q (w 0xde01b808a8077 0x22a01fc0d3007d 0x40404540e581ca 0x31606980c481d7) (w 0x22a07bc0d30205 0xf404540318062 0x37e06f808a807b 0x22a07fc5cb0115)) (q (w 0x81c04541018b9a 0x4163b0808a8207 0x22a084c5170115 0xa74045410b8e8a) (w 0x4463bf808a821b 0x22a089c70b0115 0x34c4274119909a 0x276069809c8237))) (q (q (w 0x22a08ec6150115 0x34c2f6411f8a42 0x4a6069821a824b 0x22a095c5830115) (w 0x95c045400b8016 0x4be329808a825b 0x22a026c04d0115 0x11404540998132)) (q (w 0x8e011808a808b 0x22a056c0ad0115 0x34c0a340b7816e 0x1a6034808a8263) (w 0x22a01ac0350115 0x1f6c0454133904e 0x1e603c808a826f 0x22a09cc39f0115))))) (q (q (q (q (w 0x304045407d80fa 0x15e02b808a8183 0x22a00ec01d0115 0x34c265413b90aa) (w 0xa60698028827b 0x722045c0f50115 0x1c6407040338066 0x3860e2822681a7)) (q (w 0x26a07ac2030261 0x6b412c40ed81da 0x1154020845a8263 0x37401d80728083) (w 0xd40e2808b0402 0x3740f08165017e 0x12c0914035838a 0x29a045c22502aa))) (q (q (w 0x29e35e81570206 0x33c005c1010015 0x5fc0e081de81bb 0x4c03d41018272) (w 0x4ac0f3813a80f7 0x2b4007800b04ba 0x29c35e81570096 0x7fa005c07d044a)) (q (w 0x254187825b03a6 0x1a0400780eb0566 0x2560a980d9068e 0x55c038803b01b9) (w 0x44a038c0f10d7a 0x4d2007c00f02c2 0xdc05140a780ae 0x42a056c0c100d2)))) (q (q (q (w 0x8c0ef817f01da 0x5dc0528109003e 0xb22011c0a7015a 0x1c08781c30132) (w 0x2b4011802a8133 0xc440a4023814e 0xc6051812f006e 0xde13280e304b5)) (q (w 0x174017819b03e5 0x1761308130805f 0x4040c1803b005d 0xd4038817701ce) (w 0x472017c05d014a 0x4da01ac5bf0326 0x1a400d80e5019a 0x4bc0968061006a))) (q (q (w 0x20200dc0bf0146 0x8a01ac0650ac6 0x29c00d802f0132 0x8e06984628037) (w 0x4bc096808b0d85 0xa1c03b80d9009a 0x85a017c0bf0036 0x6bc08281630aca)) (q (w 0x21404b810d0222 0x7c06782590a4e 0x6c01e810901b2 0x124049808e803f) (w 0x54c01681590082 0x11402586e30022 0x10c08182c90446 0x1b9c08f401180ae)))))) (q (q (q (q (q (w 0x4406c402d80ae 0x46017801f0036 0x37c38a83690069 0x12c3718211012a) (w 0x1f406c800b0446 0xb4164801b00ae 0x2e008801f005e 0x3c10880eb013d)) (q (w 0xc42007c52702be 0x3c06581dd01be 0xd540ab81830272 0x30c0528119102a) (w 0x1ea007c2030016 0xaa008c00b0062 0xc40098011001e 0x2e00583490016))) (q (q (w 0x2a007c15d010d 0x7407e4011868a 0x552009c00b016a 0x39200dc03d01fe) (w 0x4cc0aa80cd0542 0x4c02b80470e42 0x11c00d80050016 0x3f4005801300ae)) (q (w 0x1600583450016 0x4e02b80b7008d 0xf5419681f70be1 0x10c00980af09a2) (w 0x35c03c801b0e42 0x4402b8047016a 0x2c07e80050016 0x89a002c00b06a6)))) (q (q (q (w 0x2ba005c1c5068e 0xb8404340118bde 0x29440a81248027 0xfc280401b800a) (w 0x20c062401d800a 0x7e0928225022e 0x1401f86bf01a9 0x22406a402b8112)) (q (w 0xbe06d845a805b 0x170a018c0110009 0xd540154035838a 0xee01f86e28057) (w 0x3242328063090d 0x1fc07b83110fde 0x9cc05980bb059a 0x96400e81570f9e))) (q (q (w 0xb401d852704ba 0x760158009000a 0x55c3bc803f00cd 0xac004801d102a) (w 0x20544194009800a 0x15943788216803b 0x2143e781350bea 0x199402580fb01d2)) (q (w 0xd7401685e7038a 0xae004802d006a 0x36006835303c1 0x1f3c07a813d004d) (w 0x1fec00e8055013a 0x4541a4800d102a 0x2600280090056 0x6941f0400d8062))))) (q (q (q (q (w 0x2ba00ec18100ea 0x3e4224402b8012 0xbec22e83f507b2 0x6c00480050056) (w 0x72004c009001a 0x90c106804f006e 0x1c4c0a0860900be 0x8940028001003e)) (q (w 0x3cc02d83470006 0x82006c009068e 0x1824036401b8982 0xf82015c06b05b6) (w 0xdbc0ba845101f2 0x7407787e8805b 0x1fcc01740218042 0x6c0158021087a))) (q (q (w 0x8940598345000a 0xc00580090006 0x4002801f0012 0x149a005c0090006) (w 0x734293401b817a 0x6c16d8265070e 0x24001800d0037 0xdbc01684648043)) (q (w 0xac00e81688057 0x4c242402b81e6 0x8401583010a6e 0x38400580f3000a) (w 0x7c00680090006 0x240018001000a 0x119411483e08003 0x2e1b7881b02ea)))) (q (q (q (w 0x6c00583530161 0x164432800306aa 0x1400480010692 0x402c88650022) (w 0x32a000c0050012 0xe10180390a96 0x3f2004c00101cd 0x406c400b8002)) (q (w 0x10c07e8022801b 0x3421e80010012 0x4e0a885268023 0x4600081650021) (w 0x12da00dc00102c9 0x112c1fb80a9024e 0x44005800509c6 0x24021800d01e6))) (q (q (w 0x5c0298028803f 0xf7c1998090802f 0x8604d800501de 0xf0c0ae80ef02d9) (w 0x2e401083fd07c6 0x39c021800b003e 0x3cc0088001000a 0x138c1fb4021801a)) (q (w 0x2e400784508047 0x1407384e30896 0x840008401089e 0x3e008800d01e6) (w 0x20412981850631 0x17400982650eda 0x3cc00f801d0002 0x140078011001a)))))))) (q (q (q (q (w 0x219408d400f8036 0x1ff2008c005014a 0x4e0ec81210d3a 0xfac07380910085) (w 0x116c046800d08c6 0x40b2843d0016 0x9425b401b800a 0x6c07984e3094a)) (q (w 0x10c002800d0016 0x8c00081650012 0x59400680f3000a 0xf7a00ec01b0002) (w 0xfea00fc01501f2 0x34002801f002a 0xf2a00ac01d0036 0x541f4844f0452))) (q (q (w 0x40b2800d000a 0x50409440158036 0x760008005014a 0x28408380510021) (w 0x740218017000e 0x2c00680f3000a 0x54000800f02ca 0x81400c8128802f)) (q (w 0x1405080a50022 0x54000800f0023 0x543cb8027002e 0x1200bc00b000a) (w 0x5c00d80f301a2 0x5e0008165001a 0x5c01380010021 0x2c00280150f2e)))) (q (q (w 0x1bc36b4011801e 0x31c100803900e6 0x240198001038a 0x4a004c00f0016) (w 0x1c052817f0006 0x3c0b2800d000a 0x24008801b0002 0x400480aa8003)) (w 0x5f4000c0050016 0x60bd80008007 0x800304b9 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576631 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2043,(R Z3944 u78 78),(R u65 Z24 65)⟩,⟨(R u82 Z909 82),Z2537,Z4110,(R u82 Z909 82)⟩,⟨Z1215,(R u63 Z2826 63),Z1215,Z1215⟩,⟨(R u98 Z1730 98),Z3221,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z2151 98),Z4014,(R u65 Z129 65)⟩,⟨Z969,(R u123 Z2635 123),Z4152,Z969⟩,⟨(R u82 Z1325 82),(R u123 Z2941 123),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1791,(R u63 Z3245 63),Z1791,Z1791⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u123 Z2212 123),Z4038,(R (R Z378 u16 16) u136 136)⟩,⟨Z1065,Z2700,Z1065,Z1065⟩,⟨Z1404,Z3017,Z1404,Z1404⟩,⟨(R u109 Z1886 109),Z3849,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨Z575,(R u112 (R u109 Z2356 109) 112),(R Z4076 u96 96),Z575⟩,⟨Z1161,Z2787,Z1161,Z1161⟩,⟨(R u93 Z1535 93),(R (R Z3094 u59 59) u188 188),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z1983 u167 167),(R Z3917 u72 72),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2060 u72 72),(R Z3957 u78 78),(R u65 Z28 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2561 18) 34),Z4117,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1260 u29 29),Z2901,(R Z1260 u29 29),(R Z1260 u29 29)⟩,⟨(R u98 Z1737 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z233 65),Z2170,Z4021,(R u65 Z233 65)⟩,⟨(R u82 Z1000 82),Z2652,Z4156,(R u82 Z1000 82)⟩,⟨Z1341,(R u123 Z2954 123),Z1341,Z1341⟩,⟨Z1798,(R u63 Z3266 63),Z1798,Z1798⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2250 112),Z4045,(R u65 Z447 65)⟩,⟨(R u82 Z1107 82),(R Z2726 u181 181),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1443 u76 76) u96 96),(R u127 (R u123 Z3051 123) 127),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z1894,(R Z3900 u72 72),Z1894,Z1894⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2363 109),Z4082,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2802,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 Z1571 63),(R u123 Z3105 123),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z1991,(R Z3923 u76 76),Z1991,Z1991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z2097 109),(R Z3988 u96 96),(R u65 Z32 65)⟩,⟨Z949,(R u98 (R u82 Z2587 82) 98),Z4121,Z949⟩,⟨(R u93 Z1273 93),(R (R Z2909 u119 119) u128 128),(R u93 Z1273 93),(R u93 Z1273 93)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z3232 63),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2195 u59 59) u171 171),Z4028,(R u79 Z340 79)⟩,⟨(R u82 Z1011 82),Z2690,Z4160,(R u82 Z1011 82)⟩,⟨Z1370,Z2992,Z1370,Z1370⟩,⟨(R u98 Z1836 98),(R u63 Z3273 63),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z512,(R u112 Z2266 112),Z4049,Z512⟩,⟨(R u82 Z1120 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),(R u127 (R u123 Z3061 123) 127),(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,⟨(R u98 Z1936 98),(R Z3906 u72 72),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R u112 (R u80 Z2474 80) 112),Z4096,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,(R u63 Z2811 63),Z1191,Z1191⟩,⟨(R (R Z1630 u16 16) u160 160),(R u63 Z3126 63),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z3929 u76 76),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2114,Z4006,(R u65 Z125 65)⟩,⟨Z962,(R (R Z2619 u59 59) u179 179),Z4144,Z962⟩,⟨(R u18 Z1297 18),Z2919,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1778,(R u63 Z3238 63),Z1778,Z1778⟩⟩,⟨⟨(R u79 Z344 79),(R u123 Z2204 123),Z4032,(R u79 Z344 79)⟩,⟨(R u93 Z1057 93),Z2695,Z4164,(R u93 Z1057 93)⟩,⟨(R Z1388 u95 95),Z3010,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1850,Z3496,Z1850,Z1850⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),(R Z4072 u96 96),(R u79 Z555 79)⟩,⟨(R Z1154 u151 151),Z2755,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1500,Z3071,Z1500,Z1500⟩,⟨(R u98 Z1948 98),(R Z3913 u72 72),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u82 Z902 82),Z2488,Z4103,(R u82 Z902 82)⟩,⟨Z1199,(R u63 Z2820 63),Z1199,Z1199⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3199 u190 190),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2021,(R Z3937 u76 76),Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z2045 112),(R Z3949 u78 78),(R u65 Z25 65)⟩,⟨(R u82 Z910 82),Z2538,Z4111,(R u82 Z910 82)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2859,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u98 Z1731 98),Z3222,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z2154 98),Z4016,(R u65 Z130 65)⟩,⟨(R u82 Z997 82),(R u123 Z2640 123),Z4153,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R u123 Z2942 123),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1794,(R u63 Z3246 63),Z1794,Z1794⟩⟩,⟨⟨(R u1 Z420 1),(R Z2218 u111 111),Z4039,(R u1 Z420 1)⟩,⟨(R u93 Z1069 93),(R Z2721 u181 181),(R u93 Z1069 93),(R u93 Z1069 93)⟩,⟨Z1413,(R u127 (R u123 Z3045 123) 127),Z1413,Z1413⟩,⟨(R u109 Z1887 109),(R (R Z3895 u72 72) u76 76),(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩,⟨⟨Z585,(R u112 (R u109 Z2357 109) 112),(R Z4077 u96 96),Z585⟩,⟨Z1167,Z2788,Z1167,Z1167⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z3096 u59 59) u188 188),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z1984 u167 167),(R (R Z3918 u76 76) u78 78),(R Z1984 u167 167),(R Z1984 u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2064,(R Z3959 u78 78),(R u65 Z29 65)⟩,⟨Z917,(R u98 (R u82 Z2577 82) 98),Z4118,Z917⟩,⟨(R u93 Z1262 93),Z2904,(R u93 Z1262 93),(R u93 Z1262 93)⟩,⟨(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2172,Z4022,(R u65 Z239 65)⟩,⟨(R u82 Z1007 82),Z2678,Z4157,(R u82 Z1007 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R Z2963 u125 125),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨(R u98 Z1826 98),(R u63 Z3268 63),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z452 65),(R u112 Z2254 112),Z4046,(R u65 Z452 65)⟩,⟨(R u82 Z1109 82),Z2732,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u127 (R u123 Z3055 123) 127),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u109 Z1898 109),(R Z3901 u72 72),(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2367 112),Z4090,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2804,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1627 u16 16) u160 160),Z3111,(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩,⟨Z1997,(R (R Z3925 u76 76) u96 96),Z1997,Z1997⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u109 Z2102 109),Z3992,(R (R u65 Z34 65) u66 66)⟩,⟨Z950,Z2594,Z4122,Z950⟩,⟨(R u93 Z1274 93),(R (R Z2910 u119 119) u128 128),(R u93 Z1274 93),(R u93 Z1274 93)⟩,⟨Z1746,(R u63 Z3234 63),Z1746,Z1746⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2196 u59 59) u171 171),Z4029,(R u79 Z341 79)⟩,⟨Z1023,Z2691,Z4161,Z1023⟩,⟨(R u123 Z1371 123),Z2997,(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨(R u98 Z1837 98),Z3324,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z522,(R Z2273 u76 76),(R Z4066 u96 96),Z522⟩,⟨Z1129,(R (R Z2748 u119 119) u125 125),Z1129,Z1129⟩,⟨(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),(R u127 (R u123 Z3062 123) 127),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125)⟩,⟨(R u98 Z1937 98),(R Z3907 u72 72),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R u112 (R u80 Z2476 80) 112),Z4098,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R u63 Z2814 63),Z1192,Z1192⟩,⟨(R (R Z1631 u16 16) u160 160),(R u63 Z3135 63),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z3933 u76 76),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2117,Z4008,(R u65 Z126 65)⟩,⟨Z964,Z2624,Z4146,Z964⟩,⟨(R u82 Z1316 82),(R (R Z2933 u59 59) u185 185),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1779,(R u63 Z3239 63),Z1779,Z1779⟩⟩,⟨⟨Z345,(R u123 Z2206 123),Z4033,Z345⟩,⟨(R u93 Z1058 93),Z2696,Z4165,(R u93 Z1058 93)⟩,⟨Z1394,Z3013,Z1394,Z1394⟩,⟨Z1852,Z3559,Z1852,Z1852⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),(R Z4073 u96 96),(R u79 Z556 79)⟩,⟨(R Z1155 u151 151),Z2781,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1513,Z3083,Z1513,Z1513⟩,⟨Z1958,(R Z3914 u72 72),Z1958,Z1958⟩⟩,⟨⟨(R u82 Z903 82),Z2499,Z4107,(R u82 Z903 82)⟩,⟨Z1200,(R u63 Z2821 63),Z1200,Z1200⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3200 u190 190),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u112 Z2039 112),(R Z3938 u76 76),(R u112 Z2039 112),(R u112 Z2039 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z2051 112),(R Z3950 u78 78),(R u65 Z26 65)⟩,⟨(R u82 Z912 82),Z2539,Z4112,(R u82 Z912 82)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2897,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u98 Z1735 98),Z3223,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z2157 98),Z4017,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z998 82),(R Z2643 u119 119),Z4154,(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R u123 Z2952 123),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1795,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1795,Z1795⟩⟩,⟨⟨(R u65 Z441 65),Z2223,Z4043,(R u65 Z441 65)⟩,⟨Z1072,(R Z2722 u181 181),Z1072,Z1072⟩,⟨Z1429,(R u127 (R u123 Z3049 123) 127),Z1429,Z1429⟩,⟨(R u109 Z1892 109),(R (R Z3896 u72 72) u78 78),(R u109 Z1892 109),(R u109 Z1892 109)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R u112 (R u109 Z2358 109) 112),(R Z4078 u96 96),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2793,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 Z1560 63),(R u123 Z3099 123),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z1985,(R Z3921 u76 76),Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z2091 109),Z3982,(R u65 Z30 65)⟩,⟨Z935,(R u98 (R u82 Z2583 82) 98),Z4119,Z935⟩,⟨(R u93 Z1267 93),(R (R Z2906 u119 119) u128 128),(R u93 Z1267 93),(R u93 Z1267 93)⟩,⟨(R u98 Z1740 98),(R (R Z3227 u125 125) u128 128),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z300,(R (R Z2191 u59 59) u171 171),Z4023,Z300⟩,⟨(R u82 Z1009 82),Z2679,Z4158,(R u82 Z1009 82)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2966,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨(R u98 Z1827 98),(R u63 Z3269 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z455 u77 77),(R u112 Z2255 112),Z4047,(R Z455 u77 77)⟩,⟨(R u82 Z1113 82),Z2736,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u127 (R u123 Z3056 123) 127),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z1901,(R (R Z3903 u72 72) u96 96),Z1901,Z1901⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2369 112),Z4092,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2805,Z1182,Z1182⟩,⟨(R Z1628 u160 160),(R Z3123 u128 128),(R Z1628 u160 160),(R Z1628 u160 160)⟩,⟨(R (R Z2005 u111 111) u119 119),(R Z3927 u76 76),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z2103 109),Z3994,(R u65 Z115 65)⟩,⟨Z960,(R (R Z2615 u59 59) u179 179),Z4123,Z960⟩,⟨(R u93 Z1280 93),(R Z2911 u128 128),(R u93 Z1280 93),(R u93 Z1280 93)⟩,⟨Z1763,(R u63 Z3235 63),Z1763,Z1763⟩⟩,⟨⟨Z342,(R u123 Z2199 123),Z4030,Z342⟩,⟨(R u93 Z1051 93),Z2692,Z4162,(R u93 Z1051 93)⟩,⟨Z1381,Z3003,Z1381,Z1381⟩,⟨(R u98 Z1839 98),Z3328,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u109 Z2307 109),(R Z4067 u96 96),(R u79 Z550 79)⟩,⟨(R Z1151 u151 151),(R (R Z2752 u119 119) u125 125),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R u127 (R u123 Z3063 123) 127),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125)⟩,⟨(R u98 Z1942 98),(R Z3911 u72 72),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R u112 (R u80 Z2479 80) 112),Z4100,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1196,(R u63 Z2815 63),Z1196,Z1196⟩,⟨(R (R Z1632 u16 16) u160 160),Z3177,(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z3935 u76 76),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2145 98),Z4010,(R u65 Z127 65)⟩,⟨Z966,(R u123 Z2628 123),Z4148,Z966⟩,⟨(R u82 Z1319 82),(R (R Z2934 u59 59) u185 185),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1780,(R u63 Z3240 63),Z1780,Z1780⟩⟩,⟨⟨(R u79 Z346 79),(R u123 Z2210 123),(R Z4035 u96 96),(R u79 Z346 79)⟩,⟨(R u93 Z1063 93),Z2697,Z4166,(R u93 Z1063 93)⟩,⟨Z1400,Z3015,Z1400,Z1400⟩,⟨(R u109 Z1880 109),Z3771,(R u109 Z1880 109),(R u109 Z1880 109)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z4074 u96 96),(R u79 Z557 79)⟩,⟨Z1156,Z2782,Z1156,Z1156⟩,⟨Z1516,(R (R Z3092 u59 59) u188 188),Z1516,Z1516⟩,⟨(R Z1979 u167 167),(R Z3915 u72 72),(R Z1979 u167 167),(R Z1979 u167 167)⟩⟩,⟨⟨(R u82 Z906 82),Z2513,Z4108,(R u82 Z906 82)⟩,⟨Z1202,(R u63 Z2823 63),Z1202,Z1202⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3201 u190 190),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2040,(R Z3939 u76 76),Z2040,Z2040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z2054 112),(R Z3954 u78 78),(R u65 Z27 65)⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2551 18) 34),Z4113,(R u82 Z914 82)⟩,⟨Z1235,Z2898,Z1235,Z1235⟩,⟨(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2160 98),(R Z4019 u96 96),(R u65 Z232 65)⟩,⟨(R u82 Z999 82),Z2647,Z4155,(R u82 Z999 82)⟩,⟨Z1337,(R u123 Z2953 123),Z1337,Z1337⟩,⟨Z1796,(R u63 Z3265 63),Z1796,Z1796⟩⟩,⟨⟨(R u65 Z446 65),Z2233,Z4044,(R u65 Z446 65)⟩,⟨(R u82 Z1103 82),(R Z2724 u181 181),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1442 u96 96),(R u127 (R u123 Z3050 123) 127),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u109 Z1893 109),(R Z3899 u72 72),(R u109 Z1893 109),(R u109 Z1893 109)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u109 Z2361 109),Z4080,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2794,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 Z1562 63),(R u123 Z3100 123),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z1988,(R Z3922 u76 76),Z1988,Z1988⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z2096 109),Z3984,(R u65 Z31 65)⟩,⟨Z948,(R u98 (R u82 Z2586 82) 98),Z4120,Z948⟩,⟨(R u93 Z1268 93),(R (R Z2907 u119 119) u128 128),(R u93 Z1268 93),(R u93 Z1268 93)⟩,⟨(R u98 Z1742 98),(R Z3228 u125 125),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z310,(R (R Z2193 u59 59) u171 171),Z4027,Z310⟩,⟨(R u82 Z1010 82),Z2680,Z4159,(R u82 Z1010 82)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2991,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨(R u98 Z1828 98),(R u63 Z3271 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z495,(R u112 Z2261 112),Z4048,Z495⟩,⟨(R u82 Z1115 82),Z2745,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u93 Z1478 93),(R u127 (R u123 Z3057 123) 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u98 Z1932 98),(R Z3905 u72 72),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R u63 Z2399 63),Z4094,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,(R u63 Z2808 63),Z1190,Z1190⟩,⟨(R (R Z1629 u16 16) u160 160),(R u63 Z3125 63),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩,⟨(R Z2006 u111 111),(R Z3928 u76 76),(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z2109 109),Z3996,(R u65 Z117 65)⟩,⟨Z961,(R (R Z2616 u59 59) u179 179),Z4142,Z961⟩,⟨Z1285,Z2912,Z1285,Z1285⟩,⟨Z1777,(R u63 Z3236 63),Z1777,Z1777⟩⟩,⟨⟨(R u79 Z343 79),Z2200,Z4031,(R u79 Z343 79)⟩,⟨Z1053,Z2693,Z4163,Z1053⟩,⟨(R u123 Z1383 123),Z3004,(R u123 Z1383 123),(R u123 Z1383 123)⟩,⟨(R u98 Z1841 98),Z3493,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z4068 u96 96),(R u79 Z551 79)⟩,⟨(R Z1153 u151 151),Z2753,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R u123 Z3068 123),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u98 Z1943 98),(R Z3912 u72 72),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u82 Z901 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4102,(R u82 Z901 82)⟩,⟨Z1197,(R u63 Z2817 63),Z1197,Z1197⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3198 u190 190),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2011,(R Z3936 u76 76),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2148 98),Z4012,(R u65 Z128 65)⟩,⟨Z967,(R u123 Z2629 123),Z4150,Z967⟩,⟨(R u82 Z1323 82),(R (R Z2938 u59 59) u185 185),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1781,(R u63 Z3244 63),Z1781,Z1781⟩⟩,⟨⟨(R Z349 u72 72),Z2211,Z4037,(R Z349 u72 72)⟩,⟨(R u93 Z1064 93),Z2699,Z4167,(R u93 Z1064 93)⟩,⟨Z1401,Z3016,Z1401,Z1401⟩,⟨Z1881,Z3823,Z1881,Z1881⟩⟩,⟨⟨(R Z562 u76 76),Z2329,(R Z4075 u96 96),(R Z562 u76 76)⟩,⟨Z1158,Z2783,Z1158,Z1158⟩,⟨(R u93 Z1533 93),(R (R Z3093 u59 59) u188 188),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z1982 u167 167),(R Z3916 u72 72),(R Z1982 u167 167),(R Z1982 u167 167)⟩⟩,⟨⟨(R u82 Z907 82),Z2525,Z4109,(R u82 Z907 82)⟩,⟨Z1212,(R u63 Z2824 63),Z1212,Z1212⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3220,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u112 Z2042 112),(R Z3943 u78 78),(R u112 Z2042 112),(R u112 Z2042 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
