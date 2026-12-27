import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100067235512366) (lf 90119) (lf 90119)) (lf 3825606697) (lf 129207314768011) (lf 16980549813)) (node (node (lf 43433863553039) (lf 16912449603) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 981901281160872082) (lf 3408175)) (node (lf 87421443301523) (lf 3825655859) (lf 68725987057741) (lf 3441003)) (node (lf 10671579287) (lf 139100905906333) (lf 16175145161) (lf 128653061865496))) (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 15906480331) (lf 1711436585126035516)) (node (node (lf 113811198697611) (lf 16912449622) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 16443416725) (lf 3277117)) (node (lf 972861642219094152) (lf 35737953443865) (lf 139103053652125) (lf 3277175)) (node (lf 15101075613) (lf 811075) (lf 129758144512202) (lf 10469810204))) (node (node (node (lf 1006739467) (lf 119859250413626) (lf 1006739467) (lf 1006739467)) (lf 8633913990596238000266) (lf 13893198023) (lf 3514795)) (node (node (lf 1812111379) (lf 16913309820) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 12691760790363645214744) (lf 3293515)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 193520556802128) (lf 10939924496)) (node (lf 1466531) (lf 1026937276964864194) (lf 139104396091597) (lf 123155906297886))) (node (node (node (lf 13624500363) (lf 131954281152576) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 132505178595529) (lf 3440927)) (node (lf 1220629) (lf 3825639475) (lf 14832853203) (lf 3539291)) (node (lf 51131384569883) (lf 95509714830349899516968988) (lf 893029) (lf 85772107743256)) (node (lf 30239724199943) (lf 15638012103) (lf 132506990543024) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 8634058124478159274122) (lf 25099419702)) (node (node (lf 25840603750407) (lf 123159127523406) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688749) (lf 5704933397) (lf 3162419)) (node (lf 100615985488019) (lf 3691405351) (lf 139103322218715) (lf 3309933)) (node (lf 12953313437) (lf 1581121) (lf 16175145161) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 15906611405) (lf 139104597409980)) (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 5839151175) (lf 3473729)) (node (lf 32437673631771) (lf 33539064487979) (lf 9298167940976811278492) (lf 3219847)) (node (lf 15101075601) (lf 1859779) (lf 129207784521898) (lf 138548935098396))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 3020251149) (lf 1712209) (lf 3326221)) (node (lf 5570224147) (lf 102816619602099) (lf 15101272265) (lf 3457359)) (node (lf 102814874558603) (lf 35738222026797) (lf 1843421) (lf 105562780467216)) (node (lf 1384611) (lf 13893181639) (lf 8855504637150434525356) (lf 131951999451166))) (node (node (node (lf 9887797121270329483274) (lf 704579) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349391) (lf 132505178579089) (lf 3178789)) (node (lf 954862087519248530) (lf 4094107701) (lf 14698569931) (lf 3408225)) (node (lf 14832345243) (lf 139101174472891) (lf 1941733) (lf 95667712540696)) (node (lf 11745435815) (lf 14564270217) (lf 16443400371) (lf 1335382)))) (node (node (node (node (lf 1335435) (lf 123156980039726) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 7315497035) (lf 1999064)) (node (node (lf 96216999387275) (lf 131955220676686) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446959) (lf 14564368595) (lf 3522871)) (node (lf 48929945346069) (lf 12282380454) (lf 121510733389981) (lf 3457393)) (node (lf 12953313425) (lf 175926223011888) (lf 59930564976683) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 1695823) (lf 3162371)) (node (node (lf 9731956877) (lf 15369764960) (lf 9731956877) (lf 9731956877)) (lf 132504104607917) (lf 1777753) (lf 3178821)) (node (lf 32437539397643) (lf 1414163272302936090) (lf 1794255) (lf 3473789)) (node (lf 1008911880251703440) (lf 1679555) (lf 68727060930637) (lf 100066161770526))) (node (node (node (lf 5033517067) (lf 13087801408) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 62127843434569) (lf 3522841)) (node (lf 12013707411) (lf 12550840499) (lf 1008925627771322520) (lf 3359063)) (node (lf 102815008776331) (lf 68723570860085) (lf 15101305049) (lf 9664380944)) (node (lf 1482921) (lf 1646665) (lf 1657386792527921232) (lf 12214255651))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 3309861)) (node (lf 30238650343447) (lf 7852236853) (lf 1810525) (lf 3539297)) (node (lf 17044242358287) (lf 139100906021037) (lf 15571108038) (lf 10201096216)) (node (lf 100617059360903) (lf 58829979639883) (lf 16376283314) (lf 15033720928)))) (node (node (node (node (lf 873787397950750854) (lf 131953073193006) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747504683) (lf 6241755149) (lf 68726792364093)) (node (node (lf 96217938927759) (lf 827478) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 14832836821) (lf 3391803)) (node (lf 10268893333) (lf 35737953558581) (lf 139103322218701) (lf 3277173)) (node (lf 12953297049) (lf 1597507) (lf 1630361895557480490) (lf 113260167282716))) (node (node (node (lf 22541666230281) (lf 12482797626) (lf 22541666230281) (lf 22541666230281)) (lf 129204361715851) (lf 1504246261309030414) (lf 3326211)) (node (node (lf 14027202705) (lf 15705350250) (lf 14027202705) (lf 14027202705)) (lf 132503030800529) (lf 53332287348761) (lf 3293509)) (node (lf 32437673615371) (lf 103916399583387) (lf 1843297) (lf 83572547584016)) (node (lf 417827) (lf 1876169) (lf 132507057873069) (lf 13087522846))) (node (node (node (lf 11476787339) (lf 123158187999296) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 62128917192781) (lf 3490077)) (node (lf 14161207443) (lf 12282388627) (lf 1558296054712647754) (lf 3359067)) (node (lf 8043492070650799079562) (lf 68723839311925) (lf 1925347) (lf 15369109520)) (node (lf 1876149) (lf 7047159881) (lf 1657386792259289136) (lf 12885426211))) (node (node (node (lf 17043571204103) (lf 15704342595) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 12470386349580669698066) (lf 3244331)) (node (lf 47830836371475) (lf 12685058197) (lf 68725718605909) (lf 3211625)) (node (lf 1288046537603203086) (lf 106115557073053) (lf 15168225446) (lf 119856968712216)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 2072821) (lf 16107044899))))) (node (node (node (node (node (lf 155655) (lf 102266258800686) (lf 155655) (lf 155655)) (lf 3288670217) (lf 8043708269824413548682) (lf 16980549845)) (node (node (lf 25840603750411) (lf 16913031292) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 1744981) (lf 3457327)) (node (lf 100615582834835) (lf 31339772698647) (lf 53332555702301) (lf 3457387)) (node (lf 10671546511) (lf 7084401006900703232156) (lf 16175145129) (lf 131951596797976))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (lf 90067113590792198824411146) (lf 13758980237) (lf 139104664527037)) (node (node (lf 96217938911367) (lf 123159932829786) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783081) (lf 5973401683) (lf 3350935)) (node (lf 1269787) (lf 11511056563710617616424) (lf 9298167940976811344076) (lf 3342711)) (node (lf 12953264273) (lf 1630403) (lf 129758144512170) (lf 15369207836))) (node (node (node (lf 2885787659) (lf 123157785346106) (lf 2885787659) (lf 2885787659)) (lf 1417261) (lf 113813078204559) (lf 3547567)) (node (node (lf 3422724115) (lf 131957099724906) (lf 3422724115) (lf 3422724115)) (lf 32439284441139) (lf 15101272277) (lf 3342667)) (node (lf 102815008792731) (lf 102816283967642) (lf 193520556769360) (lf 95667175669776)) (node (lf 1859747) (lf 1630279) (lf 139104396091565) (lf 10604027934))) (node (node (node (lf 15944059559947) (lf 138551351017536) (lf 15944059559947) (lf 15944059559947)) (lf 15906218125) (lf 132506252353743) (lf 3473695)) (node (lf 15944596496403) (lf 4094074931) (lf 14832853195) (lf 3244381)) (node (lf 10478164998020038606868) (lf 106115557187765) (lf 958565) (lf 86871619387416)) (node (lf 10846928731713944436742) (lf 14564335817) (lf 132506722107568) (lf 13825064995)))) (node (node (node (node (lf 1335431) (lf 113261375242286) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 1679437) (lf 16443580633)) (node (node (lf 43432789794823) (lf 13825253454) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622121) (lf 7852466261) (lf 3326259)) (node (lf 100615985488007) (lf 3691405335) (lf 139103053766869) (lf 3285391)) (node (lf 15100797085) (lf 35738222010417) (lf 16175145129) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 14832738445) (lf 139104597278908)) (node (node (lf 10035389073414974177288) (lf 131956025983066) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132504104607919) (lf 5839151127) (lf 3506497)) (node (lf 50029859676187) (lf 33539064422427) (lf 1843419) (lf 3375485)) (node (lf 1008893188419813520) (lf 696393) (lf 1941613) (lf 10603487262))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 53331750412365) (lf 3457297)) (node (lf 3422773267) (lf 100617462112403) (lf 123709622395033) (lf 3490127)) (node (lf 120407060603019) (lf 35738222026781) (lf 15101272273) (lf 9664225296)) (node (lf 1417379) (lf 13490512007) (lf 9298226494919463764140) (lf 138549069316126))) (node (node (node (lf 9887797121271134789642) (lf 1597526) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11142049619144025096206) (lf 132506252353737) (lf 3195173)) (node (lf 1237015) (lf 3825639445) (lf 14698569883) (lf 3473761)) (node (lf 14832607389) (lf 103916399665309) (lf 2007269) (lf 100065759117336)) (node (lf 100616656707719) (lf 15638012041) (lf 15235440819) (lf 14630469667)))) (node (node (node (node (lf 1597579) (lf 11677769774) (lf 1597579) (lf 1597579)) (lf 15637749897) (lf 6241787981) (lf 16376463576)) (node (node (lf 113809185431691) (lf 138552290541646) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 14832804051) (lf 3178809)) (node (lf 48932092846103) (lf 12282380438) (lf 139103053766813) (lf 3482023)) (node (lf 15100797073) (lf 175926222979120) (lf 1630362445917470794) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 44535523139599) (lf 3187075)) (node (node (lf 11879456911) (lf 128657893703776) (lf 11879456911) (lf 11879456911)) (lf 132503030833297) (lf 53332287348821) (lf 3195205)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 1794207) (lf 3506557)) (node (lf 1008911880117485712) (lf 1745091) (lf 110016382146554406048989228) (lf 102265185058846))) (node (node (node (lf 11476770955) (lf 113262583201856) (lf 11476770955) (lf 11476770955)) (lf 90673421238059478307651596) (lf 62128917192783) (lf 3244315)) (node (lf 14161191059) (lf 12148170899) (lf 1794139) (lf 3424599)) (node (lf 120409073901723) (lf 68723570860077) (lf 15101305041) (lf 119856431841296)) (node (lf 1876137) (lf 5973286983) (lf 1657386792527921200) (lf 12215148598))) (node (node (node (lf 918828891648401546) (lf 15033983072) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360112928808026126) (lf 1728595) (lf 3326245)) (node (lf 47830836387863) (lf 12685058227) (lf 53332555817045) (lf 3162467)) (node (lf 157232243359766) (lf 139100906021021) (lf 15571108006) (lf 13087473688)) (node (lf 12282355879) (lf 99739700883462732043010058) (lf 15168323762) (lf 1335397)))) (node (node (node (node (lf 1006706695) (lf 138550143057966) (lf 1006706695) (lf 1006706695)) (lf 58827026571307) (lf 7315496973) (lf 1711436585663037532)) (node (node (lf 113810124972175) (lf 1876054) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 16443449557) (lf 3473723)) (node (lf 14563877015) (lf 35737953558569) (lf 123709890863261) (lf 3309941)) (node (lf 15100780697) (lf 581699) (lf 130307900334251) (lf 10469687324))) (node (node (node (lf 92918464454791) (lf 13087752250) (lf 92918464454791) (lf 92918464454791)) (lf 129205167022219) (lf 1504245711217672206) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 16107044965) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607889) (lf 48934106505241) (lf 3342661)) (node (lf 50029859659787) (lf 102816351084699) (lf 53332555800657) (lf 85771570872336)) (node (lf 811043) (lf 1745101) (lf 139104127639757) (lf 113260301500446))) (node (node (node (lf 13624270987) (lf 12885729344) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 62128917192777) (lf 3522845)) (node (lf 12013756563) (lf 12550824083) (lf 1558296054712647706) (lf 3391835)) (node (lf 8043618172539877081226) (lf 35738221912093) (lf 1876069) (lf 128652524994576)) (node (lf 1026919682631073954) (lf 5973286921) (lf 132507057856689) (lf 12886237248))) (node (node (node (lf 43431850270727) (lf 15705071722) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688294) (lf 14698586323) (lf 3309867)) (node (lf 30238650327047) (lf 16443220149) (lf 68725718605853) (lf 3342697)) (node (lf 1302683) (lf 139101174472877) (lf 1908841) (lf 123155503644696)) (node (lf 1384489) (lf 129207314784459) (lf 2007253) (lf 16107462768))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105564793733166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 8634004080183119200394) (lf 16980549813)) (node (node (lf 43432789794827) (lf 13825130574) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 5973385299) (lf 3506479)) (node (lf 100615985504407) (lf 3825655847) (lf 68725987057693) (lf 3506539)) (node (lf 10671595673) (lf 9298010295745849426076) (lf 1908937) (lf 138548666662936))) (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 90068884478223274941366282) (lf 14832771277) (lf 139104127525053)) (node (node (lf 113811198697607) (lf 14630559834) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 5973401671) (lf 3375425)) (node (lf 17044376608787) (lf 11511025036863824265240) (lf 8265136760400524181660) (lf 3449251)) (node (lf 15100747921) (lf 1663171) (lf 129758144315562) (lf 128653330300956))) (node (node (node (lf 5033271307) (lf 12483076154) (lf 5033271307) (lf 5033271307)) (lf 3288703019) (lf 13893165199) (lf 3383707)) (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 123709622493337) (lf 3359055)) (node (lf 102814874558611) (lf 1548349) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 434221) (lf 47834058006599) (lf 132507057627309) (lf 15369224222))) (node (node (node (lf 24740957921293) (lf 13825065027) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486540) (lf 132505178595473) (lf 3490079)) (node (lf 29139004497941) (lf 3557187605) (lf 14832853147) (lf 3318163)) (node (lf 10478164998020038606860) (lf 106115557187757) (lf 1876195) (lf 10200834072)) (node (lf 100617059377319) (lf 15638077641) (lf 16443531475) (lf 13825761358)))) (node (node (node (node (lf 1597575) (lf 11677646894) (lf 1597575) (lf 1597575)) (lf 11342766217) (lf 5436448843) (lf 16376463576)) (node (node (lf 43433863536647) (lf 15369617486) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688745) (lf 5973385237) (lf 3359031)) (node (lf 711652314142883974) (lf 3691307031) (lf 121510733455517) (lf 3375473)) (node (lf 10671562897) (lf 1441187618913452080) (lf 15638012073) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 15906480269) (lf 139104060407996)) (node (node (lf 10035389090457605750796) (lf 138553095848026) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030849681) (lf 5839052823) (lf 3522881)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 1843407) (lf 3391869)) (node (lf 1008911880251736216) (lf 11953940565911115726914) (lf 68727060930667) (lf 10940039198))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 62127843434573) (lf 3490065)) (node (lf 5570256915) (lf 12282405043) (lf 15101272217) (lf 3539279)) (node (lf 120409073885339) (lf 68723839311931) (lf 1843417) (lf 13087408144)) (node (lf 1482915) (lf 13893165191) (lf 9298240007367613317292) (lf 11677319203))) (node (node (node (lf 112709673787531) (lf 14630469699) (lf 112709673787531) (lf 112709673787531)) (lf 1360113478899417126) (lf 132505178546321) (lf 3227941)) (node (lf 17044108140563) (lf 7852204085) (lf 14698504347) (lf 3490145)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 15638225063) (lf 102264782405656)) (node (lf 12282306727) (lf 8560262142083443769480) (lf 16376414418) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 15369355310) (lf 1335443) (lf 1335443)) (lf 1044931881915957384) (lf 7315529805) (lf 1900760)) (node (node (lf 96216999387271) (lf 14630469718) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605713) (lf 16443416787) (lf 3211577)) (node (lf 10330573028832560988180) (lf 12282282134) (lf 139103322218709) (lf 3506545)) (node (lf 15101075615) (lf 12953559217) (lf 1630362445917470762) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082649227) (lf 1504246261309063238) (lf 3227907)) (node (node (lf 14026940559) (lf 131956428636256) (lf 14026940559) (lf 14026940559)) (lf 106114751733905) (lf 48934106603545) (lf 3227973)) (node (lf 32437673615379) (lf 103916399648939) (lf 1695903) (lf 3539325)) (node (lf 319523) (lf 1679561) (lf 139104396091627) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 12885606464) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 53331750412305) (lf 3375389)) (node (lf 10403111059) (lf 102816619585683) (lf 51133398278219) (lf 3539287)) (node (lf 120409073868947) (lf 68723570860061) (lf 1859683) (lf 123154966773776)) (node (lf 1482925) (lf 5973352521) (lf 13577312604388730732592) (lf 12482723875))) (node (node (node (lf 1171471) (lf 1597541) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 50033618231379) (lf 3162407)) (node (lf 47832447000599) (lf 12148170901) (lf 68725987057755) (lf 3309923)) (node (lf 157232243359758) (lf 106115557138589) (lf 127558517047462) (lf 113259898847256)) (node (lf 11745419399) (lf 99740291179273090748661770) (lf 2007157) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 14027432139) (lf 1711436585663037500)) (node (node (lf 113811198713999) (lf 15704342614) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 14564368533) (lf 3506491)) (node (lf 14563877013) (lf 35737953558553) (lf 139103322218653) (lf 3342709)) (node (lf 12953297041) (lf 614467) (lf 130307900137643) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 113262180548666) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 14027448523) (lf 3449251)) (node (node (lf 1204243) (lf 16108003440) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 53332287332377) (lf 3162443)) (node (lf 50031738740763) (lf 103366643826858) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 1368227) (lf 1876173) (lf 139104127639725) (lf 10603905054))) (node (node (node (lf 11476885643) (lf 15369502784) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 62128917192721) (lf 3359007)) (node (lf 14161240211) (lf 6863008549520194945170) (lf 1558296054712582170) (lf 3473755)) (node (lf 1286173) (lf 68723839311917) (lf 827491) (lf 131951059927056)) (node (lf 1368103) (lf 14027399367) (lf 132506990739664) (lf 1597475))) (node (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 14295916691) (lf 3375405)) (node (lf 47830836371463) (lf 1098981675319574676) (lf 68725987057749) (lf 3359083)) (node (lf 1302679) (lf 139101174472861) (lf 1621353596925313064) (lf 10201374744)) (node (lf 3288670247) (lf 129207314800843) (lf 2007221) (lf 16912449571))))) (node (node (node (node (node (lf 1138823) (lf 11677491246) (lf 1138823) (lf 1138823)) (lf 3825541129) (lf 8634058123378647646346) (lf 712759)) (node (node (lf 43433863536651) (lf 119860592590926) (lf 43433863536651) (lf 43433863536651)) (lf 35737416622125) (lf 7852433491) (lf 3522863)) (node (lf 100615582834823) (lf 3825655831) (lf 105181121531399715324264476) (lf 3539307)) (node (lf 10671595665) (lf 9298023808193998979228) (lf 1908905) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 12214517814) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 15906513101) (lf 139104597410012)) (node (node (lf 7600770206283894702214) (lf 15369715802) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849705) (lf 5973401623) (lf 3408193)) (node (lf 17044376608779) (lf 1531963) (lf 9298167940976811344028) (lf 3187075)) (node (lf 15101075609) (lf 1728707) (lf 1062978719843958954) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 936862535504150670) (lf 3244301)) (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 11289650596080848748562) (lf 14564368537) (lf 3408207)) (node (lf 120407060603027) (lf 35738222026805) (lf 15101305049) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 139104127393965) (lf 128653464518686))) (node (node (node (lf 42333143965709) (lf 13826023502) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 132506252353741) (lf 3522847)) (node (lf 954862087250813074) (lf 7852171315) (lf 121510733439179) (lf 3375457)) (node (lf 12684861595) (lf 106115557187741) (lf 1908965) (lf 10939990040)) (node (lf 96218610196615) (lf 15638143177) (lf 16443531443) (lf 704547)))) (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 6241755211) (lf 1999080)) (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622097) (lf 7852433429) (lf 3424567)) (node (lf 1253401) (lf 11437233557518980268054) (lf 139103053766861) (lf 3408241)) (node (lf 12953313433) (lf 175926223011896) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 8707854109071898132620) (lf 1139544861982818492)) (node (node (lf 10035389090457605750792) (lf 15033213024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766673) (lf 12617969311018801217558) (lf 3547567)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 1843359) (lf 3416479)) (node (lf 1008911880251736208) (lf 1646787) (lf 68726792478765) (lf 95668115193886))) (node (node (node (lf 5033385995) (lf 12885450816) (lf 5033385995) (lf 5033385995)) (lf 4094009357) (lf 53331750412361) (lf 3522833)) (node (lf 5570453523) (lf 102816485367955) (lf 14564270233) (lf 3162451)) (node (lf 102815008776339) (lf 33539064504349) (lf 1843409) (lf 113259361976336)) (node (lf 1417385) (lf 927851487757353094) (lf 1974385) (lf 11678277678))) (node (node (node (lf 95118293082253) (lf 14631329882) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417102) (lf 132506252353681) (lf 3260709)) (node (lf 17044108140551) (lf 4094074901) (lf 990912328639266970) (lf 3514795)) (node (lf 1302559) (lf 103916399599773) (lf 15637995687) (lf 105563317338136)) (node (lf 11342766215) (lf 1663051) (lf 16376414386) (lf 15033172003)))) (node (node (node (node (lf 1597587) (lf 128654538260526) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 5436448781) (lf 2072701)) (node (node (lf 113809185431687) (lf 15033172054) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 14295916693) (lf 3359035)) (node (lf 10330573028832560988168) (lf 100617260679318) (lf 123709890928797) (lf 3539313)) (node (lf 10537345169) (lf 12953551024) (lf 1630362445917274154) (lf 13087506460))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 1504246261309063182) (lf 3293443)) (node (node (lf 11879456905) (lf 138553498501216) (lf 11879456905) (lf 11879456905)) (lf 132504104607913) (lf 53332287348809) (lf 3260741)) (node (lf 50029859659795) (lf 103916399648923) (lf 123159933730974) (lf 3383707)) (node (lf 352291) (lf 1745097) (lf 132507057873101) (lf 10603749406))) (node (node (node (lf 10403045515) (lf 119859653066816) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 62127843434513) (lf 3391773)) (node (lf 12013723795) (lf 12550856883) (lf 50033349713947) (lf 3211609)) (node (lf 120409073868939) (lf 35738221977629) (lf 1594329250314862626) (lf 9664503824)) (node (lf 1876141) (lf 7047094345) (lf 1657386792527724592) (lf 12483584058))) (node (node (node (lf 17043571204107) (lf 1876163) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510351) (lf 50033618214931) (lf 3211559)) (node (lf 30238650327059) (lf 16443154611) (lf 53332555816989) (lf 3342691)) (node (lf 157232243326990) (lf 139101174472885) (lf 15570878630) (lf 10201251864)) (node (lf 12282290311) (lf 99740291233316286277107722) (lf 1675403389523623988) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 14832738507) (lf 1711436585662906428)) (node (node (lf 96217938911371) (lf 16107044950) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 16443482325) (lf 3522875)) (node (lf 14563877001) (lf 35737953542169) (lf 139103053717661) (lf 3252619)) (node (lf 15100780689) (lf 680003) (lf 129207851638955) (lf 123155772080156))) (node (node (node (lf 900812294652559497) (lf 12482953274) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633859947400709554314) (lf 14027448463) (lf 3482023)) (node (node (lf 1543675923) (lf 16912449637) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 53332287234073) (lf 3244363)) (node (lf 85231410240267290920763402) (lf 103366643826842) (lf 193520556802136) (lf 9663963152)) (node (lf 1400995) (lf 1876181) (lf 130307900154029) (lf 119857371365406))) (node (node (node (lf 13624369291) (lf 128655746220096) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 132505178595533) (lf 3408159)) (node (lf 14161436819) (lf 1482805) (lf 1558295504352788506) (lf 3490139)) (node (lf 33537051025421) (lf 68723839311901) (lf 860261) (lf 138548129792016)) (node (lf 30239724216359) (lf 14564270279) (lf 132506990739632) (lf 1335363))) (node (node (node (lf 43432789811215) (lf 16107724912) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 14698569875) (lf 3359023)) (node (lf 47832447049751) (lf 1499191) (lf 53332555767837) (lf 3391851)) (node (lf 1302671) (lf 139100905971869) (lf 1974505) (lf 15369175064)) (node (lf 3825541159) (lf 129206509461643) (lf 16980549845) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23263aa82931021 0x232e149829b1009 0x232c3a182910e91 0x233622984349197) (w 0x9ba467c3e30781 0x1cdc32e48d180fa 0x1a92469c6a50cbb 0x234c1c848d58e6e)) (q (w 0x236609e817291af 0x1ab246dc0d5067d 0x190435548dd8c86 0x15c246fc6650726) (w 0x1cdc33f48e18ab2 0x239632e86e691c7 0x23a62a188e782ee 0x1a5a475c8e50a85))) (q (q (w 0x23be37388ed8e6e 0x23c63e4845d0e79 0x71c35c86e50ce1 0x23ac0b948f3875a) (w 0x19fe46a867e91eb 0xe9446ac3a90b41 0x23e620e88ce91ef 0x168247dc7370e19)) (q (w 0x190c33348fd8ab2 0x1932480c17511ff 0x8dc141464d8dde 0x241610b83409207) (w 0xc52483c2d70625 0x1c32484c10703e2 0xa441c9490b91c6 0x1a0c3898662921b)))) (q (q (q (w 0x24461a587a6921f 0x168a489c0eb0625 0x11742a149158ab2 0x246609e8174922f) (w 0x1ecc48dc21f04dd 0xb6c00c491d8f5e 0x1c9c344491f8382 0x71c16386690d13)) (q (w 0x248e1a6838c9243 0x249613f805b0b49 0x18a2493c0f102ed 0x1a92494c25704b6) (w 0xe3c196892b91da 0x24be2da85dc925b 0x24c631f868304e1 0x24d60bb89338cc6))) (q (q (w 0x17c249bc1f30ae5 0x234c0bb49398bf2 0xd9c426493b8722 0xdcc41b493d90c6) (w 0x1ba249ec93d06fa 0x150449fc72d0e5e 0x250e2c4860c9283 0x251643587e90031)) (q (w 0x1aac4a3c6ef0dd9 0xe444a5c5411293 0x1b2638986c8929b 0x1a14365c6ef0d95) (w 0x18f631e868e929f 0x1a9a347c8e50a81 0xe424a8c72d0e5e 0x254e37686410d56))))) (q (q (q (q (w 0x25560a3814b0031 0x1b9c36cc7370db1 0x2566320869c92af 0x197c4adc72f0d31) (w 0x25664ac86de92bb 0x20ec3eb89551081 0x21bc3f6801892ab 0x5340a281490fdb)) (q (w 0x1b64395495592aa 0x2586374854092bf 0x258e3ff88830031 0x1f6e42887db0031) (w 0x1fc63f888730031 0x1f5e41d87d70031 0x259628c85150781 0x1a0a4b3c1f304f5))) (q (q (w 0x24c435446838c7e 0xf043fa80189263 0x1a3639b868c8feb 0x189a4b4c2c1065d) (w 0x1b4a4b5c5690ad6 0x1cdc36846d38e4a 0x176432187168da3 0x207a356c6ad0e4b)) (q (w 0x25be42a896d8c0e 0x25c63d886070f79 0x1f4e41187d30031 0x20d24b9c6430d0d) (w 0x7cc18b49758c0e 0x25e628783c092ef 0x19924bdc72f0e59 0x83c0ed46418c82)))) (q (q (q (w 0x1a54394866a8ccb 0x1fa40ed4695838e 0x15ac31447e99136 0x1ffc0ed497d8ad2) (w 0x18ec33947ff9182 0x17e4308463b838e 0x21824bfc4cd0ce7 0x95419e49818bb2)) (q (w 0x19924c1c365072e 0x184430a856b0bfa 0x17419e4665837a 0x238c3734985867e) (w 0x26262a08271130f 0x262e40882350fe1 0x191632286c50871 0x8dc2d2498d8d4a))) (q (q (w 0x191632286e6931f 0x225c4c8c6071055 0x265615583969327 0x1e0a4cbc5f90bdd) (w 0x24c41c849998bb2 0x266e39b86c49263 0x1cbc36d499d8dce 0x26862ac85f2933f)) (q (w 0x18324d1c57f118d 0x1b2433149a58bf2 0x227a4d4c439134f 0x26a40bb49ab8afe) (w 0x26be1798310935b 0xa0a4d8c1f30aed 0xd2c3d449b383e6 0xea42bc49b5869a)))))) (q (q (q (q (q (w 0x237c0bb49b78746 0xc9634a832491bf 0x1a563e788090031 0x1f9643387e50031) (w 0x26e63cf812b1145 0x26ee2b2856b0bd9 0x26f60f282a30501 0x26fe1b182c90679)) (q (w 0x27062b3856b0c1d 0x270e08182d50625 0x27161f183e70bc5 0x228a4e3c63f0e21) (w 0x27263cf88b709f6 0x272e12b82610b49 0x27362b484270b99 0xcc237ec7370df9))) (q (q (w 0xe4a4e7c355043e 0x25441c749d1851e 0x172e2b485ca93a7 0x18c24eac92b065d) (w 0x1433489d78e4e 0x86c11089d9838e 0x9bc33f83908443 0x18cc318800493b7)) (q (w 0x18ce4bd870e8c63 0x9024eec5f50c39 0x1cbc34049df84aa 0x1d424f1c69913c3) (w 0x24ac19849e5830e 0x279e1a289049257 0x1a7a230c4610781 0x16ac31046438c86)))) (q (q (q (w 0x27a6476872a8d3f 0x27ae02e805f0b51 0x11c24f6c5ab0b45 0x27be2ef85e107ca) (w 0x27c602c805b0b51 0x1aa2362c8fb0d89 0x127c292463f8c7e 0x18fe31f871091f7)) (q (w 0x25e24f9c5b50c4d 0x1c4c38149798a16 0x95c12e827e93eb 0x27e6105827e93ef) (w 0x1bfa4fdc21f0b2d 0x16042ee49fd8e5e 0x242e485826e93ff 0x1b3a37fc9e10dfd))) (q (q (w 0x1af2367c6b10e4e 0xeb41f986b10e4e 0x2786301862a8d7b 0x1d72500c5e310c1) (w 0xa44501c819051e 0x232c5014a0584ce 0x281e2d686209407 0x1e4a504c5ad0bad)) (q (w 0x75415f4a0b86aa 0x283e12e8382941b 0xf02508c4c90781 0x124c1e04a1387be) (w 0x285e1798382942b 0x28662bd85f50c19 0x1a1a50dc57b0c29 0x1d9c00c46878e4a))))) (q (q (q (q (w 0x275c35847258ee6 0x27623b3c3ad000a 0x624ebc2c3058a 0x11ac1e041c98392) (w 0x287616b831688d7 0xd0a50fc57b0c1d 0xd941a04a2185ae 0x2254099879a9447)) (q (w 0x289e1ef83ce944b 0x14a24a9c9530a7d 0x1c52293c5270776 0x127c2f645298dde) (w 0x28ae25c853e9453 0x28b6400807d0e89 0x10ae212842b0175 0x5cc517c8e50a7d))) (q (q (w 0x28ce07981729463 0xc4a51ac2d70be5 0x1cbc32f42cb8596 0x28e64ae8174946f) (w 0x15da51dc34d065e 0x17b251ec3e507ba 0x25741984a3f8ab2 0x189a520c1291466)) (q (w 0xd7c1c74a4384c2 0x291e15b85de948b 0x292621b899d0a79 0x178a525c5ad0b25) (w 0x129c29f4a4d8afe 0x1b6e51b86da949f 0x28de09e84dd11b2 0x11de23b84750ecd)))) (q (q (q (w 0x131626584c50781 0x11aa265c4c31421 0x4ac26e446b88ce 0x1c4c36e4a1187e2) (w 0x166426c87038e06 0x17141e04a5187e2 0xcf2529c9c50bbe 0x5d252ac2f705f6)) (q (w 0x1fc22a8a5791d6 0x296e094817294b3 0xa0a52ec4f509b9 0x255c29f49f993f2) (w 0x1bb2530c4db14bf 0xb5c2f745298a52 0x150c4ce84348ddb 0x299622985d094c7))) (q (q (w 0x299e0f685830ae5 0x1cb439786e90a7d 0x29a627a861b0e5b 0x1e32535c5fb0bd9) (w 0x7ac18a4a6d86e6 0x14fc29485d094df 0x1aee35d83ac94e3 0x15ca539c12302e5)) (q (w 0x15645354a758066 0x29e62f3831094ef 0x5da4a8c9510c41 0x11242a04a7b80ea) (w 0x29fe49f861a94fb 0x8f2540c23b123d 0x5ca541c2dd001e 0x23745224a8591ca))))))) (q (q (q (q (q (q (w 0x1abc3484a878de2 0x2a1e543853e8d23 0x200a544c355065d 0xd141aa8a8b867a) (w 0x2a3e2588614951b 0x114c2a04a918af6 0x239647281749527 0x2a5601980310629)) (q (w 0x175a54bc4b10a7d 0x2a045414a9988a6 0x15c42b9803303da 0x16a417b81db0b0e) (w 0x16fc2ac85ed0be6 0x1f3c53b83c10842 0x1502541c809102a 0xd345454a9b92ae))) (q (q (w 0x25043104a8b868a 0x1c4c37585409283 0x1bac2a14a9d8e22 0x1744388c7110e26) (w 0x2a8607f8172953f 0x1ac23b4c1a50ed1 0x1ac61d686f30e4e 0xc5a379c0d90625)) (q (w 0x1852551c5790062 0x16fc0ed4aa58b0e 0x184424a85fd0782 0x8f42d44aa7954a) (w 0x120421085bf001e 0x3644834aa98782 0x2aa62ac84811552 0x20045548491154d)))) (q (q (q (w 0x15ca553c80d0c0e 0x17ba554c58703da 0x76c555c5fd059a 0x181c2df88011552) (w 0x1f3c23d880d0782 0x15645418809102a 0x20544048a83154e 0x1ad41d64a838f9e)) (q (w 0x297e52f84d88d6b 0x2a9e2e886330c35 0x15c42b98033079d 0x15e2557c57b155b) (w 0x15fc3064ab1879a 0x2ad62fc86269567 0x2ade10b83ef0b49 0x1d0a55cc13d0665))) (q (q (w 0x2af622b8abb833e 0x2afe2fe82cd0be1 0x1372560c0eb02ed 0x1ae41d64ac3827a) (w 0x2b1631f83908d73 0x1abc075866702ed 0x10dc4ce85408ccf 0x1842563c45500fe)) (q (w 0x29b44014ac98a9a 0xeb2536c13d0256 0x19142a146cf8d9e 0x1b7e37786de8c8b) (w 0x189a565c4f10a81 0x184201450b8a16 0x206a566c5a30b42 0x2b3e27884f50c4e))))) (q (q (q (q (w 0x2b4619a82570479 0x28cc2bf87691405 0x1cbc352865f0722 0xccc34b86990e6e) (w 0x200c402813d069a 0x76c12a8231072e 0x203455687af0b0e 0x203c316881b0a5e)) (q (w 0xf041fd841f07f2 0x85c404881514d6 0x2b442f682f70582 0x15642f985a100c2) (w 0x1a5e3e78a83122a 0xd3419689e90c3d 0x8c41cb8803100a 0x1f3c2c381db04aa))) (q (q (w 0xb042fa8217102a 0x206c27a8aad05ee 0x18456885ed0c5a 0x20443e789150be6) (w 0x203c1fc841f0d2e 0x202453b83c107f6 0x2a0c2ac85a1102a 0x1a662bf85dc8d2f)) (q (w 0xe4a39bc07f02e9 0xbc1884769863a 0x26a40ba47cf8626 0x6f40fc49a980fe) (w 0x12061d3848083f3 0x8f21e7c3a3079d 0x6fc120423d837e 0x8fe0df823e8483)))) (q (q (q (w 0xb72201c3a50805 0xe9420342dd8382 0x17262b485c8880f 0x1022202c3a50809) (w 0xe9447c4409874a 0x17362b485cc91f3 0x277a501c3891405 0xe8c51349df837e)) (q (w 0x8960db8224944f 0xfd21fbc39d07ed 0xe741f943f5873a 0x89e0db822687e7) (w 0x17da2bec55f0af9 0x6e416345f78ac6 0x16ce2b085b2858f 0x88a23cc39f08f1))) (q (q (w 0x6d40f14223836e 0x6ee0dd8556836b 0x24820f1c10714dd 0x6dc11045578372) (w 0x11de1cf84768443 0x1231bc6370009 0x18d400246398c72 0x18d633481c6800b)) (q (w 0x71a334c66b038d 0x19bc0e3466b8cda 0x71e33881c68cdb 0xeb2129c67d04a5) (w 0x1adc1d6466f8d66 0x19c63908608875b 0x195a304c7230c11 0x1c4c32546578e5e)))))) (q (q (q (q (q (w 0x196637786588c97 0x1942327c6af0c9d 0x1abc32d46518d5e 0x19d639386748cb7) (w 0x19ba334c7290cd1 0x1c7c002466f8e52 0x19ae38f866a800b 0x19b233ec71f0d69)) (q (w 0x1c2c1d6466d8e16 0x1abe37286c0875b 0x1ae231bc6e50c6d 0x1a8c32446b38dca) (w 0x1a2e351868a8c93 0x6231cc6a30c71 0x73400c41bd837a 0x70e0e18018839b))) (q (q (w 0x620dfc1bf0031 0x72c00c41c18382 0x1a8e3ef80188397 0x6235ac7f30031) (w 0x1fec00c46b78f5a 0x1b063c580188d73 0x62372c7f70031 0x2c0ed40198e82)) (q (w 0x4600881da8017 0x76a00ac01503b5 0xe840dd41db8fc2 0xea40e141bb8aba) (w 0x1a8e1cc86a28387 0x76a35ac8750d69 0x1ee435b41db90ee 0x1ae643f86b88d6f)))) (q (q (q (w 0x1b92360c7970d81 0x1d3400c46e590f6 0x1bbe0fb82dc8033 0x7e2385c0df0901) (w 0xf3c2bc820f0626 0x120400480d901be 0x14ac55684030776 0x24542d080610a5a)) (q (w 0x202454186970ab2 0x1c7e4cf86c68e27 0x2a22390c95b065d 0x2c0e047238266) (w 0xd2c1c747278022 0x1cbe35383908e53 0x8fa3a0c3d511e5 0x95c11f478b80ba))) (q (q (w 0x3743d6c343067e 0x1b6c0ba47df801e 0x1c86390865e8fc3 0x28a23f9c12b1541) (w 0x12542f947f78926 0x269c0ba47fb8bde 0x172a490c43b10ef 0x28a62ee85e304be)) (q (w 0x1722537c6db09bd 0xcfa53bc62b04c2 0x3e431c4a898286 0x1372568c17701fa) (w 0x13ec099862112be 0x17ec5594ad386aa 0x2b161a68ac495ab 0x175a56bc4fb1421))))) (q (q (q (q (w 0x25441c84ad9938e 0x200416b8a8c92a3 0x165c3038621042e 0x2b4c4fa872b1006) (w 0x13ec50886dd0db2 0x15545574a1187e2 0x27f43868a4b0ba2 0x2a362d686c71336)) (q (w 0x2a3421b807f1575 0x16b4508878d157a 0x14bc3d7880d1012 0x205c296880b07e2) (w 0x36424047138e26 0x2a362bf86149423 0x292a389c7131032 0x18e437b4aaf8aaa))) (q (q (w 0x18cc30e4abb8376 0x1c0e38184de957b 0x155a56dc2850721 0x28e41984add8402) (w 0x5400586949473 0x11cc2f84adf8022 0x2b8e0ee857695c3 0x10da389c54d0e25)) (q (w 0x21de03f845710ee 0x2b22572c12b1465 0x1c4c40d8ae78bf2 0xb6408483128e27) (w 0x183c2b6831095d3 0x2bb6160831295d7 0x178c2d5828512a1 0x1a524a8c57f0bba)))) (q (q (q (w 0x18b2577c31103ee 0x7dc18a4af186d2 0x1c4c295880e95e7 0x2bd62618ad48e27) (w 0x136a38fc71f09b1 0x234c1c74af78db6 0x1744362843495f3 0x16a412d85cc95f7)) (q (w 0x189c2d585d095fb 0x2c0601581bc95ff 0x1c22581c2c11225 0x1cda2d9c5b30d66) (w 0x25ec30e47098252 0x2c1e2d685d0960b 0x189a584c6030c21 0x2c2e3018a7794ee))) (q (q (w 0x136a356c6ad0725 0x18b2586c12b09f6 0x205456f4b0f85f6 0x11e6367847895bf) (w 0x1b3e28f85210781 0x11cc2d083ef09b1 0x2452588c6970ab2 0x16b430d4b13842e)) (q (w 0x2c5e23984da962b 0x2c662f083e50bbd 0x2aea58dc2bb0bc5 0x164c0238021019a) (w 0x10d421b84dd09b2 0x1b9c4cd86d90dfa 0x14fa010c3f10a7a 0x200a55dc705128e)))))))) (q (q (q (q (q (q (q (w 0x7b418a4905920a 0xf0423d8696963b 0x168258fc8151012 0x150a590c5b707f6) (w 0x18ec37d4b2388a6 0x2c7e1fd8b1e964b 0x10da593c72d0c3d 0x2cae03a8b2987de)) (q (w 0x2a0c12d83b50b99 0x2cb62ac88fd0b52 0x1a540fb83cb0af1 0x15ca597c55905b2) (w 0x8fa598c57907c2 0x23d2599c34306e2 0xd0259ac4ef0246 0xd2c4a94b3786d2))) (q (q (w 0x2cee282853e9673 0x156447e841f1599 0x2cf63478172959b 0x2cfe1f183e7125d) (w 0x12025a0c1490681 0x1f7a5a1c403001e 0x8c42e647df81be 0xd025a2c5a90b42)) (q (w 0x17425a3c3650462 0x160451445b18b62 0x267c5864b49876a 0x2d3616b83109697) (w 0x150257bcaf702e5 0x14341e04b4f8a0a 0x17d43074b518a22 0x1ba44bd861f16a7)))) (q (q (q (w 0x25464a884490a82 0x2d5633586790449 0x175a4a8c57f12a1 0x2502362c4370d8a) (w 0x7e24a0c50506aa 0x17043134b578066 0x15cc5ab857096b3 0x2d6e258854296af)) (q (w 0x18425aec9511009 0x16dc2d04b5f8962 0x2d8e2c483c096c3 0x14f25b2c5850ae1) (w 0x2ab25b3c4fd0966 0xf025b4c57107be 0x233a5b5c4cf098e 0x1772467c499084a))) (q (q (w 0xd341c74b6d8b6e 0x2dc61a6839096df 0x2bfa5b9c57f16d1 0x183a57fc57b0c16) (w 0xdb43154b758c0a 0x15ec2b84b778c0a 0x186c50c85d096f3 0x1ba44bd86eb138e)) (q (w 0xdac164833e9433 0x2df62c5861496f7 0x17625bfc95909b5 0xe0456f4ac5958a) (w 0x171c3164b8186fe 0x2e162b683149707 0x289a5c3c34d12a5 0x11ac5b64b898062))))) (q (q (q (q (w 0x114c374853c96db 0x15fc5888819133e 0x12c427a8b8b9506 0xfec47e4b8d87ce) (w 0x12441e08b8d101e 0x20241f386971506 0x15645b44b8d902a 0x10c45c68b8f9012)) (q (w 0x2c442298a9a971b 0x15fc2c288191506 0x17825c8c81b09ea 0x17f43084b938892) (w 0x2e5e54d84d8972b 0xcf25ccc9d30c3d 0x2d5a5cdc2d70462 0x2e4430a4b9d954a))) (q (q (w 0x2cb25c8c81b171a 0x2c7e2bf8585163e 0x18525cfc47f0be5 0x2e345c8880f163e) (w 0x2e2a58fc8111036 0x12c41f38a83159e 0x2b3e2fc8431171e 0x16145418acd1569)) (q (w 0x134c567860d1012 0x2b362fc88110862 0x2a0c567c9791569 0x23825c5c8151012) (w 0x18325c6c3df07ce 0x203c5c58b8d0b0a 0x2b3658f85f9159a 0x2c7e22985ad14e1)))) (q (q (q (w 0x15ec58f857f1031 0x13d425888171717 0x114c2d68020971f 0xd344a8402189ea) (w 0x2e861f18b489723 0x14dc189810509a2 0x134c30785fb0bce 0x20645b486071002)) (q (w 0x1f3440b84b10042 0x206c4068b8f100e 0x20242188811159a 0x18ac5c0878c8043) (w 0x13625c0c4f109ee 0x266c36c88cd0952 0x2e3e229853d0dce 0x15fc2c388191702))) (q (q (w 0x842fc880d0c1e 0x205c1f888110962 0x129457d4021959a 0x206422985ad171e) (w 0x13d41f8857b0afe 0x128c38f88cc9747 0x20345d186148e3f 0x18a25d1c8171036)) (q (w 0x19cc5d14ba58b56 0x8656688110042 0x1be42fb83ab0af9 0x92c33686690e32) (w 0x188410282f10757 0x271c4bd85d70c36 0x2c7c29e86eb0dd2 0x5ca37cc4530b5a)))))) (q (q (q (q (q (w 0x12c437c4b1f81e2 0x201454589528df3 0x294c14282b104aa 0x179c18881ed15be) (w 0x2da430785fb0bfa 0x205440486f91032 0x200421887cd1026 0x203440d8b8b0c0e)) (q (w 0x204456688170962 0x114c2d58a708df3 0x15fc4bc8819156a 0x2054404857b07ce) (w 0x1be42fc860f0962 0x1be6010880f1022 0x292c1e286b10375 0x2a7a358c5ad15f6))) (q (q (w 0x204422984b10af6 0x29c656688170b5a 0x13ba545c10715e5 0xed40078147080a) (w 0x7dc08d84d1021a 0x179c579c3130622 0x183c2fd853316d2 0x181c40084311012)) (q (w 0x13c4282878d101a 0x2b34010880f0df2 0x2da257dca711022 0x202457d860f0bca) (w 0x2bca538ca710862 0x183c2fd85e70a66 0x15fc5b486071002 0x1e344068a711032)))) (q (q (q (w 0x203c37c84f10a0a 0x10c44088acd0042 0x183a579c81b1012 0x15fc5b48af30bca) (w 0x202440d8a711032 0x1c4457f4a718862 0x12c42bf881908a6 0x13c453885f90c1e)) (q (w 0x184237cc8110df2 0x114c2bd8aa70bea 0x29c62bf88190b5a 0xc4401885e70af1) (w 0x1a540fb8611062a 0x13c4277814b028e 0x14043c686b107de 0x201c4098a710a0a))) (q (q (w 0x251c5b3870d0dfa 0x15ec2d685d10e2a 0x1ac62bf881908a6 0x2bba553c4b90a85) (w 0x4641894aef8296 0xd14577816d01ce 0x18442fa85e90c3a 0x13c4282878d00e2)) (q (w 0x161c5ca8a7115be 0xf0423f870f12f6 0x202440a858508f6 0x114c2bd85ad0ba2) (w 0x1c6358857f1032 0x200c358c2d7067d 0x2004038861494e3 0x205c40d880d0c0e))))) (q (q (q (q (w 0x8440786f90ce6 0x2c1a010c811159a 0xb442f8407188a6 0x170c31446f98bfa) (w 0x17b438585ee959b 0x842c287128e17 0x2bce1b2839695df 0x1c4c2648aef0c29)) (q (w 0x16dc1e040218042 0x14602886bc8e27 0xf02577c5c116d5 0x96c11e4afb87f2) (w 0x2c1e0fe88f295ff 0xf025b3c5bd0c51 0x49c5684b0b9616 0x14a42eb4b8b82ea))) (q (q (w 0x2e9e20a85409747 0x14925b0c3f916c1 0xa6431d4ba9876e 0x3fc0bb4299852e) (w 0x2a0e5418b109757 0x17ca588c2e10aad 0x13642398697165e 0xfbc1fe83ff101e)) (q (w 0x181c4008559165a 0x2eb623e83c0965f 0xf341e486950d2e 0x174a5d7c8151012) (w 0x183c1cb857b050a 0x175c10283aa9763 0x17da102c2f10ba2 0x11641d5c6b30e36)))) (q (q (q (w 0x188430d820505e2 0x204c59788170b5a 0x8440587cd100e 0x1b9c36c881b1032) (w 0x1ba44bd86eb138e 0x181c0fb8800965f 0x1a5c1e0847d0d2a 0x2ebc47085790b0a)) (q (w 0x156459683f907fe 0xeaa34bc8151012 0x188430d82f10916 0x2026305870a85e3) (w 0x291a22fc45f08c1 0x107c50a44618b06 0x8434b880a902b 0x24142ca4697901a))) (q (q (w 0x29842aa8123027a 0x2cbc24184870e16 0xd142fa820508b6 0x271c4bd86210c36) (w 0x1b9c37586e90dfa 0x20343e688130a7e 0x206c40c85ad101e 0x16540238222840b)) (q (w 0x6ec0bb88d902e6 0x1bd433d88ff0dfa 0x1acc12187350e56 0x17d422c8adf0c36) (w 0x18442a08aa5172a 0x201c40984a7165e 0x12c440d88190b5a 0x205c10284b3096e))))))) (q (q (q (q (q (q (w 0x14d43d7880d0d2e 0x844058531101e 0x2a345c68a82840b 0x88e29f86e70db2) (w 0x88c33dc4b11519 0x155410b85988447 0x135c16b8a350686 0x23640b988030246)) (q (w 0x1bc447f84730956 0x181c40086e70dfa 0xd141b38b5c89af 0x1e3440182d7067e) (w 0x29845868123027a 0x1b64303880109ae 0x205c40d853f0dce 0x14c440782050446))) (q (q (w 0x202c40685350f5e 0x81433d88110042 0x124458442059022 0x17e42ac85ed0e16) (w 0x814010880b0a62 0x29b409e8a708447 0x181c53088010246 0x19ca26bc53f09ae)) (q (w 0x205c26b86978962 0x14d43d7880d0446 0x844058531101e 0x29ea102c811040a) (w 0x7dc558422391fe 0x7dc1e6857689af 0x13d4298880e8f1b 0x202c10288111036)))) (q (q (q (w 0xf245b247cd8042 0x200e2c3860e9003 0x8143e685f91702 0x202c298880f1022) (w 0x14a42ec42058042 0x203e22e89170f9b 0xcc2408c91f067d 0x3cc0bb481392b2)) (q (w 0x84296880a902f 0xb041884021840a 0x20663028610840b 0x206e31388cf0c19) (w 0x2b5a467c6010c55 0x182c2ee47e18fc2 0x18a2482c5c10c4e 0xa141cb495984be))) (q (q (w 0x11745d18916942b 0x29b62828b26948f 0x1ca538c7cd0a85 0x4cc26d4a7b8846) (w 0x2ac62bd85d89507 0x2b7e01780d90379 0x2e1a584c57b0aed 0x85c1374b2789ea)) (q (w 0x10e42528542965b 0x2a1e2828a86965f 0x2d761af850512a5 0x15da5b2c5ad1061) (w 0xf0c4c64b8187ce 0x2e1e1a58390931b 0x252e27a894b16e1 0x18825d1c5590b51))))) (q (q (q (q (w 0x85c13f4baf86aa 0x2ed631f8a089767 0x2ede09a81390c71 0xd641c782ed0c3d) (w 0x4dc09d86369773 0x146c28b83c08277 0x146e27b8b388a2f 0x2eee1a3831f071d)) (q (w 0x2ef61a082f30685 0x20bc00a80110fa5 0x15545bc4bbf8016 0x126c24885ec96f3) (w 0x2f0e107827a9783 0x2f025e2c0950501 0xa8413f4bc78ab2 0x2f2e24884809793))) (q (q (w 0x207a5e6c2f30c55 0x277c1414bcf8342 0x2db42654bd18502 0x24fc30e4b6d8986) (w 0x7a42b9493f8a86 0x28462488a1097a7 0x16a42d184210805 0x2f5e4ce843697ab)) (q (w 0xcfa5dfc82f177d 0x2741404bd985b6 0x23f42ac8afc97b7 0x2f761f383c095fb) (w 0x2f7e2ac8bc716d2 0x208c3e9891f173d 0xb442fe85ee97c3 0x2f960f4827a97c7)))) (q (q (q (w 0x2f9e1b28363177d 0x2fa61a080db0679 0x281a5f5c12b02e9 0x27a61aa89cf13d2) (w 0x25cc5f6c1dd04e1 0x1a1e343827097df 0x242e504821f1215 0xe425f8c41d08e1)) (q (w 0x35c0e0492b9256 0x17b417b82dc97e7 0x91c4ec4bf58be6 0xa6c5da8b7097ef) (w 0x2fe60f98314976b 0xd141a6833f107d 0x6fc0de828297f7 0x2ffe12d85de97fb))) (q (q (w 0x15c42bc820f03f1 0x22ac232875283f3 0xcc2600c291051e 0x11943aa4c0393c6) (w 0x3016148828f116a 0x1682603c9e30659 0x165a57fc5a915fe 0x14a42a246ff8dfe)) (q (w 0x10a429245299412 0x302631586290a8b 0x174a605c2930e8d 0x18442bd85f5157a) (w 0x12c43064abd8c2a 0x1da2607c5f5181b 0x19fc13647698522 0x30461588af28cff)))))) (q (q (q (q (q (w 0x1a2609c08104e1 0x9ca034c0050c8e 0xb42bc4647980e 0x27141e04c158056) (w 0x2cce599833e982f 0x2fca102c1dd0409 0x42e18a83110216 0x15ca60cc0d90be1)) (q (w 0x126c3074c1b8afe 0xd441964c1d973a 0xf245c04c1f8586 0x1c4e4e287129843) (w 0x18e031806513b1 0x19609780e302c5 0x764071cbdd0c1d 0xcd416e412f85ba))) (q (q (w 0x18a420f82f30b4e 0x169a5eec5bb0c4e 0x189c31484e7066a 0x2f741d380e28b4f) (w 0x17e42f785ed01be 0x169c38540e39782 0x38c0ec856905ba 0x17bc2f680df1782)) (q (w 0x38e2fc86110bf2 0x10862d184210b51 0x1cf22d3c6070e89 0x1d3a5eec081011e) (w 0x308e5ee87bb00fa 0x2a7a612c4570bb1 0x2f5c2a14a9f88a6 0x289c0fc4bd788a6)))) (q (q (q (w 0x174a613c23d000e 0x1e62614c6eb138e 0x30ae41e87bb0252 0x212c3e481290f4d) (w 0x30be3038896985b 0x224c3cc8c291675 0x181c4d54c29953e 0x30a62bd8c2f1852)) (q (w 0x20cc618ca9f1055 0xa041428c29104a 0x8e40e08c1503ea 0xb4417a816d184e) (w 0x15ec2c3872705e6 0x15a42d5842d0b7e 0x23f457e85a916d2 0x13ac270852b0a62))) (q (q (w 0xe9c071870b09d2 0x12c42f785ed01be 0x16343074c279782 0x8c42b487270782) (w 0x4bc2d085a917c6 0x309c3858b2109d2 0x17b406f83a71782 0x16e42d1412f8bde)) (q (w 0x20a43038894984f 0x30ce4ba88a09853 0x10da097c12f0c21 0x1ed261ac88508a6) (w 0x2a61bc853011e 0x1f5a61cc2a3053a 0x1f5e42380110016 0x2c0df81bd04f5))))) (q (q (q (q (w 0x2c0261dc1db0022 0x2c0613f827b00ae 0x6fa3ebc0150fad 0x2fa45804c3d83b6) (w 0x30ee00a8c3a987f 0x8a461fcc3f0681 0x1ee43e28c3b1883 0x2c00886b69887)) (q (w 0x31163e280150f8a 0x2c00880150fb5 0x41c18b4c4790ba 0x28c3ed4c4983e2) (w 0x313621385ca9897 0x312a627c5df0bc6 0x95c19f4c4b813e 0x2cc41e74c518686))) (q (q (w 0x31562ac857898a7 0x120262bc5590ae5 0x8b45e84c598926 0x11744484c5b8506) (w 0x13dc3d44c5d88aa 0x53c3f84c5f89ea 0x178a630c84302a2 0x13dc3c84c6388d6)) (q (w 0x266c21b4c659086 0x31a62da85de98cf 0x62635c3f10869 0x27e0518099013e) (w 0x12c4051c4550a85 0x31be0a9834098db 0x317c3ce85051159 0x31ce2fc862898e3)))) (q (q (q (w 0x15ca63ac4290b91 0x8dc5ea4c778af6 0x31ee11b85a898f3 0x272263ec5f515c1) (w 0x155463b49c998e2 0x2f6406e85f098e3 0x31fe2d687c698ef 0x31d63148c750c55)) (q (w 0x320613d8237189d 0x2f12641c52b0901 0x25413c4c8583ce 0xa0213cc2a503ce) (w 0x3112643c029005e 0x321c5f94c8984b6 0x323618a83111917 0x10944b289790a49))) (q (q (w 0x310a647c49f0d9e 0x98412f81cf03aa 0x32461168c269887 0xcfa649c3bb08e1) (w 0xbdc17d8a5500ba 0x96c12f827a992b 0x24c04b86b6992f 0xa0402c82409933)) (q (w 0x32761b483969937 0xedc1d7846b1691 0x16d458789f2993f 0x18a4647862c961f) (w 0x32862bf85de991f 0x18a25bfc13316fd 0x1ec2651c60506da 0x17e43074ca58c0e))))))))) (q (q (q (q (q (q (q (q (w 0x1efa654c57f194f 0xfc426e4cab87e2 0x32be23683c0995b 0xcc2658c37f0c55) (w 0x238c476826f008e 0x87c2ca4cb3843e 0x32de27a87be996b 0x7a416e800f15fd)) (q (w 0x17f45408c4503da 0x15643dc85ed0be6 0x37c2988bca9973 0x31140f68ca49977) (w 0x32e465d85ef0bfa 0x16fc3de85590842 0x2f1c1e083f911fa 0x17ba65ec7b90f8a))) (q (q (w 0x15ca65dc5ed1976 0x156465d860b197a 0x311265dc3c9079a 0x32fe2fe8cbd954a) (w 0x15641dd85310e15 0xb345548c449983 0xffc6608afd01c6 0x17bc55980df0d6e)) (q (w 0xf342ac8cbb197e 0x1adc1fc8bac9977 0x32ec12d823311fa 0xf241e687c50f72) (w 0xf0423e86b6975b 0x2eb42d4842107fe 0xf342ac87c50f72 0x161c2b94bad8792)))) (q (q (q (w 0x16fc65c8c451977 0xf0421083f911fa 0x2eb42f685fb0bfa 0xf342ac87c50f72) (w 0xd140b645bf8792 0x9840b68786975b 0x16ac2e68ad304c6 0x242404ad38f96)) (q (w 0xf041fd8cb9879e 0x11fc20086b6997f 0x253c1384b439686 0x308c14280ba9983) (w 0x1f22661c27304da 0x2f7421c84570bc6 0x32f25eec0bb0e7a 0x2d0c47e85a904b6))) (q (q (w 0x15641da83df0796 0x32f62fe85fb0b7e 0x108447e85871911 0x32f41e08cbf155a) (w 0x16fc2ac87c50f72 0x8f2644c5fd0bf6 0x15cc01981e91502 0x15643dc8c450b0e)) (q (w 0xcc16c86b6997b 0xb72662c57316ae 0x24663c031062a 0x8b4662856f079e) (w 0x108465e81cf0462 0x16fc3e287b90782 0x15642f985fd0bf6 0x1adc16c8ca4997b))))) (q (q (q (q (w 0x17cc65e83cb0f7a 0x3292644c5591912 0x32f62ac85ef059a 0x32fc27483bb0805) (w 0x15642f68c5b15fe 0x32fc16b812e997f 0x2ab42c38cbd188a 0x1adc1e58c150066)) (q (w 0x17b42f780df0f7a 0x15643e287b91912 0x24a448a43cb8b7e 0xb345548c450b7a) (w 0x15642fc80e30bde 0x18342c283ce9913 0x3c00385ed1796 0xf2c11985a90802))) (q (q (w 0x185265ec5bf0ab2 0xf041ef8cbf8b0a 0x8cc2108cbd0bf6 0x1ee41668aa9188a) (w 0x32f62ac83cb0f8a 0x2a945ce8c431889 0x10841e083df0b0a 0x17f416e8a810b46)) (q (w 0x15643e287b90bf6 0x32f41e5800f000e 0x32f62ac8cbd025e 0x8345ee894f1985) (w 0x31144e687af0416 0x85c12d823900a6 0x2d0a106c1dd0f76 0x1c2df85a90842)))) (q (q (q (w 0x32f43fd85f30796 0xf0c10649cd8ab2 0x18447e89f10b7e 0x8cc62285870ae6) (w 0x17f464483cb139a 0x8362ac8cbd0bde 0x16dc1e089c51549 0x161c2b9820b041a)) (q (w 0x18411988fd188a 0x17bc3fd85fd139a 0x1f143dc83cb197a 0x2aac622420d8ab2) (w 0x1c11c823303f2 0x23842ac8579041e 0x7d435b43cb841a 0x17b42f7823d01be))) (q (q (w 0x31142dfc5fd17c6 0x15642bc820f04b6 0x27361e5820d11c2 0x15642bc81d50b7d) (w 0x7e22dfc3cb041a 0x17a424080090626 0x16fc622822d092a 0x15e456f88e1041e)) (q (w 0x1ee41e58559041a 0x1bbe37786b69687 0xfec5a14bdd81be 0x17bc3fd85850782) (w 0xf2c3e287b917ba 0x311411889cd11fa 0x15642bc820f0b7e 0x7e24e6c20d11c2)))))) (q (q (q (q (q (w 0x15e4377800905b2 0x2d0e278862c8ddf 0x8b437789cd0be5 0x16fc62282310796) (w 0x23842ac8579041e 0x310c16e43cb841a 0x2b4a2dfc1d503e6 0xb5c3d986ef00be)) (q (w 0x11ec24b87bf12e2 0x1fdc3fd85ed0b7e 0x7542c283c10bf6 0x23843e287b90b9a) (w 0x10842d1820d0af2 0x15641e585a907de 0x834470857f1912 0x1bbe2c283c08b7f))) (q (q (w 0x1ee406f85ed0bf6 0x108410688e10f8a 0x16fe2df85590796 0x10842df87fb0ddd) (w 0x156410688e10796 0x56a106c7c50f72 0xe0431743cb80be 0xfc446245bf8d9e)) (q (w 0x1dd425c88848c5f 0x2b4e17b8310939b 0x1e0205dc3eb0175 0xe5a1f5c8b30972) (w 0x9ea5eec29d06f6 0x11745a7405980b2 0x68c0cc873d0f0e 0x249611c8924969f)))) (q (q (q (w 0x1f1a02cc0590501 0x24741378437156e 0x1cf43dd8c2308aa 0xac462247af8f5e) (w 0x126c389491d856e 0x1c4e30a8c4f0c1e 0x310e108820f0501 0x30ea644c58b189d)) (q (w 0x183265ec56503d2 0x15ac1df856709a2 0x17d417e4cc38772 0xcbc30f80e10582) (w 0x195c4ad897b02c6 0xd2c4a640e186aa 0x33261dd84d0998b 0xe9c56f4ccb876a))) (q (q (w 0x29ee02a8a7a95bf 0x326240ac3a71029 0x17fc285409b8136 0x1c9e00a87268a17) (w 0xeaa23cc39f08f1 0x75c2df43ab8ac6 0x32260e78c888b7f 0x100a529c1d714a5)) (q (w 0x32662d085a300c2 0x31da393c1db0e4d 0x63c5a74c7785b6 0x1f5e42387d6969f) (w 0x18c41ad83210c69 0x156453a83ce999b 0x109c2384a7591c2 0x224c22a875e999f))))) (q (q (q (q (w 0x1cec22a879899a3 0x16412d824099a7 0x4241654cd584f6 0x332666484708597) (w 0x335e1de85691931 0x15a42ef4cd98aca 0xbcc1894cdb8ace 0x337e014831499bb)) (q (w 0x338608482d9062d 0x16b42ca4c4b9896 0x1f040d4873c99c7 0xb2e165801499cb) (w 0x8f2673c7f70e15 0x33a62d185a100c2 0x23f403082550479 0x2c942be4ceb922a))) (q (q (w 0x128625080e6964b 0x33b608581f10379 0x2222677c2fb0c1d 0xc42678c75508ae) (w 0x7cc1884cf3859a 0x173267bc2cd19eb 0x2ff267cc5a30842 0x30e40088bfd802a)) (q (w 0x30e614e82a303b6 0x291a629cc530af1 0xfc426f4cfb8b5a 0x33fe1f8859899fb) (w 0xcfa680c0d502b1 0x7544df878b8f16 0xadc1cb4d0386c6 0x341e2e1862c9a0b)))) (q (q (q (w 0xcf2684c1ed1699 0x540e14d0b84b6 0x34362b2800b0022 0x6f2687c2c90e4d) (w 0xa745794d11802a 0x34561f784dc9a27 0xbf624b849505f9 0x56268bc2a3072d)) (q (w 0x17e5f4834100be 0x16ac2d6898f1061 0xe941d88b44931f 0x18cc5044b458752) (w 0xab413f4633940e 0xd041b78d0e9a33 0xad46874d1b8686 0xb5c19e4d1d855e))) (q (q (w 0x348668787ce9a3f 0xb5c5a6802f0625 0x7ac68783129a47 0xa6435d4d25805e) (w 0x34a61a2833c9a4f 0x34ae00680130d6d 0x34b630184990c21 0x185266fc02b19bd)) (q (w 0x27da1f2c3e507c6 0xa0a02bc34300ae 0x15c19e4d2f83e2 0x34c606a831280af) (w 0x240a699c5ab0ba5 0x97c2d14d3593e2 0xa4c39e4d3799f2 0xc540f68d0e9a73))))))) (q (q (q (q (q (q (w 0x1c345044d3b8626 0x34fe0f68c529a7b 0xc546a0c11b0219 0x343c108820b0c2a) (w 0x187a6a1c33f072e 0x1cac63ec4db18fa 0x5545804d458dbe 0xd1434f85de9a8f)) (q (w 0xd941b18c45056e 0x11242a086e912f6 0xda43e587c10a0a 0x29342bf83670f0e) (w 0xd941b18c45056e 0x352610687c68d3f 0x161c6a5ca970c29 0x281c39989471a9b))) (q (q (w 0x1f24282820d0f8e 0x1e1c1a287c10d3e 0x31141b487cb06ce 0xcfa34fc36506c6) (w 0x14c41e74d4f86da 0x2e7460e8a129aa3 0x14b41e74a138afe 0x4400a8724983b)) (q (w 0x354e3bf800b0efe 0x17c26aac4ad02ed 0x290c31547df8fbe 0xf6c25988f29487) (w 0x150420c824f040e 0x2bc1c883930a86 0x192c35286e7015a 0x2fa2103c6630cba)))) (q (q (q (w 0x2c0df424f8452 0x2c3f243db802a 0x2fa644680150022 0x177c2f185c108e1) (w 0x18a42ed860e9aaf 0x2041f88a489ab3 0xc5408381aa9493 0x4a43ce4d5b8216)) (q (w 0x357e0ba89191abb 0x1bfe10f86ff1235 0x2d5a6accd59072d 0x17e46ac4d618afe) (w 0x2d4e2bd8b529ab3 0x27046868727132d 0x35641bb837b1ac7 0x183c31184609acb))) (q (q (w 0x11866b28d590b16 0x1d1c41e84f71491 0x21243c888431082 0x22241f888a29493) (w 0x357609e8d5c9ab3 0x3c607f80f10eed 0x4400a800b0fe1 0xac120827e9acb)) (q (w 0x4f43c3402b800e 0x4ac3c84d678266 0x1ecc079883e9ad3 0x3cc4134d6b8eda) (w 0x2462078c0f10ed6 0x626b6c26f121e 0x22c46b240198022 0x261e4c3826e9acb))))) (q (q (q (q (w 0x253e137894f086d 0x29226b6c07d1ad9 0x1d1c29c883d08aa 0x35be03e89189493) (w 0x178a6b6c21f1ad9 0x23c4734d7188ca 0x23c21d4d739526 0x9b40248bf69aeb)) (q (w 0x4a458f4d7784e2 0x35ee14883909af3 0x8926bec31d071d 0x896196832f009a) (w 0x35fe16c8c190625 0x6f26c0c42d0b99 0xbc17d8c9511b6 0xbe17b83110626))) (q (q (w 0x5da6c1c08f1269 0x5f43e04d85811e 0x2cb63418b2c9b0f 0x3626147807d11bd) (w 0x14cc3e080ff112d 0x17dc345871c9b17 0x18aa345c2e7058e 0x228444a879b0a26)) (q (w 0x363e2fa8b5e9b1b 0x18326c8c61f0a7e 0x21826c9c56b0ace 0x32d2502ca051196) (w 0xb5c2f84d958b5a 0x366602c810a9b2f 0x325a409c81309b9 0x79c1404d9b83e6)))) (q (q (q (w 0x367603e817483cf 0x1ef26cfc52d1109 0x13f43594da180fa 0x34860f18d209b47) (w 0x1d422d8c4590b61 0xa6438e4da58322 0xa7c15287e88e3b 0x13f417683aa9b4f)) (q (w 0x281c30e838f0a02 0x13f435d4da98b5a 0x1c742fb4dab8a02 0x150430e84fd05da) (w 0x1c54387894712f6 0x14046d142ed8ba2 0x301e603826c8e3b 0xc525d3cba70c35))) (q (q (w 0xa6437b4da3820e 0x9bc00f81b49b5b 0xb3c19f4daf84da 0xf642a142cf828a) (w 0x1fa22e8c45b0ba2 0x114c35e4db183ca 0x1af627a850109fa 0x1af202bc23500ad)) (q (w 0x251c5038a090ba2 0x1aa4355897b138e 0x1af62d683910d4e 0x36ba6d9c1451289) (w 0x5ca6d7c6350cea 0x14c44424db581d6 0x2c4a6dcc4531b6f 0x274c30e4b138b56)))))) (q (q (q (q (q (w 0x36ee0ce879a93a7 0x1ef26dec4f50a81 0x14143cd4dbf8322 0xd141b38a071b83) (w 0x225409e87bc9b87 0x2c1658286a69b8b 0x1ef46e3c08f02e9 0x372e0528bd09b93)) (q (w 0x373644e85590bdd 0x183a6e7c1390c61 0x13343084dd18afe 0x32ee0f48cba9ba7) (w 0x17f43f48dd58ab2 0x373644e822d1b9a 0x1ddc094819b0f35 0x375e3218d7d0662))) (q (q (w 0x313a6ecc1290f35 0x26ac6edcca104b6 0x374444f4ddd913e 0x11be23785e09bbf) (w 0x1c3439585d11b51 0x1c1437e88dd128e 0x36a62d685950e0e 0x377e10b88691bbe)) (q (w 0x9d40038c1d0aed 0x26ac6ee8c9f13be 0x375a60ec89b113e 0x16b42ca870711ba) (w 0x15546ef8897183a 0xd3430b88270bde 0x163c10b87bd10aa 0x1fa260ec83f1b9a)))) (q (q (q (w 0x377464fc2a70542 0x36b44914dd7913e 0x307c2ca83010376 0x237432186fd065a) (w 0x16b430e87350e56 0x30742fa85fd1bae 0x185c41387e71132 0x163c10b8855069a)) (q (w 0x169260ec83f1b9a 0x32fa60fc5b707f2 0x10843fd83c1171a 0x2274435889b0ab2) (w 0x89633c82249b5b 0x37362e282a70fd1 0x22526ebc29b0ea1 0x377e27a8ddd8a62))) (q (q (w 0x13d40284de192a2 0x36a42e8850109fa 0x227c2d68a071496 0x226443484311bc2) (w 0x11545ad8ab280a3 0xab430e87510bea 0x15fc34c85e30b56 0x16ac64f8ca096b7)) (q (w 0x2acc2fa85fd0c3a 0x2d6c22485430962 0x15ec607854296b7 0x1c4229861d181f) (w 0x36a65ad889f0b5a 0x15542d689dd0bdd 0x22146f08051113e 0x25ec4e389471b52))))) (q (q (q (q (w 0x1a9c35486ab0dfa 0x14644b838f0d4a 0x3c24e9c5f513a5 0x19745598177099a) (w 0x1d4435285fd00fe 0xa8415689230fd2 0x2bd46318285054e 0x2776435889b0afe)) (q (w 0x4f41f887030b25 0x1554239852b112a 0x274c2d685ef0be2 0x22144ee889f0b5a) (w 0x1ef41a680510a5a 0x1a646e685e280a3 0x23e459a47038afe 0x2da42f287030892))) (q (q (w 0x12c45b588951bbe 0x13c427a85fb0bfa 0x15fc4a88dd10c2a 0x24ea381c86b1136) (w 0xa0c03a809d1bae 0x15b42588a9f110a 0x17bc30786110af6 0x6ec1f98a4a93a7)) (q (w 0x1bdc3618a650b62 0xa5c14c8047164a 0x23640bb81730ba2 0x1bf44e389470722) (w 0x1cc439988dd11fe 0x17d430e87350e56 0x1c0c44f85ad13a6 0x1f9c44c8897060e)))) (q (q (q (w 0x1ddc18c831b069a 0x6943a84299863a 0x26ac2d68abd0536 0x1ddc14c84cd0c2a) (w 0xd344138051063a 0x30746d687bd10aa 0x254444f4051907e 0x16c614d8c248533)) (q (w 0xa622e8c1930ea1 0xe3c35589471526 0x17cc3fd84808533 0x22141a682988e07) (w 0x14bc44b84f50a6a 0x89214cc533112a 0x190c4bd866b140e 0x1bc437482970602))) (q (q (w 0x227c2298a931296 0xd343f3889912a2 0xa6418c831b09ea 0x14bc44a8885112e) (w 0x99c41385330a6a 0x20fc028822590aa 0x23640cc80f080a3 0x136c37088ff0533)) (q (w 0x274e09e85f308e6 0x277624283d50755 0x150429f82c3081a 0xcbc52e84db0c3e) (w 0x256c4cf897b0dce 0x2cd627a865f0cba 0xcbc34e88ed1a89 0x13d459a88d90616)))))))) (q (q (q (q (q (q (q (w 0x17f450f4c1d827a 0x227c3a887e9184a 0xaac15182a9053a 0x2bd42354d45850a) (w 0x25ec4cf8c7c9b5b 0x37361bc87e898fb 0x13ec6ebc1a10f35 0x3c26efc65f18fa)) (q (w 0x378e46c8de1834e 0x225c6f1813d1bbd 0x30764348827183a 0x11e42c882c50665) (w 0x156424282f1113a 0x136c29f840d07aa 0x13d452e854113a6 0x209c09e889910d2))) (q (q (w 0xb140d08896858b 0x197c4bd899f12b6 0x1e6c14c865d0dce 0x1ef444a8c1d06aa) (w 0xcc403a8bb28533 0x4a46eb42c582ea 0x198c4e38d4493a7 0x1fc0cc8777124e)) (q (w 0x297641382a90ea2 0x1fc5d9c19d0ea1 0x351664d8be4983b 0xde43f48dd503d2) (w 0x29746ebc39706ea 0x14441f81290f36 0x19743738a929bbf 0x1d443cd87370a0a)))) (q (q (q (w 0xaac1548a5d113e 0x3c40d187509bc7 0xeaa6f2c1730e6e 0x187c20a83d5091e) (w 0x14fc310854102c6 0x375c3cd8de78a0a 0x25ec373832f0586 0x197c32e865712b6)) (q (w 0x22146ef8de31bca 0x21a42958531112e 0x14414c87bd104e 0x11403542c3907e) (w 0x71c32480390156 0x10dc38e8dab0a02 0x296422a84bf0a82 0x1d4432586c90dce))) (q (q (w 0x6743bb86630cba 0x377c60e819902ea 0x14ac2988897110a 0x1443f3889910d2) (w 0xd541a883530f36 0x20fc14c82c3107e 0xb1201cc7bd00a2 0x3732022c8ff0c86)) (q (w 0x25740bc406b86ea 0x36f214cc3310157 0x11544b042c388ba 0x2254512888518fa) (w 0xd5428285330a6a 0x225c3a884bf8f36 0x20fc0ca81910312 0x276201cc03900a2))))) (q (q (q (q (w 0x3dc18d8319052a 0x1a940b9838f0722 0x23b403c80770c82 0xd341978a3b0d3a) (w 0x22742ac8d3680a3 0x36dc30b8da916b6 0x271c353897b112e 0xe4435589470d52)) (q (w 0x85c44a852b050a 0x23b4197832d027a 0xb0414283910d4a 0x1ef442a834d0072) (w 0x179c2b84077907e 0x11c45b583dd0c1a 0x2934650857f084e 0x15ec4c688e080f3))) (q (q (w 0xa6c562889d0722 0x115403c889f176a 0x226c298888500fe 0x225444b834d10d6) (w 0xb043a88051027a 0x21a444c87e7104e 0x20fc01c819b032e 0x77410b827c80f3)) (q (w 0x5dc187832d00ea 0x1a9432e868d11da 0x1ddc078831d1afa 0x1d4213ec34d104e) (w 0x379c44b81a500a2 0x1a94395838f0632 0x1a744768659128e 0x1e43cd8129065e)))) (q (q (q (w 0x2264434807704fa 0xe416088270fce 0x20fc3de8855069a 0x2dac56a83c080a3) (w 0x1de526846908da 0x1460288225107d 0x2fc00e83d50ecd 0x187c20b8041091e)) (q (w 0x5d40b9853f0a82 0x251c395816502c6 0x1a7447686590c82 0xd540948505065e) (w 0x4f459a88d8803b 0x2f94035839680f3 0x197c4ad832d042e 0x221452e807f124e))) (q (q (w 0x209c03c88950a62 0x1e6c0cc80f10eee 0x21a444c87e7003a 0xe416080510f7a) (w 0xaac526406b907e 0x1e6224845d113e 0x2fe09e84f51679 0x14c44428a5d072d)) (q (w 0xd1403c80bf112a 0x3c40ce875100d6 0xb0400e879b0332 0x22643f3883f0072) (w 0x1ae3de805110d2 0x1e64e9872102e5 0x1ac44b81a100a1 0x1446f08078817f)))))) (q (q (q (q (q (w 0xd543de806b112e 0xb0441f80bf0f36 0x624028406b8072 0x63c028407980d6) (w 0x3946f340bf80d6 0x19644a3872b02c6 0x1c8c072c69d11da 0x14142998895144a)) (q (w 0xb044348195112e 0xd5403580510072 0x2fc3bb883f0f36 0xe043f4403980f2) (w 0x162c44f405186fe 0x21541c8829b194e 0x31cc577889e80d7 0xe4414d85f90c22))) (q (q (w 0x1e642a886b1136 0x22840288211194d 0x15042d58b42817f 0x1aac4e389470bae) (w 0x10a45b542258d52 0x1844639862b04fb 0x226c05f82958bf2 0x192601c88a110d6)) (q (w 0x16d466a8cbd0bdd 0xe44508ab50c46 0x1c762d58ab48d1b 0x227c14d845d0bae) (w 0x1ac35489c70d1a 0xdfc1c0816b00a2 0x215401c88a1068a 0x1a362fc862a80d7)))) (q (q (q (w 0xa524b0c0391142 0x225c3a8864900d6 0x21ac44d819b032e 0x17c2035c0391142) (w 0x11646934295962e 0xa564cf82948c93 0x1fa430085490c55 0x263615682a1035e)) (q (w 0x180431385db194d 0x28ee15681af0a92 0x146c2a18db91129 0x296c07581210962) (w 0x1a94355865d128e 0x69405b8391112e 0xbe451d889f057e 0xd2c12e838303a2))) (q (q (w 0x20fc3de879b10aa 0xa9c4c640b7850a 0x263639b8d9e85f3 0x1fa41528751035e) (w 0x18ac316860104be 0x12343b34a3b8f7a 0x3dc07d804108b6 0x5d4112845912a6)) (q (w 0x2264434889714b6 0x594352865d0fce 0x1a9c32b812902c6 0x11e252cc34b0722) (w 0x2a0c46c80c90912 0x1d441e8889500ce 0x29640d289650a12 0x28ec278816502c6))))) (q (q (q (q (w 0x1a9c32e86d90cae 0xbe444f83910d4a 0x21ac44d8899016e 0xd2c01c88a1104e) (w 0x1ac3cd812910aa 0x19e142883f0f7a 0xe0c2f080b513ed 0x6bc6e886010c46)) (q (w 0x199205ac0391142 0x9842e08cd5098a 0x21ac44d862713e6 0x178205bc0391142) (w 0x2dc2ff862308d6 0x226c43580391142 0x18942a985e0816f 0xe445080b5016e))) (q (q (w 0x15642b68cd4816b 0x22843138997194e 0x17e445040b78072 0x2d7c29f40c98072) (w 0x4a41a580450de2 0x225c06480b709e2 0x20fc3de88550f36 0x263205bc06b00ce)) (q (w 0xe44064c6a50cba 0x2dc0d287510536 0x4a403380b5113e 0x2154035879b0696) (w 0x1492033c83f0f7a 0x10a42f8849309c2 0x2d62fc868d0c52 0x6943a880c900f1)))) (q (q (q (w 0xe44508067016a 0x1e6c09488550696 0x19e41f87bd00d6 0x2b82035c4e10be1) (w 0x2fc34640798bf2 0x1d46218ca6816b 0xe3c352865d02ee 0xe4450834500a2)) (q (w 0xa5432f40b790aa 0x144c44a813d11b2 0x2dc2fc862b09e2 0x3c401c88a1107e) (w 0x209c42a8777063a 0x2fe65e8cd4816f 0x2de03380b70f79 0xd2c18e8af91af1))) (q (q (w 0x19743528d7c8193 0x3243cd41a5963e 0x20fc0338777016e 0x19e3de8855104e) (w 0x328205bc4f71505 0x2dac30a40c98b6a 0x1fa214ac5c10b16 0x21ac44d82950b86)) (q (w 0xe0e094832e85f3 0x144244c587194d 0xe445085f90c56 0x18ac1308a16898b) (w 0x228426285f9156a 0x19a262c03900ce 0x1c846bc40678582 0x10343b345ff8252))))))) (q (q (q (q (q (q (w 0x3ec0258625890a 0x136c29f854101ee 0x251c46c89191586 0xcbc34e86410dbe) (w 0x22541e88897027a 0x21a428986cf0a3a 0x21ac3f3889b1132 0x2752025c4f10f7a)) (q (w 0x10431847678252 0x296c0ba80f701f6 0x59412686350252 0xcbc34e86590c82) (w 0xe441c7831b0632 0x209c3f3889910d2 0x1d9c09484f110aa 0x1ef4413804b0f36))) (q (q (w 0x3ec02486248083 0x136c29f854101ee 0x5cc0ba83331586 0x197447686d9128e) (w 0x12e09e86a50d56 0x1e6c36784cf0ce5 0x21ac44d80410696 0x1214583404190aa)) (q (w 0x136c187853f0692 0x35f45dd8393081a 0x2cf44cf863d0dce 0x197c330865d0096) (w 0x225c09e88d9146e 0x1b3c28e889507a2 0x226c44c88690a26 0xc74278886b0fce)))) (q (q (q (w 0x1e6c1a585fe8097 0x1043bb80f10096 0x209c41f8067098a 0x1ef442a80391142) (w 0x2282025c1850083 0xe0405f4067816a 0x2ad4315855906fe 0xe445085f9132e)) (q (w 0x2d601c82c100ce 0x142033c03900cd 0x17e410b862b17ca 0xe4450883f065a) (w 0xe3c35288ed00ce 0x2d40258777063a 0x2582025c855104e 0x175a025c04b068a))) (q (q (w 0x13dc662405188ba 0xe465488a080cf 0xe3c180832e816b 0x2a4c37888dd0c86) (w 0x2fc05a889e817f 0x2254512889709ee 0x14d4299852f110a 0x20fc025879b0696)) (q (w 0x12e0208855104e 0x226c3678585194d 0xb0403c40b590d6 0x1b6419780b700f3) (w 0x9343a040bf91da 0xc6c18c848d082e 0x58c0b285410a7e 0x1954373838f0722))))) (q (q (q (q (w 0x28941a580bf0d4a 0x225444b80b50f36 0x12c27885330a5e 0x226443488550082) (w 0x2284413883f0fce 0x236444a40418072 0x12e0cc851301e2 0x1fa205aca7d0bc1)) (q (w 0x2fe1bb837b0912 0x93602080391142 0xf4601c88a10d1a 0x1842206c37b0fd1) (w 0x12c0d5862904fa 0x18142a086f111fe 0x1d443f4845d06ee 0x226c15182a9053a))) (q (q (w 0x118444f84f110d6 0xe5a025c7bd112e 0x10441f804b049a 0x152401c88a107a2) (w 0x287c2ec404b87a2 0x1fa422e8605153a 0xa14154829d0ea2 0xe5c68b8461113e)) (q (w 0x12c0ca8897017e 0x228402083d109e2 0xc2419640398072 0x126c529404184da) (w 0x374438986150097 0x226c44f89ab1942 0x2bd463140bf90d6 0x21ac44d889f1356)))) (q (q (q (w 0x23845b08a12849b 0x2c4c30e427d8ab2 0x238c476897b0082 0x2dc41a686a50d4e) (w 0xa1414880be8553 0x4bc2fa82a907a3 0x209c40688a10ab2 0x238c47680408553)) (q (w 0xc041828c06891b 0xd3424686a51246 0xaa444e821f07a2 0xe44068827107e) (w 0x1742154c8551142 0xc0c0bb44c5851e 0x17fe03e8bb28ba3 0x190449381990eed))) (q (q (w 0x18f610f889c8c4b 0x1904196830b02ed 0xc2e340868512b6 0x4a41498bb30f35) (w 0xc342b982991356 0xc2c137827303ba 0x12045fa46598ab2 0xfe42988aff001e)) (q (w 0x23c44288010782 0x156409785fb0cb2 0x203441f886b1136 0x196641382a90072) (w 0x27d40dd8d95017d 0xcb45db869b0dee 0x78418683090532 0xc2c1378273050a)))))) (q (q (q (q (q (w 0xa6645087e710d2 0xc2e44f89ab1ae1 0xfce37a86af07e5 0x281c0dd840f09ea) (w 0x27d43958d950b2e 0x275c196869b11da 0xc2c2d68289051a 0x1f9c44c8869050a)) (q (w 0xfcc0dd46af910a 0x32d42cb841909ea 0x1cac2d782530c42 0xb7c22d8b2484a7) (w 0x1fa42d68a090ba6 0xaec15a82af113e 0x174a1f9c7e71132 0xc2c2d68d9518e2))) (q (q (w 0x1a6c4fa825307e6 0x9b402081dd03be 0x106246870d110a 0x256c198813d1bb9) (w 0x1d4435780410d02 0x224047807d110a 0x196444e82990106 0x20fc4508039101a)) (q (w 0x1a12020c8270552 0x4d46e742538c4a 0xa6405583328533 0xc3418481df0c6a) (w 0x94c13940ab83c2 0x1f9c44c88690156 0xd441a98827101a 0x1e6c2ff83550f36)))) (q (q (q (w 0xe4406804106aa 0x106154883f1142 0xf042c28b8d1739 0x156409785fb0842) (w 0x10410b821f113a 0x203441f886b1136 0x18d2020c8970072 0x1043de40ab8532)) (q (w 0x9bc142824c8083 0x300a126c26f0526 0x1f43cd824d06aa 0x274c0d487510342) (w 0x77c4eb424d8f7a 0x86610c821d03c2 0x132c1e085851739 0x156409785fb0842))) (q (q (w 0x87c44e886b1136 0x2284406824d042e 0x20fc01c82a90082 0x87614986328083) (w 0x9360c485331449 0x94e1548041107e 0x12fa072c50501c9 0xd54072832f0582)) (q (w 0x63c3a8879b0eee 0x39643481910312 0x39214cc4f50c3d 0x104450883f04a6) (w 0x1040ca88970552 0x328444f40418552 0x9b42d582850522 0x156444e821f0b2a))))) (q (q (q (w 0x1a941c640e58aaa 0x17041e04253891a 0x2acc65089c50922 0x94c1428291113e) (w 0x17c42ac889d043e 0x226c1608301132e 0x38a129c5f910d6 0xc2c5b440e38ab2)) (q (w 0x227c4d587511566 0x3941428291051e 0x1a6c34189f504da 0x38c44e821f065a) (w 0x17e4413886b04a6 0x227410f892c81cb 0x39412980e3060a 0xe44068827107e))) (q (q (w 0x32d2129c8550082 0x1564258889d1576 0x1614385860d0aaa 0x13c428f86cf0a26) (w 0x17e4639868d0b56 0xaa644b886b1136 0xc061a5879b068a 0x203441f885504a6)) (w 0x129c0410072 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,564555065922452710034360025104),(14,2535548817783202240660741470543901),(16,1425454),(21,70729023428980979902242951),(23,1103488573884522677),(28,102266796630102),(32,138550948839510),(34,130872714015360478022459418),(37,74055598826993988536762541),(40,13577312604388260708369),(43,842270998598623371),(44,96768768655499),(47,65893947393870761792094364),(49,16616688715103144019930474951534026758),(50,85837127803408787347546131),(51,29319808793399880902377501),(52,1541626551262151097847801211600902),(53,134155251441842),(56,111225787599529900205940815),(59,8892357570907484659857),(60,16979222579),(77,932325396946477086),(79,788217355763310608),(81,1585320401054588945),(85,16616688732437931716369072554770653190),(90,12987593325155904659548),(91,12765583798204147130397),(93,70427603743407104456769676),(95,138550277177430),(100,139104396075184),(112,1032498818955813392054854328346),(113,16980467894),(114,626452669176327632369536589862),(120,100065758928919),(133,873798944165191818),(151,134156191023286),(157,122407096840658888262115334),(210,2398346975798534291481),(218,1324087979945549830),(221,2900067),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(241,100616656593031),(243,792729753027199111),(252,1017922379652120710),(258,12281339943),(259,3200293065054567012813739536248985118822244366),(262,15771877406),(268,2028404386284037923464322595741730),(270,309519165923766788923020664849),(272,2170465435547780508135207559380998),(273,238053864235030),(274,97025631923314147166126128),(275,10994736881380184383498),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(294,869282145028759579),(295,846779546028318867),(297,1008911882130997334),(316,788223404620783751),(318,596758131887771836694138372270),(330,76473450488747292336922777),(332,14020088509750865256508),(340,76472823078733364559568943),(353,12987070839973862924305),(354,777512789361363335492502020122),(355,1378131176279400466),(357,8412539550912639918227),(359,846779546430840979),(366,837769598330101906),(374,1393950400484699771843939155262096077067001890),(376,7707625167042142998958508983517250),(380,9335137999111438147670),(382,959382731724595378),(384,76472822619315623355179055),(402,247605237042488134778759692312),(449,11584825526706189361181),(469,4316916457403008434228),(470,14794739153262386675778),(485,8043694749126906568850),(487,113263121064070),(488,1134954389459836975),(493,68915929865476964667949194),(498,1712329),(501,8634085116382599127127),(506,12175328513094859710474),(507,12175328519691929477130),(513,981897982156300426),(514,1053955576194228362),(515,1053962173263995018),(516,1053962173398212746),(518,9334921799941045420118),(528,129207784546474),(533,8154384215269987958920),(559,8892357580805304344770),(560,16980517057),(565,8892357587952331268290),(567,1085497267669303441),(571,2028466291749516060052333485178886),(572,30226318708694410943070226),(576,119860996235410),(580,2072745),(582,124823804750241925240840234),(592,1103480874954039442),(610,8301750952793412608047),(613,1026944424662892738),(619,124258706972807),(645,139104060399829),(651,8412728729037172129949),(653,29319808829428677921341469),(659,1135030266232520860),(660,309519165923789313520106602544),(674,8744765618765524795548),(683,30225137972940911122120722),(702,197919140020264),(723,100065222516752),(728,13577312602188029632529),(729,2271899778577775247328590166507564),(735,76473561164692741804105885),(740,1080994218401956012),(741,1135037413930401964),(742,1135039063399170220),(744,10551794345579810906126),(763,204517015191604),(772,27381121078),(791,9298212923638247186507),(792,14351864145614343323654),(793,37783101309053563100954672),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,1053889595764498475),(799,3023169),(800,3514655),(801,3547451),(802,3579064711052628901902),(803,18136064235225958058344462),(804,153824247165813226898073070772647151149090),(805,3481873),(806,3514641),(807,3547409),(808,3547417),(811,3416349),(813,3547421),(814,3383583),(818,14496923815),(819,238054401105934),(820,14499591230488700059682),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,26844250166),(825,2072792),(826,3186983),(829,1974361),(830,14647165200672710262850),(831,1445681871819456550),(833,3481903),(835,34155991687194967395319822),(836,3186995),(837,526967339515011090),(838,16980345020),(839,157786428899408),(840,3547447),(842,783706608773414958),(843,2072665),(844,16175169744),(847,8265010643666361106462),(849,80273610948675),(854,4169432579004432842800),(856,103366643867802),(857,14942313105852063088706),(858,80273610948709),(859,711649014735487006),(860,1080944184179867760),(861,15052993570294320398402),(862,170159960976375138586196315947073758691338),(864,702641815480746012),(866,34156139261164601313984526),(868,3481935),(869,3514703),(871,9335079443521531822237),(872,3383639),(873,3449175),(876,3383643),(877,2842911),(879,3514715),(882,1053922586415644778),(886,134155586724023),(887,1049464071731642562),(889,116010759110803),(892,14094393525),(894,3383659),(895,32644945066125572801159182),(897,124259445129362),(900,10551893426970099425297),(901,134155586978004),(904,202866405605456),(905,623994626325265091366158205100),(910,16980344941),(911,2292152473388911681105456876044358),(912,1292566082363998234),(913,11585118278274758623261),(914,684627416971264024),(915,1026919683100868776),(916,1441187618846343197),(918,209463475404888),(919,228702781145136),(923,1288072926217846801),(948,11806425149669825175577),(965,70729097265498520043225259),(966,127557241856135),(982,8633918497494601515146),(983,454667425350373421740721181635997675683870),(998,1589832797848731696),(999,12282380423),(1001,819735405792378934),(1003,837768498281513018),(1005,864771402066083904),(1007,9003065053099349885075),(1008,309517351944682982885281710094),(1010,927821796849270862),(1012,98967590600790),(1014,981864992377716826),(1016,1008886590141939808),(1017,10551947485560401289245),(1018,64080595611984007657504902),(1019,15168413909),(1021,15168348338),(1023,1135006073687965820),(1024,15168299209),(1025,1999017),(1028,1049462972622774484),(1031,4169432588351825117201),(1032,7158183480143924772998),(1033,27808651491857247890653210),(1034,1026942225236975816),(1035,1288077324264349710),(1036,16980312245),(1037,76473561164710336272146626),(1083,4169319985712931749905),(1124,8264925050529462878257),(1125,864786795631353905),(1126,12322934001327489499206),(1127,139102986404021),(1128,11142049619144025038865),(1129,2629919),(1130,129758144315587),(1131,157784281153584),(1132,1288079525166702614),(1133,846779546229465235),(1134,3547457),(1135,2398328957551734079502),(1136,15772483782),(1137,3383599),(1138,194065882890254),(1139,194065882857486),(1140,3579064711049407283214),(1141,157786428866640),(1142,3383611),(1143,2892091),(1144,8855148803293056737310),(1145,2028448957264014187371642338213922),(1146,3579064711049407315990),(1147,15839617219),(1148,1026940026280878283),(1149,9039913523944877555868),(1150,15839617226),(1151,3547423),(1152,238046348001294),(1153,1058448728514674830),(1154,9335137989768072790221),(1155,12550856854),(1156,100617059246215),(1157,309519165923712734181814820878),(1158,1441214007528063023),(1159,2482463),(1160,8855139778499468304443),(1161,12282380311),(1162,15839617194),(1163,1585329197751664657),(1164,1288079525166702606),(1165,11142315338119512449038),(1166,8892199937224012447774),(1167,873801144060690566),(1168,2914918868503522131982),(1170,1062978716488294539),(1171,1288059732078305294),(1172,139104596893867),(1173,2398346977998698528794),(1175,1139543212648366288),(1176,2398346971951317434382),(1177,1292559484488826894),(1178,1771099121151404851214),(1179,127558516924591),(1180,16980263090),(1181,2398346971950243561486),(1182,851266649557827642),(1183,37783211994024354301739068),(1184,4612172460518827057181),(1185,134156593594569),(1186,80273610948694),(1187,3514721),(1188,2892097),(1189,37782510941179012280967216),(1190,3579082725450198777904),(1191,24181431311148993462222862),(1192,8891893646813913686076),(1193,3579082729848245289008),(1194,707150362641645626),(1195,2892123),(1196,1139544858761240749),(1197,3416379),(1198,2580767),(1199,3121499),(1201,1134987379708313724),(1202,9335079445721964413122),(1203,100617126535338),(1204,1414228693312036890),(1205,16980418780),(1206,105565330792512),(1207,12886392896),(1208,12215107614),(1209,3547439),(1210,138550679928919),(1211,100617260753046),(1212,9335079443522806939842),(1213,3416445),(1214,16980418748),(1215,16980385945),(1216,111230030706449573086756912),(1217,106115422896301),(1218,103366643826827),(1219,1589797059895312398),(1220,29319845686878681667256334),(1221,67706745750898610778406958),(1223,500184299868763656465291255862),(1224,123157516910679),(1225,15033876576),(1226,132504104698031),(1227,16980394162),(1228,111230030526305587991805976),(1229,3383631),(1230,2892111),(1231,3416411),(1232,15772303538),(1233,138554102481008),(1234,16980443352),(1235,2744607),(1236,2951834874649078087697),(1237,15637282902),(1238,2951834874649078054926),(1239,103916131229862),(1240,127556637876399),(1241,100617059385486),(1242,1134992872366907451),(1243,1597606),(1244,8265123215508995563547),(1245,1876178),(1246,869295345141883022),(1247,869297544702107818),(1248,229),(1249,102816619372691),(1250,132505715417264),(1251,3481969),(1252,1135030266030686301),(1253,129206173802669),(1254,927825092632322126),(1255,94905289007684416478355482),(1256,1441187618644942865),(1260,2028404384168011861222355525255174),(1261,2398346971951317467150),(1262,35364364118016328053833780),(1263,1053944579265749130),(1264,139102986608828),(1265,2580783),(1266,87421711204368),(1267,102814672461867),(1268,309519165923766777377276010522),(1269,129207784136843),(1270,129207784259693),(1271,72846488503903778604712080),(1272,129207784038539),(1274,3481963),(1275,103915594293390),(1276,96218677321870),(1277,13355929156954310008879),(1278,3416427),(1279,132506990543049),(1280,8560226104488653357120),(1281,1080959577744744497),(1282,8855301942176215605295),(1283,14020088508102268911676),(1284,13577366650333239574576),(1285,7084252354570109820987),(1286,8855301946026721869968),(1287,7084401006900703273116),(1288,119861331779735),(1290,12953550897),(1292,106695673137442950270910544),(1293,1769577),(1294,102816619479190),(1296,102816619511962),(1297,869297544030929050),(1298,981870486445580315),(1299,119310837670022),(1300,9298244509318241714380),(1301,1585320401323089945),(1302,6715398548333900587023),(1303,157786428899416),(1304,3579082729845963309078),(1305,1288077324264357913),(1306,124258908332215),(1307,3394610777814538117142),(1308,2213875024314985824270),(1310,14027399334),(1311,16376488146),(1312,26296350451642499535708185),(1313,139104597278893),(1314,1441220604597829661),(1315,4169450602750334599185),(1316,38884340952089902338810253204984905775),(1317,13356005721448725102666),(1318,16174940336),(1319,1585320401323089943),(1320,32342381650910976496230442),(1321,72846340898429289400500397),(1322,134702725243050),(1323,3579064711049407315982),(1325,1288061931101593622),(1327,3579082731499056414794),(1328,3579082731499056414746),(1329,3579064711052628934726),(1330,13577312604388730871887),(1331,132506319249577),(1332,4612208495364301086808),(1333,15168348370),(1334,4612208489316382900253),(1335,1292583126337929242),(1336,4169432588351825379376),(1337,157240564899862),(1338,129208187207880),(1339,9335151511563212128460),(1340,134705409613990),(1341,111611974123661),(1342,193528073035868),(1343,1589839395724034140),(1344,8670843515787550220422),(1345,12765561280206010277917),(1346,194065882890262),(1347,4612122915974116999197),(1348,846779546229530781),(1349,12282175623),(1350,1974488),(1351,1900633),(1352,860249),(1353,1585329197751697487),(1354,13356163207),(1355,193528609906780),(1356,13577312604388260962352),(1357,190771777732688),(1359,4169450606599229603919),(1360,1288077325875011610),(1361,1017914133046411399),(1362,1769641),(1363,1585320400987488281),(1364,15168102569),(1365,15168102581),(1366,1044959372189958338),(1367,13356465095208189386826),(1368,1657452763560935472),(1369,16376537304),(1370,16980476124),(1371,129758143275051),(1372,11584965138294637936671),(1374,7969556451925602828336),(1375,14094360757),(1376,157240296464398),(1377,12765561280205473407007),(1378,37783101295536166142435376),(1379,3579082724901046706193),(1380,1999073),(1381,193528878342224),(1382,1139544862318100653),(1383,9335115476168116601026),(1384,1012721393541574235948121702410),(1385,134702456807590),(1386,16175005909),(1387,104576695564619044209549341),(1388,1914091971287842864),(1389,175933739245628),(1390,247605237042488138627654451218),(1391,116009685147786),(1392,16376021075),(1393,15570878503),(1394,10551947485558790660121),(1395,2072801),(1396,12282224787),(1397,134155653800114),(1398,12282150963),(1400,1139540462862344379),(1401,106115422879917),(1402,16175079637),(1403,3394610782210705539094),(1405,71032804572534009650282690),(1406,1135039063264952522),(1407,8670987639222433071242),(1408,7158129430352400441490),(1409,12281339927),(1410,1445724207648178236),(1412,13288915049),(1413,626470204061682465020520759490),(1414,12765709898993713274909),(1415,1139543212648267957),(1416,30225248662412552634171410),(1418,14020088509751939129436),(1420,132506990485680),(1421,1085495067505336465),(1422,12282306710),(1423,1288059732078313497),(1424,1085496717980950733),(1425,1585329197751664719),(1426,31737992437986521172475938),(1427,37782510941183410327478320),(1428,1504313881341321230),(1429,1504313885569187919),(1430,1914123853098246158),(1431,106397794988025603334725646),(1432,15168250022),(1433,76473192009122789901680778),(1435,1139516821147566234),(1436,29319845722916825340444701),(1437,1585335794821431325),(1438,3579082725447916797974),(1439,1139543212648243401),(1440,846779545692643467),(1442,1135039063264878779),(1443,1058452027854921882),(1444,1135039612953690313),(1445,15385147557460469604381),(1446,12550856870),(1447,106392593258419289309585438),(1448,8412710713539151020189),(1449,958569),(1450,2150183021712667094620374800023562),(1451,1044959370579132584),(1452,1139544862318362829),(1454,4612122915974116933661),(1455,1998937),(1456,1085496717980852429),(1457,8892380107599735521474),(1458,8633895950355312517174),(1459,1139544861915447469),(1460,1044959372928204994),(1461,1026940025743884441),(1462,72846451646456524242100418),(1463,1441220604597854264),(1464,1441220604597854256),(1465,1085491769574539458),(1466,16980443317),(1467,139102986395829),(1468,13288415331),(1469,842273747780214938),(1470,16175005865),(1471,11621863147636018077725),(1472,119310502117542),(1473,1139531665762648237),(1474,128108339847318),(1475,1441187618846277661),(1476,119310837670039),(1477,1012721393541574235948121825294),(1478,15772360905),(1479,279803768724232382397687652426),(1480,8891893646813913686075),(1481,132506990280785),(1482,1769653),(1483,3579082731498653745226),(1484,4612208486566060326968),(1485,1058449279075934381),(1487,124259512238227),(1488,1135039612953764041),(1489,15772237994),(1490,139104597016685),(1491,114860939934231394727460941),(1492,8265136760399987286172),(1493,1288077325875011598),(1494,8117274542246028476477),(1495,14020088505352482938909),(1496,13577902622674797863020),(1497,106113408876560),(1498,37783101309046965024546833),(1499,123615100291544634567647238),(1500,14020966716625669070901),(1501,1441187618846318617),(1502,102816485294234),(1503,819754099772031030),(1504,15168381141),(1505,1049435481946013865),(1506,792729752825897095),(1507,15772360917),(1508,1085463729074946190),(1509,119861331779730),(1510,1139544860908757171),(1511,1013409982253105206),(1512,8633913992245169733770),(1513,127558516859049),(1514,8670987648019868237962),(1515,4169401058206027431950),(1516,103366643630227),(1517,932341891634348177),(1518,139101174358189),(1519,8670996654669367443650),(1520,68312389324404028293038134),(1521,15168135349),(1522,96768768688297),(1523,7121294495598012334134),(1524,927840490828922958),(1525,1288079523287638030),(1526,1360178899908419598),(1527,1950150451093954574),(1528,8265082710607321956496),(1529,873796744135131270),(1530,1017928976990388370),(1531,16616688737389691836617105506075492358),(1532,12282355862),(1533,6567734513308464062525),(1534,4624869764775942602002249773301894),(1535,1085495065357689003),(1536,65894168840314705865482287),(1538,67707557569739948162424879),(1540,76473561110659443088392348),(1541,6862837375892594237487),(1542,16376463449),(1543,1585331397311864912),(1544,132504104689837),(1545,11142189231282564939793),(1546,15167774855),(1547,72846193324476700395323568),(1548,134152365203603),(1549,16175087782),(1551,1085496716705767594),(1552,119310904795302),(1553,927828394320977935),(1554,13577312602188029493265),(1555,1085496717980573866),(1556,14631223386),(1557,7600896314770914394139),(1558,8855274911783164182555),(1559,15033172023),(1560,554652147894093435380882333750),(1561,16912924796),(1562,100952906505339994402013198),(1563,7600923336362504347663),(1564,8412584591307564245134),(1565,8412526042313250930856),(1566,54408008332827574003646598),(1567,7158183480145401471146),(1568,7158183480145401471149),(1569,128104850071694),(1570,810742502202261534),(1571,864790096045736000),(1572,824256600088977543),(1573,58035191638054383008211008),(1574,1135037413930442924),(1575,9298244509318241452204),(1576,102816283992218),(1577,124258639724678),(1578,15772205222),(1579,15772483750),(1580,121510666330258),(1581,6862977020473640075402),(1582,1080977166776803345),(1583,1134992874514653275),(1584,8264857502583775559738),(1585,72846340947976033335263408),(1586,8264979100320718872634),(1587,1860030631871332366),(1588,1139543212648366256),(1589,12322906976431257542726),(1590,1585386372356235281),(1591,986391685037899935),(1593,16980476092),(1594,9335151511563211866284),(1595,134153036587155),(1596,71032730812578761746538634),(1597,1058470170803527855),(1598,126037084298715869127082010),(1599,8633787863964255625246),(1600,623994626140594960057253593254),(1601,123709286932626),(1602,792729753027223687),(1603,96768768532615),(1604,1135039612953428137),(1605,7158142941701373878410),(1606,7158160956099883483274),(1607,76473265980763713637466300),(1608,1085496717980590253),(1609,8265100726655300206736),(1610,134702725243019),(1611,130303873360038),(1612,8707921672962785788108),(1613,70729023428980979902275750),(1614,139101174456496),(1615,1085466478122491990),(1616,16175169712),(1617,139104060137653),(1618,100066162040862),(1619,2072808),(1620,2072817),(1621,8043492043707663343646),(1622,12765628834750780792858),(1623,72846193301957052991029393),(1624,1139544860908757149),(1625,124825538748690652589318155),(1626,13355929156955920621615),(1627,8043492053604476100638),(1628,8043735295270669844679),(1629,15168037033),(1630,8375632554165831827623),(1631,1769673),(1632,1508732266602610702),(1633,15369765016),(1635,60150922525369571753476231),(1636,67707852726712808970059920),(1637,123159866613912),(1638,1115127105272613118710286232465629873531076614),(1639,8744765612167649624208),(1640,9298086833846011830353),(1641,7600761199081552486428),(1642,8744810635517526139046),(1643,1058471821681836238),(1644,129207985979598),(1645,16175112368),(1646,103916131229846),(1647,12282093703),(1648,100616455315603),(1649,13356005721448725102634),(1650,869281595943796752),(1651,134155587002586),(1652,8707921672960638042284),(1653,1062978717159399598),(1654,7158160955549053763722),(1655,15570804917),(1656,8265069165717538734161),(1657,12282405030),(1658,12282380463),(1659,12282405039),(1660,9298240006267967209642),(1661,37783101309056312416796689),(1662,12765628834200420999194),(1663,13355924648408021327914),(1664,8043492070650799120522),(1665,70729281732942006387622062),(1666,132504104698025),(1667,1139543211641372845),(1668,12550856873),(1669,1067456478330634413),(1670,124806650757288),(1671,8412557571359201657000),(1672,564559297457987292910505246854),(1673,106115422871725),(1674,1558357077675171866),(1675,106115489980585),(1676,1085463728873414798),(1677,68915671624569631903293594),(1678,68915893003520062491336849),(1679,103366643867818),(1680,8412557571358731739271),(1681,12550856839),(1682,8412557571358731853959),(1684,102816283967549),(1685,107212988104734),(1686,16980353237),(1687,824254950485901447),(1688,100617260589203),(1689,1657454962584387632),(1690,8670987630975357599883),(1691,9298240006267967250602),(1692,5829819707764255350814),(1693,1026923531660001430),(1694,15200680128819680116784),(1695,1017926777765699718),(1696,977367990692626566),(1697,37886912850445585955803327298834415750),(1698,70729023428980979902259366),(1699,66195846802871445708161179),(1700,10604068894),(1701,193529616539740),(1702,193525388681308),(1703,1139513522210095258),(1704,120409946644614),(1705,810742502202212376),(1706,1288077326948753422),(1707,626470506219332370287616721040),(1708,8265123242997524987979),(1709,554655777254357686957192069255),(1710,981870484633411611),(1711,10552519480646496935950),(1712,1085491767225467048),(1713,139100301918376),(1714,1008905284121591904),(1715,711654509138894875),(1716,6862891406993494630427),(1717,837756402310529047),(1718,32342123247851515010080785),(1719,10551947470166701629457),(1720,1085495067438088337),(1721,34155733486838173420216342),(1722,12322780866295170981919),(1723,3367548648892260790728930442054176270729756678),(1725,1441214007528095791),(1726,1441187618913443865),(1727,16376062099),(1728,1135039063398908045),(1729,2914801762269296582678),(1730,1288072927291629590),(1731,123155436535838),(1732,2398328957001978265617),(1733,1008926719497134103),(1734,9002857852875968266268),(1735,958553),(1736,14021110831814080692284),(1737,1876184),(1739,134154512982199),(1740,7158160956099883483295),(1741,130304410247341),(1742,1288055334031802385),(1744,711616023278788623),(1745,100616455266439),(1746,106113543094288),(1747,810745251450986582),(1749,123315045737123898500644930),(1750,1085492869623062722),(1751,50180385215554181418736295569766285346),(1752,6752319075129434103894),(1753,6899789433930282745942),(1754,157240296464410),(1757,106112603570204),(1759,106112603570206),(1760,702630267856855126),(1761,7707793551371443539972945437532246),(1762,981871585957208091),(1763,1288072927291629594),(1764,10552249226187290042394),(1765,70729798237268071574225031),(1768,1999089),(1769,16376406169),(1770,15772016809),(1772,702608824829468699),(1773,9298244509318241452203),(1774,13892272214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9360b8824d0f79 0x30d2185c3770819 0xc2a1a8c3ef07fa 0x251c54b43539006) (w 0x32d42c287050c1a 0x10a424985ab0782 0xd4c3158c7309e2 0x226c4cb85f10aaa)) (q (w 0xfce44e85f910d6 0xd4c65a85ab18e5 0x2c2a1a9c5f90aaa 0xff61db83bb0fee) (w 0x1614206c9790c55 0x1c2c16e8ca706ee 0xd4c2f683fd01be 0xb04196869b13ea))) (q (q (w 0x17e4230886b1136 0x104071889d043e 0xfcc01c880d107e 0x10444b825301c6) (w 0xff641f8039101a 0x106604480830c6d 0xa343a881c71b7e 0x9cc13682890526)) (q (w 0x227c3f3889910d2 0x37c16e44bf88c2 0x17244cb85ed03aa 0x1a3444e842906a6) (w 0x20fc07185f918e6 0xff41a28039101a 0xd4e129804108c2 0x6443de81a301e1)))) (q (q (q (w 0x93413782930ea2 0x16be16083f2849b 0xb7417480bd097d 0x75434883f3061e) (w 0x31cc34684290b92 0x225c2d78333049a 0x38c44e821f0c86 0x209c1a9870712e6)) (q (w 0xd140208461113e 0xe4406825307fa 0x4b431b424d907e 0x19b435083610262) (w 0x6243de412d838e 0xd3c3cd8d8d027a 0x9340f081df025a 0x190c12185af0666))) (q (q (w 0x10a4383821f0b92 0x31cc3468353113a 0x21a423080e30bf2 0x209c41f87e71132) (w 0x10430b8039101a 0xd141298389112e 0x16d42f0412d87fa 0x78607887bc8263)) (q (w 0x2252126c4630bc5 0x1e6a129c13d0a56 0xd141a5868d0a3a 0x209c18480e4861f) (w 0x25fc3bb40e5861e 0x2154413831d0613 0x1a946be8308869f 0xc3c072832f11da))))) (q (q (q (q (w 0x1ef442a882704a6 0x10401c880d107e 0x18f424640e5825a 0x209c1c686a501c6) (w 0x10441f830f069e 0x215409680e5098a 0xc2a01cc039101a 0x132c28c868d0b0e)) (q (w 0x21ac44d8673194e 0xe601c812d0082 0x31f2020c90f04dd 0x2eda072c4f5027a) (w 0x94e0b981770116 0x314a184c1851b81 0x25a4072430b8ab2 0x1a9435388ed027a))) (q (q (w 0x2ee420889dc81cb 0x14fc2a0861f0c42 0x1bc439a8ac309b6 0x2dc414280450dc2) (w 0x225427a813d01ca 0x22841a688690a62 0x2992022c897107e 0x271c4a3861d181e)) (q (w 0x1a9c35486ab12f6 0xab42f0434f88a6 0x112422a85ab0ea2 0x2a4c2a08621113e) (w 0x1aac4a386a712f6 0x16942248b2a86a7 0x16e411685e104fe 0x31b45ca43618542)))) (q (q (q (w 0xa9c15687e90ea2 0x1fa416f83aa871b 0x178c2d5858b0c3a 0x21a4224844f0bc2) (w 0x18542c587e887e7 0xfcc2a184b1172a 0x1a944cd8361071a 0x1aac4a386a712f6)) (q (w 0xd861a984fd0a02 0x9fc2d2807506a1 0x8b43328c8c87e7 0xff6435892507e6) (w 0x17641ec83ad0ce1 0x16ac25883fd050a 0x227c229834f0a86 0xbfc44c886906c2))) (q (q (w 0x1aa44e386a51336 0x13f428086ab128e 0xa841c6436186a6 0x3bc0cb8776871b) (w 0x36ac3a88253176e 0x2264434844f08aa 0x94e282879b0fce 0x17a403f8ac10625)) (q (w 0x107423484ef0ea2 0x18741e085ab0bc2 0x18542fa85fb0b12 0x94c2a184b10c22) (w 0x226c1c682c50246 0x23b432e803910d6 0x251c353897b0d4a 0x20fc1a984f10d56)))))) (q (q (q (q (q (w 0x227c2d6834e84a7 0x94e1b0889d04a6 0x20fc450834d071e 0x11444288970072) (w 0x94e1298038858b 0xa141b0c5cf017d 0x114442825316e2 0x20fc44b88a1069a)) (q (w 0x19bc36b84c0871b 0x24940f98c8c87b3 0x18542bd82ed0b56 0x1f9c44c85430962) (w 0xa14162803910d6 0x22841a6825316e2 0xe3444f8453107e 0xff60228885112e))) (q (q (w 0xfcc646822d1b61 0x18721f9c86b124a 0x16ac532841196a6 0x266c4e3897b07e6) (w 0xff437386eb0dd2 0x22141298b71050a 0x225c450834d008a 0xe3467b889f107e)) (q (w 0x17d449f43f38072 0x15ec30a860f0962 0xfcc44e85ad05da 0x2dc41c6889f08a6) (w 0x221429b82c504a6 0xd343f38899008a 0x225c3de883f1142 0x95412f85a4808b)))) (q (q (q (w 0x32cc35e859684a7 0x1a9437e821f0b5a 0xb161a682910722 0x225407283d116e1) (w 0x20fc450834d0a62 0x11440688970f7a 0x121c067868a81cb 0x25ec19784db0c3e)) (q (w 0x246432f895b133e 0x2d8a067c4f5027a 0xbb62f085e30b8a 0xbb41c6c469195d) (w 0x8c5db860887e7 0x1974471817504e2 0xa141c8893b0d4a 0x221404787e710d2))) (q (q (w 0x1ef4022880d01ca 0xe417f88a1069a 0x2fb418a43fd907e 0x1a9407588e3083b) (w 0xd82231c3911276 0xd442d2436187fa 0x85c44e899b0b56 0x276c48586a5069e)) (q (w 0x227c14884530722 0x23c067889506c2 0x11440680e5110a 0xd3444b82ff0f7a) (w 0x11601c883f1142 0x16cc067c21f0659 0x122c1d581c505ce 0x25ec310861f082a))))) (q (q (q (q (w 0x1a9435383d511da 0xd341c8894b164e 0x13d45c840e589ea 0x228444b8533112a) (w 0x1fa20e2c045107e 0x1d441a7c2b90566 0xd4614289db0102 0xcc419680cb1621)) (q (w 0xff629a888486c3 0x8ac3f4435386a6 0x33b404f81e504fe 0xa6c67b8ae91b32) (w 0x21ac1a98b71050a 0x71444f883f069a 0x114299889509ea 0x27e45088970072))) (q (q (w 0xa444a5845307f9 0x14cc44a809f101a 0x1144508897107e 0x26ca022c1c5113e) (w 0x322a04fc075042e 0x7165fc831100b2 0x11442a435383e6 0x27e04f8330808b)) (q (w 0xcba1fec13d1232 0x23b446c84159606 0x4f41c886a50cba 0x122e58c8c8e88d3) (w 0x227c64f89ab16e9 0x21ac1a98038891b 0x1b3a246c045091a 0x19cc653868d07ce)))) (q (q (q (w 0x15ec4078750897f 0x19cc6538da70962 0x12341a9828519ee 0x225c01c886b101a) (w 0x2adc26e448d808a 0x1a9447686d90662 0x28943cd834b0722 0x226c4bc86cf112a)) (q (w 0x1762260c4f110d6 0xfc44a744c588a6 0xf3c01d82148a33 0x178c6b88577147a) (w 0x169201dc58303da 0xd4410b861511f2 0x21ac22f8885068a 0xf9464743519136))) (q (q (w 0x31a440d860306a2 0x21ac44d85b5125e 0x18221a8c57f16ea 0xcb400f80cb0c72) (w 0x23b4659826d0662 0xe444ed86a511c6 0xec3f4401f843e 0xa3c65087510b86)) (q (w 0x1f9c434801f050a 0x15fc5ba82ff107e 0x1e6a01dc89d0072 0xea065c34b0552) (w 0xee41f83510602 0x254c2e984f10e39 0x19cc65384b10af6 0xaa61c886a9138e))))))) (q (q (q (q (q (q (w 0x227c1488897068a 0x11424688550076 0xd462588aa48603 0x18142788d4d0fd1) (w 0x13422c4c6290c5a 0x180c5b581ed1842 0x2dd430786150fd2 0x16ac2dd85d30af6)) (q (w 0x251c22988850b12 0x1aa43558225138e 0x162644b886b1136 0x2a942d7c3df0aed) (w 0x13043f4858503da 0xe4314862d0c0a 0x16bc26845b3907e 0x1fa43018b6b03da))) (q (q (w 0x226c5ba860f0c2a 0x1b3c4f045af90d6 0x16ec2d785850782 0xe441a5879b0b66) (w 0x20fc435889b0b12 0x2a3c4a945898072 0x16922d7c5850522 0x9b410b832b1a2a)) (q (w 0x1b9c0ee89730db2 0xf7c29f85770de2 0x144c44a86150962 0x16142d7834b0f36) (w 0x16f431684f10982 0x225c41f83010b12 0x11401d889f0522 0x7a180c48d10aa)))) (q (q (q (w 0xbfc3f38869068a 0x20fc44e82910072 0x1f9c434801e8657 0x20fc44e829105fe) (w 0x227c19580cb0072 0x1234180883f0076 0x185200fc04510aa 0xd4a01dc585099e)) (q (w 0xc065b880cb850a 0x14ac3de83fd1129 0xcae01c883f0a5e 0xff6297852b1b89) (w 0x1a9432e88ed0655 0xd3400f886b0602 0xe442a883f1142 0x123604789188657))) (q (q (w 0x226c2bf8b6d0c29 0x2212260c01f10d6 0x14bc29683fd1b92 0xa445b886a50cba) (w 0x215441f84c1113e 0xcac40688a1003e 0x130627d8c7c8657 0x1974476809f02e9)) (q (w 0xc0204fc039107e 0xe4435809f0d4a 0x28e2180c83f069a 0xc04406821f011e) (w 0x14b41fe87bd110a 0x22841a6801f0a5e 0xcac44e8855107e 0xcae16c8b9e8603))))) (q (q (q (q (w 0x27ea065c0cb0721 0x1a94065458987e2 0x215401c886b013e 0x7c29787bd07fa) (w 0x180c5b1409f907e 0x170426586110c2a 0x27a065c86b1136 0xc0442a883f061e)) (q (w 0x151c4a1409f803e 0x1a622d7c62712ca 0x226c2d7860308d6 0xc3c1c845af90d6) (w 0x21542d7889f0522 0x23c0ba865d0d4a 0x14bc3de852d110a 0xc0441f801f07fa))) (q (q (w 0x286a187c09f101a 0xa442dd85d30996 0x32c2c4889f113a 0x27f44e3830f0b56) (w 0x23c0ba865f0cc6 0x2254442809f101a 0x14ac29683fd0f7a 0x20fc435889b0a5e)) (q (w 0x7e180801f10aa 0x5dc0ee80eb0629 0x13d45178d6e813f 0xc0638985de8197) (w 0x106c021825100d1 0xcc431080ed01de 0x190c4bd8a5b02ca 0x1bc437488ff0cb6)))) (q (q (q (w 0x9ba021c12906aa 0xa3c4a940698102 0xdac1b78bbe81df 0xe444f3826e861f) (w 0xff637888dd12e6 0x85c135c1dd04d5 0x48c0758341062a 0xe440ba8177068a)) (q (w 0x106e46e897311fe 0x16be00681f10389 0x15da2d9c2351681 0xc5a2ddc4390786) (w 0x540058011037a 0x5b218bcd0f03b6 0x17161b78d1b04b2 0xe1a2e4c5311049))) (q (q (w 0x17fe19f834304ae 0x23ca1d5c4590755 0x194c0a04417882e 0x243c1394141800a) (w 0x3ac10b860982ee 0xc44189834303ba 0x189612d83408c1b 0x1f449a463d84c2)) (q (w 0x3ac0ee828f0cb3 0x270c18983111316 0xdac1b78d6503c6 0x5d2337c343067e) (w 0x11542e4469191a6 0x36422e4c7451052 0x1974373865f12f6 0x308c29887528d43)))))) (q (q (q (q (q (w 0x162c2f146af80fa 0x1fc298888e8d7b 0x8411b875b1152 0x2e9c35d46d78d5e) (w 0x1bde25b84b31b56 0x298429f84ab1509 0x128c2538af68e27 0x1d0627a871d8e26)) (q (w 0x1d9e091814d1852 0x2a9414d84b112a5 0xdbc4a88bbf1066 0x2d9450c480d868a) (w 0x20cc118845d0586 0x1854552857f177e 0x7bc2bb481b89ea 0x2efc3e98587079a))) (q (q (w 0x4740b6825900a6 0xb6c40683411036 0x13d40cb874505a2 0xcfc1b5880c823b) (w 0x14dc61484f5023a 0x4760cb8745030a 0x23fc4cd8d550871 0x26b2406c6f10dce)) (q (w 0x20342a184a7094a 0x1724412807f1037 0x181c3a284d30a62 0x1ec43b3811d0b93) (w 0x25d40c281970c0e 0x2b7c0e18a34823b 0xb5c1898311020e 0x27e2479c9c30292)))) (q (q (q (w 0x14c0b648f98142 0x30f2487c34100a7 0x41c30a820f0022 0xc441b5836f0236) (w 0xb5c1a1833f0626 0x4744e189c111e6 0x23ce69186b6823b 0x1082491c07d1275)) (q (w 0x1a840b949258ab2 0x1e3c389835f094e 0xc02496c6071852 0x80420b492f8b16) (w 0xe3c0b2824305d6 0xd141c381630722 0x12c44d1861485d7 0x231a20bc53f1526))) (q (q (w 0x2c041f980210522 0xd141c3839104ba 0x18ec37b4387867a 0x1a8430d835d0ac2) (w 0x18442fa865f12f6 0x1974373853f0962 0x21404581408def 0x20a4095892c810b)) (q (w 0xc920a0c78f0a0a 0xe445dc8201052e 0x1ba446e897b148a 0x25444198a930de2) (w 0x20b40a08531104a 0x1e3c1af85050fa2 0x17a42f5812e8283 0x43c3038140925b))))) (q (q (q (q (w 0x12c4536493f823a 0x258630786150bea 0x25a63c385330f39 0x20ca4bfcc5f0a0a) (w 0x15ec2d8898d8afe 0x271c3a2835f12c2 0x1d1422a85410dd6 0x1ec429a818d104a)) (q (w 0x24fc4bf86070f1e 0x974650493f823a 0x24fc4ba49ad84c2 0x274e1a28d1e927f) (w 0x5cc4eac0eb120d 0x1744e989d78d42 0x48c29889c902b2 0x270c69186c093a7))) (q (q (w 0x141409189d68d83 0x14dc0ab86c106be 0x1cba360c9c313a6 0x843e48c7d0522) (w 0x1744d9895105ae 0x14c404d87bf02b2 0x26e3c3835f0246 0x26c29b815711e5)) (q (w 0x5ec0d786c112fe 0x46c5ca409b9386 0xb5c360c5ff0626 0x23ce08d86108e5f) (w 0x258a04dc09b0e5d 0xc4c19e810700ba 0x12dc17549d39386 0x27242a0853f0906)))) (q (q (q (w 0x195c35286e7070e 0x197452a801302ae 0x5cc30889630cbe 0x3ac08d81070672) (w 0x270c4e0831313a6 0x1ea43fe88bf1102 0x5ec3e581af0246 0x24fc39782d70136)) (q (w 0x4764b6809b823a 0x52464a85c5188d 0x185430887db041e 0xc4408d8119020e) (w 0xb5c4e1885d0626 0x46604d811d035e 0x614175c17b0e5d 0x1a8208cc11d0232))) (q (q (w 0x1f6c0b9805d1a52 0x1b0407581070246 0x1ed44e182d70626 0x65c3c98505031a) (w 0x26c08e811910c6 0x46605282828137 0x264208ec28f1245 0x41c3f843878136)) (q (w 0x270c33783130292 0x21640c287c105ae 0x6ba241c3870136 0x1d541c3848305d6) (w 0x272430f42eb8136 0x197c2fa815712f6 0x48c0b986110fe2 0x1b04075811b020e)))))))) (q (q (q (q (q (q (q (w 0x1f044e182d70626 0x65c3cf835f031a 0x26c17588b710b2 0x128c5a5409b870e) (w 0x4ac5f587130cbe 0x181c614878f145a 0xbae2e489c912ea 0xe1e1a0839504fd)) (q (w 0x4ac39383510e25 0x181c614878f05a2 0xbac68989c11392 0x68c2e481990346) (w 0x120e2f3857285d7 0xbac65245c59ba2 0x17f45df42eb831e 0x12c432bc611154a))) (q (q (w 0x30a43c7812b0e26 0xbac4c189c90c0e 0xbae0d185c90332 0x3292337c2b7125d) (w 0x1d72175c18f05d6 0x1cbe62e874f08a6 0x1b5c09183870041 0x2eac55080751846)) (q (w 0x2bcc12a8a22870f 0x248e64a80108daf 0x6f419f836303b5 0x1844107892302b2) (w 0x260c08d81070c2a 0x63c0cc83130622 0x1992497c9c11386 0xc444c1893f8236)))) (q (q (q (w 0x26c17582d70626 0x275e0958a3093a7 0x26422e2c57f0b89 0x83c49149dd93a6) (w 0x262a491c6150c22 0x248c3f8498b8c1a 0xc444c1811b020e 0x27744e182d70626)) (q (w 0x26e04d89d31162 0x198c3758a4f02ed 0x248e147826f0d06 0x8a401089d380fa) (w 0x85c4e949dd842e 0x279e2c3857693a7 0x1f4c29b81f5079a 0x8411a86070b92))) (q (q (w 0xb4416d872713a6 0x169c27889dd1382 0x5ac0b4834112da 0x207a3e9c09b035e) (w 0x65c08786070282 0x1f4e65289750fa6 0x25b60c285330a4d 0x274e0b58169067d)) (q (w 0x13942ff84e10df1 0x1f4c4eec9d30a4e 0xb5c3e9c09b12da 0x149c27286c093e7) (w 0x1f4c04d89f313a6 0x1f4c16b82ea8fa7 0xc4c49f831093e7 0x149c27286d713e6))))) (q (q (q (q (w 0x26c3e9819905d6 0x181c16b882a85d7 0x26c4ee82eb0fa7 0x270c0f1898a927f) (w 0xd8c1b28d651322 0x1fc3e98343067e 0x1d5429884e51112 0x24fc0cc81a30a4e)) (q (w 0x26c4b682eb0f82 0x17ec24e86108137 0x9640b680d101ce 0x10b42d040d183aa) (w 0x5b411f8a7b00e6 0x17ec2f380e7121e 0xbae16d82d10682 0x13440b683b500e5))) (q (q (w 0x1854307849b01ce 0x200a039c2351886 0xb6c393807305d6 0x3441a089c105a2) (w 0xebc5b440738682 0x2a9430584d101cf 0x20ca175c5e70bf6 0x281440785278c0e)) (q (w 0x183c258857b0b16 0x14d417580210c22 0x5fc4e0872713f2 0xdbc19a85a70362) (w 0x5ec0bf807306d6 0x221a039c09b0362 0x14fc2a184f508aa 0x23744e8896e85d7)))) (q (q (q (w 0xbae01082eb0de2 0x12e43e9c6070ed5 0xbae2d382eb121f 0x183c24c83e709a1) (w 0x20428c44998c22 0x2094418828f08aa 0x1466303896f1852 0x169e1148c430e4d)) (q (w 0x1d243a2831d0e71 0x25d401082eb0a32 0x13442d086150b4e 0x179c1da8429083e) (w 0x126424f82f70a46 0x1cc0b58341042e 0x14cc29a817f1382 0x1ce04d81b102f6))) (q (q (w 0xd0430387670f61 0x14666e888aa85d7 0x126c2f3880109a1 0x1c9c2c386150c1e) (w 0xbac19d80d105a2 0x1cc0c389c10136 0x162c15c85e28677 0x12e44a945a788ca)) (q (w 0x1dac419829109ea 0x169c303896f1852 0xd141b5836f0e4e 0x111a2f1c5311382) (w 0x8bc0e58097079a 0x24c21547678e4e 0x73c1098211047e 0x13442d086150ece)))))) (q (q (q (q (q (w 0xec42148425083e 0x148c16d85e7076a 0xbac24c849f05ee 0x844ba85e30676) (w 0x270403981870136 0xa7c13f40938a62 0x247a175c2290427 0x183c24d84d1075e)) (q (w 0xa9462181e70c2a 0x79e17589c10e4e 0x79a19dc5b305a2 0xdac19a872711f2) (w 0x24c04e82eb0676 0x24e4e080730136 0x2d5a05dc3e50175 0x181c5f0800d0dde))) (q (q (w 0x1264288850d0bce 0x27040e7822f01a2 0x34629b814d0682 0x126c26885e701cd) (w 0x24c073c6150c1e 0x34439385870136 0x26c03981870126 0x230a068c2d11382)) (q (w 0x39a0f3c88f17ae 0xdac1b787270b0e 0x24c4e0809b01a2 0xbdc24c816c81a3) (w 0x161c61d40e785ea 0x2c4059822901ce 0x270404d833b0682 0x2c60c38537029a)))) (q (q (q (w 0xcd439382a51785 0x2704058836b06de 0xcec04a81c08163 0x24413f40e78b66) (w 0x1c9c13c82a50392 0xebc073836f066a 0xbdc24d84d105b6 0x34405886150c1e)) (q (w 0x1cc04d89c10126 0x3c407a876280e7 0xbac6ea8c3a8127 0xa4450380211062) (w 0x1ba4142883312f6 0xd7c29f8b5d12a2 0x20d43c782d10972 0x181c4b7882f0ed6))) (q (q (w 0x14cc4e4817f0366 0x1ce039809b035a 0x3612058c321038d 0xb5c03940d181e6) (w 0xa940f2828080e7 0x3d62bf827c81cf 0x6ce0ed801107b5 0x5a61b981690d19)) (q (w 0x1c2a13cc6970135 0x1514639427d8bf2 0x13c434642db8d1a 0x2eac32e86e70a7e) (w 0xdcc0cb874900fa 0x1fcc27b8a2e85eb 0x207c42b82f50f26 0x13c449142f58f6a))))) (q (q (q (q (w 0x1a343a28a2d042e 0xdcc0cb81690682 0x4ac38943358042 0x1ec419a878f09ee) (w 0x9e417a86071852 0x26c29a80210a62 0xe9457d42799322 0xb5c13c42f58b42)) (q (w 0x96c10781da866b 0x2ddc31681bf0c2a 0x274c19e89850236 0xcd418983110f9e) (w 0x9e44e1809b06e6 0xebe2e185e08677 0x421d8c12b0e39 0x76a1edc98506e2))) (q (q (w 0x6f41a18b330462 0x185410783db02b2 0xc443e7811b1032 0x270c19d83350626) (w 0x14d429882791382 0xdb46b242798136 0xc14138433586e2 0x1bc446e897313a2)) (q (w 0xcee03e828f0586 0x179c2e2820b16ad 0x227c05f89ab1ba2 0x228401088270676) (w 0xc1c4e840bf85ae 0x238c32086a502ee 0xd0410b826f0d0a 0x1f4147882702d2)))) (q (q (q (w 0x14444f416986e6 0x1b3c31685ab05f2 0xb2420d87170076 0x1f405f837302d2) (w 0x840cb8751051e 0x2e62028c86b1136 0x5cc1838a871b1e 0x4ac44b84f70d42)) (q (w 0x209a05fc79b06be 0x1ef445080bf05ae 0x14d4298889510aa 0xb6c1b887e882d3) (w 0x19cc65384c70b0e 0x174a17cc53105a2 0xbe40b444258c7e 0x1ef4298889500a2))) (q (q (w 0x9e444b88550a6a 0x15dc341826a80a3 0x6fc0ba83cd0cc6 0x26140918145042e) (w 0x25441a2833f067a 0x1f419d889f1356 0x21ac0cb8751051e 0x225427a85350f7a)) (q (w 0x215444b80bf0a62 0x14d43de8531112a 0x5cc09186c0817f 0xd143f486a106de) (w 0x18544c2802f041e 0x3ac08d89450c22 0x270c18983110f9e 0x228427a80bf104e))))))) (q (q (q (q (q (q (w 0x14c444a886b0042 0x9e444b85350f7a 0x1f7c5e540bf80a2 0x38c2fc86730be2) (w 0x83c1ed41698a62 0x46c4a288190c2a 0x270c18983110f9e 0x226c02880bf02d2)) (q (w 0x16d43ad405184f2 0x78c00540bf8eba 0x9ae1b88d0a82d3 0x1a3213cc4f713ad) (w 0xcee28982f986e6 0xd1434643db835e 0x23744bc83910857 0x174c54f871710ce))) (q (q (w 0x19cc2bd84b1099e 0x17e42d585690c1e 0x290c27283408a1b 0x1432288c37104b6) (w 0x162c293850d8522 0xb4428887270c1e 0x26c01085690bf2 0xea45b545238a6e)) (q (w 0x19cc4dd85278bda 0x17e455a84e10a1e 0x14404d85370a46 0x353c2448d0c8a47) (w 0x17e44cb85f109d6 0x1e2c19e454584d6 0x26c2a285368bc7 0xcfa2a2c52300a2)))) (q (q (q (w 0x2ad231fc62d09ca 0x177a035c5f900d6 0x2244360c58b0572 0x151403546ef97d2) (w 0x14404d85370a46 0x1892035c99112de 0x1224393452386e2 0x1516291856905a2)) (q (w 0x3ba312c37118e5 0x1d145df8aa50962 0xd14278896f0c0e 0x3be6518c73156a) (w 0x13c410b89870a81 0x3ba389c62d0682 0x3be01085450c4a 0x271c1c885d710c1))) (q (q (w 0x150c37886eb11ba 0x183c2c5872f140a 0x188c0d986110962 0xd1401085690b56) (w 0x28141c889808a8b 0x162c46e89c70e5e 0x183c37886eb0af6 0x343427884b10a7e)) (q (w 0x17e44cb8ab50ce6 0xd141b885450042 0x3bc19f8d4f0686 0x6340bd809b00a2) (w 0xbb2035c99100d6 0x2b3412a86030916 0x3be1b885230682 0x1b02176c3711a0d))))) (q (q (q (q (w 0x1394176448b852a 0x133c4bc40ef81de 0x198a2a2cb771032 0x894486476795b2) (w 0x178a3c5c29108a6 0x122c07785b51a1e 0x2704433850d1122 0xa4454c47df8042)) (q (w 0x1fcc0b486b88fe7 0x5d45bb8663138e 0x270409184e502ae 0x1c5a0b4c08f1386) (w 0x23c14887f30836 0x16ac0b486b08837 0x1fce12d8d1e82d3 0x1fcc0b4850d0f91))) (q (q (w 0x170c16b85e282d3 0x843ef81690b6a 0xc54107831682d3 0x188c308860f0236) (w 0x27040b4837106da 0x41c1178bf282d3 0xf42c681211a1e 0x27045b583c10c2a)) (q (w 0x48620085a4807b 0x328c37782910551 0x176454885428553 0x1aa435589c7128e) (w 0xc5e14884530722 0x55c19b87cf0d71 0x143616b860c866f 0x270c3e4808f066e)))) (q (q (q (w 0x16360de8310866f 0x76c377c00b0022 0xc5c19b86c11a1e 0x31cc1a283710552) (w 0x270c4e081691946 0x270469041698042 0xcde16b89848553 0x270c3f982a90fb6)) (q (w 0x15ec54f88608d83 0x1844307848b0962 0xdc41b68623188e 0x21444e085ab0d82) (w 0x1f6c0ab850c8d83 0x1b0463983710552 0x5a43da8853186e 0x2ea0b4c0211386))) (q (q (w 0x2c2c3f8861519be 0x97c272815716d6 0x16f42e182630b8e 0x21cc4e189c10a46) (w 0xaa419b87f08177 0x3a401e42a99386 0x1394287849f0682 0x2ec31686290c7e)) (q (w 0x21cc4e182a903aa 0x22d41488462807b 0xf41a283350916 0x1f0442c8889011e) (w 0x6bc4e0816910e6 0x8429b806b0676 0x241a01ec0510136 0xf6035803d02fa)))))) (q (q (q (q (q (w 0xef41df852512d5 0x2ee047860c80d7 0x2a4a074c14d0a6d 0x5ca0b4c4530f9a) (w 0x179c2d442a9860e 0x127e3508174877f 0x143646384f51155 0x148e3af84f50ea5)) (q (w 0xd7c22a828f1299 0x22843a8879b1392 0x14cc44b8855110a 0xa440b445bd835e) (w 0x18fe33386f08c1b 0x9c2333ccb70f95 0x1b0635288e3061a 0x1f363d3835f118d))) (q (q (w 0x1f7e3d3812b1155 0x1fce54989491219 0x23fc4e885d104e1 0x174614788dd12e6) (w 0x103c27e83d307b1 0x10dc21c85410a86 0x11542e886cd0de2 0x209c45087bd0ea2)) (q (w 0x21a444c8855110a 0x614611803d021e 0xf444b802100a2 0xf661af894c87a7) (w 0xf402883d30b79 0x18344d543d38042 0x13f628286150af6 0x13f425883d116b9)))) (q (q (q (w 0x22143cd83d19142 0xf4c0cb889710aa 0xf4e010803d00a2 0x15021edc3db0a6d) (w 0x1e6c44a84f707fa 0xf6c0c2853302f6 0x1d4422a8081051e 0xf40288855110a)) (q (w 0x35921edc3d30042 0x21cc45882950b86 0xf41ed8896852b 0x122c07787e887b7) (w 0x3be44d886b0a8a 0x3ec18189731aed 0x15046b986f101ee 0x16ac3b340fb88a6))) (q (q (w 0x13c40b0862d02ea 0xc6418d839101f6 0x114c047878b044a 0xf0c58440fb8522) (w 0x9c421c85d903ba 0x1aa4471899b138e 0x3ec1a283910d4a 0x3bc44f84530522)) (q (w 0x14dc3de879b011e 0x1f9c42a8885104e 0x6340cb88691132 0x13fc35d40fb912e) (w 0x3ec1ed43038a06 0xf4028802107a6 0xf4028888481f7 0x53416b80ba8633))))) (q (q (q (q (w 0x2ee0c285370f7a 0x6bc3cd830907b1 0x1d4422a828f0176 0x14444b88551142) (w 0xc6401080fb007a 0x61419d85368177 0x13dc0ee89888613 0x5f444a831b862a)) (q (w 0xc240d7879b0a66 0x1d4422a8081051e 0xc6405d889710aa 0x3ec01e80510042) (w 0x1e6c1e888548177 0x1c4a184c021032e 0xd142d5862d09ca 0x114c18b841b0522))) (q (q (w 0x23c18480ef113e 0x215444285370f7a 0xf40108051112e 0xf605d818d01f6) (w 0x1463788bef0629 0x47205dc8ff17d5 0x22b4077c34d01fe 0x3ee42088290ea6)) (q (w 0x231c45d887d01c9 0x210a072c84b140a 0x22dc415875501de 0xc2609e871c81df) (w 0x25d218cc6071039 0x3bc18c830909ea 0x14c401e802101f6 0x3ee2988c2881df)))) (q (q (q (w 0x38c1478d6d1061 0x3ec18c86070e8a 0x7c077801f0042 0xf400f8ca5007a) (w 0xd7c4a840ef8a6a 0x3ee42687911096 0xcee18c83091851 0x13dc1e8c6070f1d)) (q (w 0x14c418c8c290612 0x65c652801f1322 0xf400f853501de 0xf4e2e4853681df) (w 0x26421ecc5331949 0x7c0b785370b92 0x1e64033888687b7 0x1154147806687fb))) (q (q (w 0x209441487450f1e 0x8429b81850c0e 0x3bc1ed831907b2 0x7c4c8803d003e) (w 0x50441a43d9807a 0x230a0a0c6070f62 0x38c1edc87b00ee 0x122e65487c88837)) (q (w 0x87c20d44fd8522 0xe4414282910662 0x197c32e895b0d4a 0x23c1a5812902ea) (w 0x20bc41287b10f1e 0x43c0a083190c0e 0x26440c681970042 0xf400f80ef07b2))))))))) (q (q (q (q (q (q (q (q (w 0x235422f40ef92de 0x1bda0a0c603087a 0x5dc49a835903fe 0x1f4147811d1b12) (w 0x3ac0288a4e87b3 0x1f414784f507b2 0x131c5c2870a87b3 0x17e43398ca70236)) (q (w 0x21043d983d9109a 0x1f5400f85310a6a 0x150a1ecc7471072 0x146258811b00a2) (w 0x5f43c8831b1081 0x81a18dc1850a66 0x213408e817706b2 0x20342a18673094e))) (q (q (w 0x20418d87b300a2 0xa3c1ec883d08aa 0x3bc00f80210e8e 0xf442288390faa) (w 0x210463283b08637 0xec63c8801f0a62 0x150c29f844f0605 0xf6632089471716)) (q (w 0xd5c1ad81ff0649 0x1aac1c8839304e2 0xc5c07d435b8d0a 0x1e44426850506be) (w 0xd6c148884a81f7 0x1a5c2fc83d91ba2 0xec441e808f01f6 0x65c0c687910f66)))) (q (q (q (w 0x1f5441c88450636 0xf400f8021021e 0x2daa07dc0ef05fe 0x23144708b610746) (w 0x15fc0a085dc8637 0x1d743ad80bf1ba2 0x148c18440bf9382 0x5bc03e86af0283)) (q (w 0x5060a0875286b7 0x268c54685590635 0x81c462845d01ca 0x1ff445689191ada) (w 0xd341a38881117e 0xd6c0a0828f08c6 0x39629889c10042 0x280a0a0c42b08d1))) (q (q (w 0x13c40a0831b9952 0x5bc01086af0612 0x131c1d4870a86b7 0x270433985f9097e) (w 0xf6623183b1868a 0x256c199821f017d 0x2464189865f0582 0x2a343a9811b027a)) (q (w 0xf6450188cb051e 0x840d780e506b6 0x3ec077803d003e 0x296a05fc53102de) (w 0x39635082c11226 0x21b43ce88ad003a 0x26d418488a50fd6 0x105452d435b9392))))) (q (q (q (q (w 0xe44352865d11da 0x105609483d98696 0xa446008a4d1155 0x10542988021050a) (w 0x293220ac5310f3a 0xa1414887a708ca 0xc2427884f70282 0x2fc0cb835b082a)) (q (w 0xf400f80210a62 0x268a05fc0fb01de 0x5dc2bd84a7101e 0x334402882070c2a) (w 0x220445f87fd0ebe 0x308c231834d068e 0x333c650405182de 0xa14501803b149a))) (q (q (w 0x293c52d405180a2 0x1e6432e89470a0a 0x23c35286ab1126 0x5064da84630722) (w 0x1e6444885051721 0x141424f42079126 0x5bc3d388c7185a 0x1b9c3508416868f)) (q (w 0x29d443d435b8cba 0xec2bf8077043e 0x270417f87a106c2 0xec53a83da882b) (w 0x141419889a3043e 0xe3c1ad84150252 0x197c32e895b0d4a 0x150a1adc9b51382)))) (q (q (q (w 0x129c5268449101a 0x26d41a3835b02ee 0x23c1458287050a 0x65c0a08291040e) (w 0x118a028c02100a2 0x5060b78c230856 0x18ac521837f0e4d 0xc4c6ab858b0c16)) (q (w 0x280c546811b099e 0x6bc2898141050a 0x840b785371382 0x3bc07d80bf00a2) (w 0xf620a0c03d003e 0x81e0b787991856 0x17e4270850f0a4d 0x118c1a2868d0ce6))) (q (q (w 0x81e4e08207011e 0x23c448886700ed 0xd1e14882851382 0xb044618559132d) (w 0x256c198832f043e 0x30b41a581750cbe 0xf6a1adc16f0f4e 0x4a4198821f0192)) (q (w 0x256c352838f082a 0x3264e0865f0cba 0xd1c0108ca906b5 0x5040cb82070522) (w 0x5bc05f853700a2 0x3bc01e801f0042 0xb143e3405181f6 0x199c5c8820d0f92)))))) (q (q (q (q (q (w 0x14c43e187b70f96 0x15ec40740bf8a6a 0x5063398ca70962 0x14d439e82078916) (w 0x1e1c34b851a868f 0x2fc27e8347032e 0x2fe29885350f7e 0x17d42a0861f19a1)) (q (w 0x1aac308897b128e 0x254c1c884b10d4e 0x14dc0c289c9136a 0x276c10f8d48868f) (w 0xd6e3e58c23069a 0xd1e1ad8533068d 0x61429989c91721 0x280c147875f0e7a))) (q (q (w 0x2e443e44347868e 0x1eec3e58505062e 0x65c0c689b50f0e 0xe046834347868e) (w 0x1cf427e820686b7 0xd2c0a0873a840f 0x19c3d34141862e 0x1cbc1fe81411156)) (q (w 0x614299831b1952 0x14405f8347040e 0x122a033c02101f6 0x1e1c3dd834b062e) (w 0xd1c0338197031a 0x8407d8051017e 0xa4452688b480a3 0xd342348285180a)))) (q (q (q (w 0x19e29888a3116e 0x6bc14783b108d1 0x2fe451816f0eaa 0xa542e08b6b1031) (w 0x301414888b50bc2 0x1e7c1a58469050a 0x228c03380bf032e 0x3bc4e080210a62)) (q (w 0xf4028884310e6 0xe3c170832480cf 0x19744ad86a5065e 0x1e7c09481750cbe) (w 0xa3c1458755032e 0x43c1a68463050e 0x2fe3f788af05fe 0xa3c2318345097d))) (q (q (w 0x21cc4e08755035e 0x32445a40fb82de 0xa1414882870516 0xd2c094846302ea) (w 0x22dc07d81970f3e 0x19c444808f017e 0x14442180ef0042 0x278c1974067807a)) (q (w 0xa3c04080bf84e2 0xd2c09981dd0582 0x228c18a83130eaa 0x5f40c688890f3e) (w 0x1f0429a81850a66 0x84028884300ce 0x223a028c0ef007a 0x2a32033c8910262))))) (q (q (q (q (w 0x15e2064c3130236 0x7742ac8ba30882 0x217c1378271042e 0x198c341807d1236) (w 0x3ee29888571ade 0x217c60f8b6b1519 0xb041998217043e 0x256c07d8a050192)) (q (w 0x21743a48d6f0cbe 0x14c442b813d10a2 0x4c600e886281f7 0x1e4c0a0c4f70611) (w 0x14c442b80fb032e 0x1d2422a881a81f7 0x19cc098420790b2 0xc54188811b0582))) (q (q (w 0x1f6442d827103ba 0x5d43318683109e 0x1dc43041318252 0x214442e881b08a6) (w 0x65c3c98131050a 0x3ec4298c37040e 0x2164077801f0042 0x5bc01e8051106e)) (q (w 0x10e425480b680ef 0x1504373899b0db2 0x1d2427b84550102 0x634429879310ae) (w 0x1ed429a81850a66 0x216400f802100ee 0xf601e8051106e 0xcc2028c3f10eb5)))) (q (q (q (w 0x1aac34e839104d2 0xea41d1857080ef 0x14ec558861481df 0xb442f140fb8962) (w 0x19cc26382da8263 0x348c0e18702840f 0xd0214ac2d704d3 0xb6e1b8822f845e)) (q (w 0x168a18bc1491b65 0x1f9218dc63d0462 0x8ba192c15702aa 0x5400c422f86de) (w 0xbdc39340198016 0x2c645f885e0868f 0x30a43a088348763 0x34346b043d98c0e))) (q (q (w 0xf6409e881c87b7 0x2e0a1ecc6071852 0x1bba1fec3810a42 0x7042c644158e4e) (w 0xc220a3c14b028e 0x13c1fa414b89ea 0xc141838d8287eb 0x106e091863c882f)) (q (w 0xcf44c287cf037d 0xcb41028272887b 0x118e2ac8d3e840b 0x122e29885350f7d) (w 0x122c3dd8533110d 0x14329813e893f 0x166c6734005819a 0x70a066c6290c56))))))) (q (q (q (q (q (q (w 0xb4419f413f83ee 0x223c2d6889089fb 0x2c00a86b889ff 0x13d445445038022) (w 0x95c674451b918a 0x17f46e845218b46 0x112c22784768a4f 0x10d426c8087011a)) (q (w 0xacc3a440878876 0x23622484550bc2 0x183a29dc5fd0c1d 0x138c31645458bce) (w 0x2ae2271c5a10a42 0x170c046458d843e 0x6ca2cdc45310c2 0x26c44b45bd84aa))) (q (q (w 0x17460c7803c8b93 0x1b82306c12902e9 0x4ac43b40bb8176 0x54381465387e2) (w 0x23c30646ef8e4e 0x212444787c70f4a 0x1efc0478d5e8def 0x3432389c841110e)) (q (w 0xf23a0c37b06ee 0x1a3c5f5476788c2 0xf4c4b8468f89ee 0x1d721e9c1a3025a) (w 0x17441e9478b8bb2 0xddc63a43d3807a 0x1c9c2f147e583aa 0x4c4406c2b70562)))) (q (q (q (w 0x25f464e81318562 0x144463a487b86d2 0xda42fc8c73040e 0xf4c43d85118332) (w 0x34e43e4487b807a 0x23fc13881751163 0x1c9c38148cb92e6 0x23e629986ee91ab)) (q (w 0x241e17982fb0bdd 0x244e1ca857f189d 0x37442fe82b707b5 0xe5a1edc913072e) (w 0xf6c489c2b1135a 0x1c4a1edc03d10f6 0x15fc571471397d6 0x20f448d888e9247))) (q (q (w 0x212c10f88c2927f 0x1d7c485875c929b 0x28a24b6c7470eb6 0xee41de856708e2) (w 0x11c668688f8877b 0x23e66448af30fd1 0x1d4444e85050439 0xd14619889f0f36)) (q (w 0x2da210ec72f072e 0x183c43589758bce 0xaf42f182110c2a 0x240438b8a089303) (w 0x30cc44f87bd113a 0x260436b81231203 0x308c10e8285072a 0x68c0c7809b0e5e))))) (q (q (q (q (w 0x21ec1e983db0332 0x242a10ec021007a 0x22243aa8cf10102 0x87610e899287b7) (w 0xc5205dc0bb15ad 0x5420a487b820a 0x46c58e441583b6 0xddc4e084150ce6)) (q (w 0x260610e803d06f6 0x261e0e881d50579 0x31ca4c4c5f918e9 0x26264c4898b84be) (w 0xf43b38981072e 0x26ee565862c9303 0x1e9437b85050d41 0x98465049d1918a))) (q (q (w 0x32464482f3082a 0xf410e839719b6 0xd544e849d39302 0x274642488c50f4a) (w 0x3244ebc2f71ba1 0xac415b83bd082a 0xf410e81a313a6 0x23c3d949d39302)) (q (w 0x114c50449db907a 0xf24eecc2b185a 0x242c3e449e38346 0xc52485c7b30f96) (w 0x87c10249f38416 0x198c341865f12b6 0x20f440d883e840b 0x27e60758177040a)))) (q (q (q (w 0x212a323c21f0c8d 0x77432389fb9816 0x27e418983150582 0x2816611872f1162) (w 0x238c4268d3d1095 0xb040ee82710c8e 0x242c4fc8313062a 0x27e6611872f140a)) (q (w 0x246c49f8c251095 0x18544e386830af6 0x3ac08d81770cc6 0xe5c142890b12da) (w 0x274461189f9068a 0xf410e8199031e 0x26044e989e30e5e 0x57c3d4493f8042))) (q (q (w 0x1c34056817513ba 0x1a14471864d0c82 0x24fc18a81dd04e2 0xe5c142896d1216) (w 0x308c4e889f9068a 0x278c3978199031e 0x874010898113a6 0xb242f1415f807a)) (q (w 0x32744be82b1101a 0xd8c47c464d86d2 0x1052406c3970136 0xac415b8d0f1a06) (w 0x68c32683bd101a 0xef60af803d043a 0x2fcc0ab82db1a85 0x10f40c7897d020e)))))) (q (q (q (q (q (w 0x219a083c9c306d2 0x41c4358d2b1036 0x308c39789c30a6e 0x1f2216dc1a3031e) (w 0x5d427887bb1526 0x19044a3812315e2 0x343c34286d704be 0xc540ee820b04e2)) (q (w 0x63c61182db0626 0x32744be82850346 0xf410e802106d2 0x35ca16dc3bd02be) (w 0x1e6c442880d8a0a 0x23e6075889f1142 0x34ea45cc8b91a75 0x242e44f82930eb2))) (q (q (w 0x25ec44f8dc31141 0x22e448582710d02 0x1a7c47c831503ba 0x308c57983970136) (w 0x1ef2340c1990346 0x25fc3e548b991f2 0x251c091854102ea 0xaf434286d70c82)) (q (w 0xc540ee820b04e2 0x1a04142809b1172 0x63c0d1872f1846 0x57c0cc83bd05b6) (w 0x57e01e821d0042 0x1a0c1a28a151235 0x1f02102c663040a 0x6640c7879f0e12)))) (q (q (q (w 0x1d54040820505b7 0x19342e443bd8346 0xf401083bd1086 0xef4421464d9166) (w 0x87444488b3007a 0x17221dec15f0042 0x2bc2340c03d193a 0x359436b825f09ca)) (q (w 0x26c08383150416 0x261c32988a3112e 0x1f0434081a30eaa 0xef40cc818f0f3e) (w 0x2224459864d116a 0xf410e815f10e6 0x57e2b48520820f 0x6ca10ec559120d))) (q (q (w 0x34342908cf90ad2 0x193607f880c877b 0xec62dc83b11395 0x1e422dcc2931849) (w 0x8741c246818e26 0x9c414283970762 0xd54198832f0432 0x1fbc4578461116e)) (q (w 0x1e7c421882b10e2 0x15dc2bd85d48433 0x7741e185a50b56 0x9c44d483ef042e) (w 0x2324678887704de 0x271c3418219116a 0x4a432f866312b6 0x1e7c3aa87c105b6))))) (q (q (q (q (w 0x308c1e988891086 0x41c0cc81a3031e 0x19ba10cc03d0042 0xd8c3f4821d90d6) (w 0x336c579809b072e 0x31403143d3993a 0x5dc05681df0046 0x23fc327827102ea)) (q (w 0x11542a086f112e6 0x226444b82df0a0a 0x22143a887e710d2 0x1fa43cd88a1104e) (w 0xa14230809b0f7a 0xadc158818f1846 0x8640cc81a307a6 0x6ca031c03d0042))) (q (q (w 0x2b66868bd519ae 0x1e8a0efc6070fd1 0x6cc3f488bd0c9a 0x34346b287ff19f2) (w 0xd9434f8be717d2 0x17a1e9c36906c6 0x2d1c118825309da 0xf4c1cb81a3057a)) (q (w 0x840838199031e 0xf4e0318219007a 0x14da2d2c1990079 0x133c53a45d58ba2) (w 0x852326c2110c2a 0x1854138811f03ba 0x5a4378857b12e6 0x1d4428282930a82)))) (q (q (q (w 0x227c3cd88a1110a 0x1cbc611864d0136 0x2a4a08fc1a30332 0xda408f464d8a0a) (w 0x18c01081071326 0xf41e985d10432 0x13b41df862a8c9f 0xefe59b833d09ca)) (q (w 0xe5c1088ca7023d 0x18c1e985d10c9e 0xf408380210432 0xefc596866280c7) (w 0x1f0444b809b070e 0x14dc26980631056 0x308c3278397050a 0x8410c85d10346))) (q (q (w 0x18e083858f007a 0x47e66d83b10829 0x974686815f0e4d 0x68c06482f3023e) (w 0x32601e810700c6 0x105208fc9350419 0xddc3a084e30ad2 0x23cc189415f86f6)) (q (w 0x2d3a10cc2fb05e6 0x1f2c3e48437133a 0xe1e0d1872f0f76 0xc443e781030379) (w 0x356c5f941038626 0x4a439d43b1862a 0xefe61682930e8e 0x256c21b832f1079)))))))) (q (q (q (q (q (w 0x5d4465865f0d9a 0x330421b43d39846 0x7741e98c2b077e 0xe1c08182c10762) (w 0x272c09083ef074a 0x8641de826104ae 0x66406483450e5e 0x57c01081a31846)) (q (w 0x41c031818f0a6e 0x15ec571415f807a 0x1a0c1e185d904e2 0x4a433189a9138e) (w 0x1e7c4648cf105b6 0x210c3e088b50eaa 0x664064815f1112 0xf40c781a31846))) (q (q (w 0x77408f40c98042 0xa14189831101d6 0x840d18c23072e 0x41c031818f0192) (w 0x4a4390411f807a 0x20fa0afc35502ee 0x275c39342199bb2 0xe5c158811f1382)) (q (w 0x224208fc03d0192 0x15042a1843701f6 0x1b2c0d18c230e5e 0xb6c3aa4387928e) (w 0x1c341c388891086 0x9c434288e30c82 0xe9408183b103ba 0x97c129812107de)))) (q (q (q (w 0x175408f82bd04aa 0xe5c0d182851846 0x840c780c90332 0x32601e8063020e) (w 0x76c1dc85671559 0xd8c1b284151a1a 0x1a546c186b68207 0x261407581dd064a)) (q (w 0xc4c18887cf067e 0x1fa44be809a823f 0x94a090c2c91a1e 0x47c0908b4709da) (w 0x40c1cb82850a6e 0x41c06489c3031e 0x722064c03d00c6 0xc42081c3a50802))) (q (q (w 0x78c231412183da 0x18e064810700c6 0x82c18a811b0c29 0xf644b840c98422) (w 0x14c40968535020f 0xddc3038bbe8237 0x41e096810706f6 0x1ecc3c38d6713d1)) (q (w 0x1f2c29a848b0f8e 0x14d408341c98a6a 0x4b401e89910a62 0x14d44b8410780c6) (w 0xb6e29883d883c7 0x6640318531040d 0x2642083c107007a 0x18c09681070236))))) (q (q (q (q (w 0x18a41fc88fa820f 0xaf412f82530c5a 0x46e29883970346 0x1d9c01e8511020d) (w 0x7543008c74825b 0xda40cc811a864b 0xf40318767025a 0x77c5f3411b820e)) (q (w 0x4c2096c36306ca 0x41c09683971382 0x11744804131807a 0x227c3a8812b00fa) (w 0xa143cd87bd112a 0x16941cb81a30136 0x14d4298812d0262 0x41c01e802100c6))) (q (q (w 0x15646b0412d8236 0x1f4347412d825a 0x1ef444a889f08ba 0x68c04d87510f36) (w 0x14d429885a50263 0x41c01e802100c6 0x46c2e4811b025a 0x46e2448107820e)) (q (w 0x6641c2809b0439 0x73c0e882b7072e 0x26c16d412d83a6 0x1f447241df83c6) (w 0x227c3a8812b0586 0x77c3cd88a1112a 0x4b40d1819903c6 0x41c01080630a62)))) (q (q (w 0xe12083c11b007a 0x46e1cb81990136 0x1052083c1071325 0x562096c37b06ee) (w 0x1c720acc33f130a 0x81a0efc3091ad2 0x14c40cc806b025a 0x122401e810700c6)) (q (w 0xd542bf896083c7 0x1ef404d87b30f0e 0xf40cc81e30f96 0x722103c0630a6a) (w 0x6642988667041a 0x81c04d85350f92 0xf403185350f7a 0x1c983c6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1683603422718953213516427619811334),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,8412526040113757683728),(14,2535548817783202240660741470543901),(15,12886425686),(16,1425454),(21,70729023428980979902242951),(23,1103488573884522677),(28,12483739734),(29,1646745),(30,123158188638361),(32,1292559484488859662),(33,58654720843010786032086032033536745488),(34,1135030264286101590),(37,74055598826993988536762541),(40,8633724794875492786192),(41,66497856824778177679360139),(43,842270998598623371),(44,96768768655499),(47,65893947393870761792094364),(49,123159128162457),(50,85837127803408787347546131),(51,76472232863998246252265550),(52,11142189231282564972561),(53,1139536614840287388),(56,111225787599529900205940815),(57,76170591641860604691226711),(59,129357461045743320324849679),(60,16979222579),(66,14955417426364607916704153666395979791),(67,3858483553205321746124342453967903797560074274),(70,596758432643239455994438869056),(73,6715326495140123959319),(77,1135030263950286935),(79,1288130101359403022),(81,1585320401054588945),(85,16616688732437931716369072554770653190),(86,71032435610616092207415434),(88,1000285777286411091199117246489),(90,12987593325155904659548),(91,12765583798204147130397),(93,37782879876059934434238478),(95,148570638214975554762364370958),(100,100617193595033),(101,309514329630174494103362068497),(102,9335151508813359055019),(103,11585037196439035723823),(104,10551929466763308425241),(112,1032498818955813392054854328346),(113,16980467894),(114,3711990471797922629463808468574237),(115,824254950418817166),(116,8265069189360059130011),(119,1900739),(120,100065758928919),(122,72846451628430578779865262),(125,13577312598340678656048),(129,8670956114573656211590),(131,123157517549721),(133,873798944165191818),(140,932341341542989959),(141,623989486766984034936322990167),(142,2398346971400487747601),(143,36391795026512403070529086064411426864),(144,12282380457),(150,9335079428127630745768),(151,134156191023286),(152,343044507239979070059941909611009425547311),(157,122407096840658888262115334),(159,1022417731935420554),(160,3579078225698459213853),(163,8080547703228344787078),(165,4612122917624860860447),(172,65893393987040002270527634),(175,37781108803954885181751310),(180,4169432588352093806640),(210,2398346975798534291481),(217,1026919682631098536),(218,1324087979945549830),(221,2900067),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,873798944836411558),(227,14905419600110310195234),(228,8264925055476191059998),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(239,56220806433131001501376543),(240,819742003801276439),(241,139103254724761),(243,594281948617965981019356610574),(252,1017922379652120710),(258,86747548824779654812786702),(262,15771877406),(265,788225053955334286),(268,837755298369495067),(270,76171218993291995467030614),(272,2170465435547780508135207559380998),(273,238053864235030),(274,97025631923314147166126128),(275,10994736881380184383498),(279,842268248611438731),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(294,1085495068646301872),(295,846779546028318867),(297,129206173704365),(308,8043622689884943302794),(309,1139541010403442861),(316,3579078226246335963158),(318,139103389302996),(330,981887535386083466),(332,14020088509750865256508),(340,1288060833200594970),(353,12987070839973862924305),(354,2535581007247792759327058047754287),(355,1378131176279400466),(357,8412539550912639918227),(359,846779546430840979),(366,837769598330101906),(373,842269349196734606),(374,1139543211641364653),(376,7707625167042142998958508983517250),(378,71335294353922738880110792),(380,139102986395805),(382,959382731724595378),(384,76171219011325636906451116),(385,123314123386407213708361757),(388,3579082731498989117471),(389,129206442049670),(391,6973711533059362496566),(395,842259452384034902),(396,102266795909178),(397,1058470169796780186),(402,1139542662825083061),(405,124259512279187),(410,9335061411529963667552),(411,103366643867787),(413,65893320177501174644793375),(419,1103507265045233832),(423,1085466478122246230),(424,1384537),(425,106664910258351),(429,1139543211641249949),(432,6368924221690545855929420603539496),(449,11584825526706189361181),(454,8892357580805304238225),(469,289712124926229794803985956916),(470,14794739153262386675778),(471,1139543210835968173),(485,8043694749126906568850),(487,113263121064070),(488,100066027823132),(493,37222562414920511100912505753277169711),(498,1712329),(501,8634085116382599127127),(505,72846193301948804774600849),(506,12175328513094859710491),(507,12175328519691929477130),(510,139101979648157),(513,981897982156300426),(514,1053955576194228362),(515,1053962173263995018),(516,1053962173398212746),(518,76473561128674390548431036),(520,1711436585126142012),(522,1026921332435419304),(523,2914842299064660647967),(524,122406174417886809864421391),(525,130304678666267),(526,11142657661718971670542),(528,129207784546474),(530,1445717610041507888),(533,16980344893),(542,7158183480145871257746),(559,8892357580805304344770),(560,16980517057),(564,55311713847557664968933407),(565,8892357587952331268290),(567,1085497267669303441),(568,1026919682631073951),(571,2028466291749516060052333485178886),(572,30226318708694410943070226),(576,119860996235410),(577,134705745125542),(580,2072745),(581,13892272158),(582,10551947481162623344671),(588,134155452784792),(591,6040436766),(592,1103480874954039442),(607,1139536063070961821),(608,126037084298715317290639386),(610,13577312602189237706800),(613,1026944424662892738),(619,124258706972807),(638,103366643851418),(639,8855491110951476633678),(641,8855464075063215849584),(645,139104060399829),(646,9298239996914467348573),(651,8412728729037172129949),(652,134155049238618),(653,9298212975316300472413),(656,8707921672960839467182),(657,9298140877039728304144),(659,1974453),(660,309519165923789313520106602544),(669,1900725),(674,15571116211),(683,30225137972940911122120722),(702,197919140020264),(708,109411771653779054783848495),(710,94904624852840169098043423),(717,76471642419525667053494336),(723,132505044066449),(727,100617126535303),(728,13577312602188029632529),(729,846779546028187787),(732,13577312602188029485073),(733,12323469967616364896270),(734,1026919682966642856),(735,76473561164692741804105885),(738,16174702758),(741,1135037413930401964),(742,1135039063399170220),(753,8633923006042299809964),(763,204517015191604),(767,76169411027718040785748122),(772,1734183115005848895502),(774,1288061931101593614),(786,139104060137645),(791,9298212923638247186507),(792,14351864145614343323654),(793,37783101309053563100954672),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,130304678666394),(799,194073935994894),(800,3514655),(801,3547451),(802,3579064711052628901902),(803,32340979549720044529565710),(804,153824247165813226898073070772647151149090),(805,3481873),(806,12987070839973862826013),(808,3547417),(809,34156102417216046910119953),(811,118759471022134),(812,1771099121151404851217),(813,3547421),(814,3383583),(818,14496923815),(819,9298140884736309698590),(820,14499591230488700059682),(821,14647165183078376472610),(822,14794739135668052885538),(823,76171218993292546632155305),(824,26844250166),(825,2072792),(826,3186983),(829,1974361),(830,14647165200672710262850),(831,1445681871819456550),(832,47524322924691855586525997143945371662),(833,3481903),(835,34155991687194967395319822),(836,3186995),(837,526967339515011090),(838,16980345020),(840,176473696845838),(842,783706608773414958),(843,2072665),(844,16175169744),(847,8265010643666361106462),(848,1292601819042381884),(849,80273610948675),(854,4169432579004432842800),(855,5829819695119737282575),(856,103366643867802),(857,14942313105852063088706),(858,80273610948709),(860,1080944184179867760),(861,15052993570294320398402),(862,132505111232681),(864,11843057419692470886414),(866,34156139261164601313984526),(868,3481935),(869,3514703),(871,9335079443521531822237),(872,3383639),(873,3449175),(875,106115422855322),(876,3383643),(877,2842911),(879,3514715),(882,1053922586415644778),(886,134155586724023),(887,8412733230986189701288),(889,116010759110803),(891,708172432232581287819933990959),(892,14094393525),(894,3383659),(895,32644945066125572801159182),(897,124259445129362),(901,134155586978004),(904,202866405605456),(910,3579082731498988888090),(911,2292152473388911681105456876044358),(913,11585118278274758623261),(914,684627416971264024),(915,1026919683100868776),(916,1441187618846343197),(918,209463475404888),(919,1080977169931051089),(923,1288072926217846801),(948,11806425149669825175577),(965,111230030490276790972842000),(966,127557241856135),(982,8633918497494601515146),(983,454667425350373421740721181635997675683870),(998,9298239962829606625341),(999,12282380423),(1001,100065759387672),(1003,837768498281513018),(1005,864771402066083904),(1007,8855419025868774957083),(1008,309517351944682982885281710094),(1010,9335151511563211907253),(1012,98967590600790),(1014,981864992377716826),(1016,1008886590141939808),(1017,34155733486838174628380719),(1018,64080595611984007657504902),(1019,15168413909),(1021,15168348338),(1023,1135006073687965820),(1024,15168299209),(1025,1999017),(1028,1049462972622774484),(1031,4169432588351825117201),(1032,7158183480143924772998),(1033,27808651491857247890653210),(1034,1026942225236975816),(1035,1288077324264349710),(1036,16980312245),(1037,3579060207453001211918),(1085,100616455315609),(1112,8855148803289835233310),(1124,8264925050529462878257),(1126,12322934001327489499206),(1127,139102986404021),(1128,11142049619144025038865),(1129,2629919),(1130,68917110628238866032951442),(1131,157784281153584),(1132,1288079525166702614),(1133,846779546229465235),(1134,3547457),(1135,2398328957551734079502),(1136,15772483782),(1137,3383599),(1139,194065882857486),(1140,3579064711049407283214),(1141,157786428866640),(1142,3383611),(1143,2892091),(1144,8855148803293056737310),(1146,3579064711049407315990),(1147,15839617219),(1150,15839617226),(1151,3547423),(1153,1058448728514674830),(1154,9335137989768072790221),(1155,15168151733),(1156,100617059246215),(1158,1441214007528063023),(1159,819738701575430231),(1160,8855139778499468304443),(1161,16174817453),(1162,15839617194),(1163,1585329197751664657),(1164,1288079525166702606),(1165,11142315338119512449038),(1166,8892199937224012447774),(1167,873801144060690566),(1168,2914918868503522131982),(1169,16174858279),(1170,15772262570),(1171,1288059732078305294),(1172,139104596893867),(1173,2398346977998698528794),(1174,129206777725107),(1175,8043649713682066587801),(1176,2398346971951317434382),(1177,1292559484488826894),(1178,1771099121151404851214),(1179,127558516924591),(1180,16980263090),(1181,2398346971950243561486),(1182,851266649557827642),(1184,4612172460518827057181),(1185,134156593594569),(1186,80273610948694),(1187,3514721),(1188,2892097),(1189,37782510941179012280967216),(1190,8855491099955487432747),(1191,24181431311148993462222862),(1192,8891893646813913686076),(1193,3579082729848245289008),(1194,707150362641645626),(1195,2892123),(1196,1139544858761240749),(1197,3416379),(1198,2580767),(1199,3121499),(1201,1134987379708313724),(1202,9335079445721964413122),(1203,100617126535338),(1204,85767947010076),(1205,16980418780),(1207,12886392896),(1208,12215107614),(1209,3547439),(1210,9039949550542067876019),(1211,100617260753046),(1212,9335079443522806939842),(1213,3416445),(1215,9297861643417470869534),(1217,106115422896301),(1218,103366643826827),(1219,1080963428250927248),(1220,1139542662825083057),(1221,139100838830253),(1222,128105319366710),(1223,500184299868763656465291255862),(1224,123157516910679),(1225,15033876576),(1226,132504104698031),(1227,16980394162),(1228,111230030526305587991805976),(1229,3383631),(1230,2892111),(1231,3416411),(1232,15772303538),(1233,138554102481008),(1234,16980443352),(1235,2744607),(1237,15637282902),(1238,16174784685),(1239,103916131229862),(1240,127556637876399),(1241,100617059385486),(1242,1134992872366907451),(1243,1597606),(1244,8265123215508995563547),(1245,12987647368352238411856),(1246,869295345141883022),(1247,869297544702107818),(1248,229),(1249,102816619372691),(1250,132505715417264),(1251,3481969),(1252,1135030266030686301),(1253,129206173802669),(1254,927825092632322126),(1255,94905289007684416478355482),(1258,12550856727),(1259,16174719155),(1260,2028404384168011861222355525255174),(1261,7600896314764337471503),(1263,1053944579265749130),(1264,139102986608828),(1266,87421711204368),(1267,13288939686),(1269,129207784136843),(1270,129207784259693),(1271,72846488503903778604712080),(1272,129207784038539),(1273,100617193595030),(1274,3481963),(1275,103915594293390),(1277,8855274904080005603375),(1278,3416427),(1279,132506990543049),(1280,8560226104488653357120),(1281,1080959577744744497),(1283,14020088508102268911676),(1284,13577366650333239574576),(1285,7084252354570109820987),(1286,8855301946026721869968),(1287,7084401006900703273116),(1288,119861331779735),(1292,106695673137442950270910544),(1294,102816619479190),(1296,102816619511962),(1299,119310837670022),(1301,1585320401323089945),(1302,6715398548333900587023),(1303,157786428899416),(1305,1288077324264357913),(1306,124258908332215),(1307,3394610777814538117142),(1311,16376488146),(1312,26296350451642499535708185),(1313,139104597278893),(1314,1441220604597829661),(1315,4169450602750334599185),(1316,38884340952089902338810253204984905775),(1317,13356005721448725102666),(1318,16174940336),(1319,1585320401323089943),(1320,32342381650910976496230442),(1321,72846340898429289400500397),(1322,134702725243050),(1323,3579064711049407315982),(1325,1288061931101593622),(1327,3579082731499056414794),(1328,3579082731499056414746),(1329,3579064711052628934726),(1331,132506319249577),(1332,4612208495364301086808),(1333,15168348370),(1335,1292583126337929242),(1336,4169432588351825379376),(1337,157240564899862),(1338,129208187207880),(1339,9335151511563212128460),(1340,134705409613990),(1342,193528073035868),(1343,1589839395724034140),(1344,8670843515787550220422),(1345,12765561280206010277917),(1347,4612122915974116999197),(1348,846779546229530781),(1349,12282175623),(1350,1974488),(1351,1900633),(1353,1585329197751697487),(1354,13356163207),(1357,190771777732688),(1359,4169450606599229603919),(1360,1288077325875011610),(1361,1017914133046411399),(1362,1769641),(1363,1585320400987488281),(1364,15168102569),(1365,15168102581),(1366,1044959372189958338),(1367,13356465095208189386826),(1369,16376537304),(1370,16980476124),(1374,7969556451925602828336),(1375,14094360757),(1376,157240296464398),(1377,12765561280205473407007),(1378,37783101295536166142435376),(1379,3579082724901046706193),(1380,1999073),(1383,9335115476168116601026),(1384,1012721393541574235948121702410),(1385,134702456807590),(1386,16175005909),(1387,104576695564619044209549341),(1389,175933739245628),(1390,247605237042488138627654451218),(1392,16376021075),(1394,10551947485558790660121),(1395,2072801),(1396,12282224787),(1397,134155653800114),(1398,12282150963),(1401,106115422879917),(1402,16175079637),(1403,3394610782210705539094),(1406,1135039063264952522),(1407,8670987639222433071242),(1408,7158129430352400441490),(1410,1445724207648178236),(1413,626470204061682465020520759490),(1414,12765709898993713274909),(1415,1139543212648267957),(1418,14020088509751939129436),(1421,1085495067505336465),(1422,12282306710),(1423,1288059732078313497),(1424,1085496717980950733),(1425,1585329197751664719),(1426,31737992437986521172475938),(1428,1504313881341321230),(1431,106397794988025603334725646),(1432,15168250022),(1436,29319845722916825340444701),(1437,1585335794821431325),(1438,3579082725447916797974),(1439,1139543212648243401),(1442,1135039063264878779),(1444,1135039612953690313),(1446,12550856870),(1448,8412710713539151020189),(1450,2150183021712667094620374800023562),(1451,1044959370579132584),(1452,1139544862318362829),(1454,4612122915974116933661),(1455,1998937),(1456,1085496717980852429),(1459,1139544861915447469),(1460,1044959372928204994),(1461,1026940025743884441),(1463,1441220604597854264),(1464,1441220604597854256),(1465,1085491769574539458),(1466,16980443317),(1467,139102986395829),(1468,13288415331),(1469,842273747780214938),(1470,16175005865),(1471,11621863147636018077725),(1472,119310502117542),(1475,1441187618846277661),(1476,119310837670039),(1478,15772360905),(1479,279803768724232382397687652426),(1480,8891893646813913686075),(1481,132506990280785),(1482,1769653),(1483,3579082731498653745226),(1485,1058449279075934381),(1488,1135039612953764041),(1489,15772237994),(1490,139104597016685),(1492,8265136760399987286172),(1493,1288077325875011598),(1494,8117274542246028476477),(1495,14020088505352482938909),(1496,13577902622674797863020),(1497,106113408876560),(1498,37783101309046965024546833),(1499,123615100291544634567647238),(1500,14020966716625669070901),(1501,1441187618846318617),(1502,102816485294234),(1503,819754099772031030),(1504,15168381141),(1506,792729752825897095),(1507,15772360917),(1508,1085463729074946190),(1509,119861331779730),(1510,1139544860908757171),(1511,1013409982253105206),(1512,8633913992245169733770),(1513,127558516859049),(1514,8670987648019868237962),(1515,4169401058206027431950),(1516,103366643630227),(1517,932341891634348177),(1518,139101174358189),(1519,8670996654669367443650),(1521,15168135349),(1522,96768768688297),(1524,927840490828922958),(1525,1288079523287638030),(1529,873796744135131270),(1530,1017928976990388370),(1531,16616688737389691836617105506075492358),(1532,12282355862),(1533,6567734513308464062525),(1534,4624869764775942602002249773301894),(1535,1085495065357689003),(1538,67707557569739948162424879),(1540,76473561110659443088392348),(1542,16376463449),(1544,132504104689837),(1545,11142189231282564939793),(1546,15167774855),(1547,72846193324476700395323568),(1548,134152365203603),(1549,16175087782),(1553,927828394320977935),(1554,13577312602188029493265),(1555,1085496717980573866),(1556,14631223386),(1557,7600896314770914394139),(1558,8855274911783164182555),(1559,15033172023),(1560,554652147894093435380882333750),(1561,16912924796),(1563,7600923336362504347663),(1564,8412584591307564245134),(1567,7158183480145401471146),(1568,7158183480145401471149),(1569,128104850071694),(1570,810742502202261534),(1571,864790096045736000),(1572,824256600088977543),(1573,58035191638054383008211008),(1574,1135037413930442924),(1575,9298244509318241452204),(1576,102816283992218),(1577,124258639724678),(1578,15772205222),(1579,15772483750),(1580,121510666330258),(1581,6862977020473640075402),(1583,1134992874514653275),(1584,8264857502583775559738),(1585,72846340947976033335263408),(1587,1860030631871332366),(1589,12322906976431257542726),(1591,986391685037899935),(1593,16980476092),(1594,9335151511563211866284),(1595,134153036587155),(1596,71032730812578761746538634),(1597,1058470170803527855),(1598,126037084298715869127082010),(1599,8633787863964255625246),(1600,623994626140594960057253593254),(1601,123709286932626),(1602,792729753027223687),(1603,96768768532615),(1604,1135039612953428137),(1608,1085496717980590253),(1609,8265100726655300206736),(1611,130303873360038),(1612,8707921672962785788108),(1613,70729023428980979902275750),(1614,139101174456496),(1615,1085466478122491990),(1616,16175169712),(1617,139104060137653),(1619,2072808),(1620,2072817),(1621,8043492043707663343646),(1622,12765628834750780792858),(1624,1139544860908757149),(1626,13355929156955920621615),(1628,8043735295270669844679),(1629,15168037033),(1630,8375632554165831827623),(1631,1769673),(1633,15369765016),(1635,60150922525369571753476231),(1636,67707852726712808970059920),(1637,123159866613912),(1638,1115127105272613118710286232465629873531076614),(1640,9298086833846011830353),(1641,7600761199081552486428),(1642,8744810635517526139046),(1644,129207985979598),(1645,16175112368),(1646,103916131229846),(1647,12282093703),(1648,100616455315603),(1649,13356005721448725102634),(1650,869281595943796752),(1652,8707921672960638042284),(1653,1062978717159399598),(1654,7158160955549053763722),(1655,15570804917),(1656,8265069165717538734161),(1657,12282405030),(1658,12282380463),(1659,12282405039),(1660,9298240006267967209642),(1661,37783101309056312416796689),(1662,12765628834200420999194),(1663,13355924648408021327914),(1664,8043492070650799120522),(1665,70729281732942006387622062),(1666,132504104698025),(1668,12550856873),(1670,124806650757288),(1671,8412557571359201657000),(1672,564559297457987292910505246854),(1673,106115422871725),(1675,106115489980585),(1676,1085463728873414798),(1678,68915893003520062491336849),(1679,103366643867818),(1681,12550856839),(1682,8412557571358731853959),(1686,16980353237),(1687,824254950485901447),(1688,100617260589203),(1689,1657454962584387632),(1690,8670987630975357599883),(1691,9298240006267967250602),(1693,1026923531660001430),(1696,977367990692626566),(1698,70729023428980979902259366),(1699,66195846802871445708161179),(1700,10604068894),(1701,193529616539740),(1703,1139513522210095258),(1704,120409946644614),(1705,810742502202212376),(1706,1288077326948753422),(1708,8265123242997524987979),(1710,981870484633411611),(1711,10552519480646496935950),(1712,1085491767225467048),(1713,139100301918376),(1714,1008905284121591904),(1715,711654509138894875),(1716,6862891406993494630427),(1717,837756402310529047),(1718,32342123247851515010080785),(1719,10551947470166701629457),(1720,1085495067438088337),(1722,12322780866295170981919),(1725,1441214007528095791),(1727,16376062099),(1728,1135039063398908045),(1729,2914801762269296582678),(1730,1288072927291629590),(1731,123155436535838),(1732,2398328957001978265617),(1733,1008926719497134103),(1735,958553),(1737,1876184),(1739,134154512982199),(1741,130304410247341),(1742,1288055334031802385),(1744,711616023278788623),(1745,100616455266439),(1746,106113543094288),(1749,123315045737123898500644930),(1750,1085492869623062722),(1751,50180385215554181418736295569766285346),(1754,157240296464410),(1757,106112603570204),(1760,702630267856855126),(1763,1288072927291629594),(1764,10552249226187290042394),(1765,70729798237268071574225031),(1768,1999089),(1769,16376406169),(1770,15772016809),(1773,9298244509318241452203),(1774,13892272214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc6b783550d41 0x77c3cd88a10ea2 0x1a846af42078346 0x1e7445686af06aa) (w 0x68c29882071082 0x343c49742078a6a 0x6644e082071822 0x6644e481c90a62)) (q (w 0x14c40f1803d020e 0xd54072420780c6 0x1e9c42580e5803a 0x231c3fc88bb10fa) (w 0x1fac43680e485b7 0x21043ce88ad114a 0x2264072883e870f 0x1e6c45087e710d2))) (q (q (w 0x27240e4838703be 0x78c01e81070332 0x66409880630a62 0x18c29881e30a6a) (w 0x4c2072c207007a 0xe5c08d8385043a 0x74c0e781d10192 0x41c29880e50332)) (q (w 0x18c29a81e3007a 0x26e04d88428193 0x256c39182c118f9 0x35bc3aa40e586aa) (w 0x26c072865f0346 0x1e7c4dc89c9112e 0x14c445188b70332 0x78c01080c90f82)))) (q (q (q (w 0xf601e80630a6a 0x1814031c4990c55 0x18e2fc80628137 0x18ac130837f188d) (w 0x1ac2064c5f9156a 0xc240918837127a 0x122406440e58e3a 0x1e4c30b80e509e2)) (q (w 0x215407984b904f2 0xf442b87b50ede 0x326298853904ce 0x14e4133803d00c5) (w 0x343446a40e586fa 0x2c3f64107802a 0x4b208dc0150022 0x26c20a41318912))) (q (q (w 0xe5c0d582b5055e 0x4b204dc5390262 0xf404d412d963a 0x72629c806b04ce) (w 0x26140f1cd010625 0xe5c0d58d1d067e 0x14c407281c8840f 0x4c6098806281cb)) (q (w 0x7261cb82bb0355 0x32210ec8bd0a05 0x114c47540c981ca 0x4a452b40e581a2) (w 0x1dd43b6808f08a6 0x371a15ac7610f06 0x81406843b18432 0xc4c46d811e8773))))) (q (q (q (q (w 0x47e1cb82851a3a 0x99c01e8cc30135 0x14e4098409b8a72 0x229c08d41318f8a) (w 0x170c15889ee8237 0x9c21dec3fd033a 0x27e4b988ff013e 0xef412f872f1375)) (q (w 0xaf21dec37d0a72 0x1bc41de826708c2 0xef61be8397033a 0x1cbc1dfca8f0a85) (w 0x1bc41de82b70422 0x6741428c23013e 0x26e04d837d072e 0x14e4133803d0261))) (q (q (w 0x34442a409b8136 0x1bc41bec8ff0263 0xf4e25c8854877b 0xef62cd83bd0a86) (w 0xf6622484531401 0x1ed43b783bd10a5 0x99c01e80c90136 0x13c446743bd8a72)) (q (w 0x12c440c44638a7e 0x4c432e86e708c6 0x1ed43b7885306fe 0x99c01e80c90136) (w 0x160c1ec44638a72 0x115443087490572 0xd44429854308a6 0x118c623837d0de2)))) (q (q (q (w 0x1ed43b78853077a 0x99c01e80c90136 0x32404d81ad0a72 0x26e29c8267007a) (w 0xe5c0be82850839 0x11c41bd80628193 0x99c01e818900d6 0x261a035c5330a72)) (q (w 0xddc1cb819108c2 0x27ca035c26700d6 0x4b20d6c39702fa 0x1ac0d681d302fa) (w 0x663ac801880d7 0xcba031c53900c5 0x190c36c84db00f2 0x1bc437384f70266))) (q (q (w 0xdc42a18793106e 0x1e61a2859b0702 0x13dc0998ae114c1 0xbcc17d8793106e) (w 0x1e4623837f06da 0x215c29a885300c6 0xf43b784b90a66 0x1ac42a853904ce)) (q (w 0x23f2031c4890136 0x1d42035cba304b6 0x1f43a340799ade 0x276c340409b82ee) (w 0x3443e5412d8f66 0xec43de437d8f0a 0x37044504381910a 0xe066ee83808763)))))) (q (q (q (q (q (w 0xec429f86f111fe 0x1dd46158a32877b 0x10760798a5a87b3 0x14144bf80d10ec1) (w 0x14e4133803d06fa 0x1e64282889288c7 0x35bc519873889c7 0x1f40bb44e5827a)) (q (w 0x13946b5809a89db 0x20fc03c87bc8137 0x171467d87c880f3 0x87c13681dd0622) (w 0x1cf425c820d0f8e 0x26c3e587630f66 0x1bc44b988ff00f2 0xa1429c8267007a))) (q (q (w 0x12c4546889e89cb 0x1d4406582c30a07 0x32e41f87bd1142 0xac43ff85591555) (w 0x245c6b688c70a36 0x13d43338523109a 0x144626982850a7e 0x1e0c3c282c30e71)) (q (w 0x144425884b9151a 0x99c01e84e50196 0x27c3de40cb8a72 0x2254357881689cb) (w 0xf0c49145118ef2 0x97c21c82bd04e2 0x1cf43d787bb08aa 0xa141338c23013e)))) (q (q (q (w 0x1444245451b92e6 0x23fc4cd851b0a62 0x99c01e86f10dce 0x11543a845118a72) (w 0x3ec281451b910a 0x146c38b85430a82 0x3ee611828509ca 0x1cbc15885270829)) (q (w 0x2662272c9c10a86 0x2a3c546857b0e5e 0x1c5c27284b10972 0x14e4133803d013e) (w 0x12e405144e5850a 0x13943b1873d0f76 0x99c01e8c2301f6 0x67406585110a72))) (q (q (w 0x17f428c40a3872e 0x245c45582b1082a 0x1de43a988950972 0x14440518531114e) (w 0x99c01e819d0196 0x1e9a051c3970a72 0x394065c8c70a0a 0x3ee29f82b509c6)) (q (w 0xf407d84b11729 0x2a4a15ac53904ce 0x1f2c3dd87c912fe 0x12e415a8d5289cb) (w 0x14e4133803d01f6 0x87407087a6856b 0x197c4638c2d1096 0xec41c088851526))))) (q (q (q (q (w 0x225215ac4e5056a 0x14c43bc89c91456 0x14e4133803d056a 0x27c04783d8856b) (w 0x33ac37b451191fe 0x114c2eb85290b56 0x1eec3e4897f0972 0xf428887cb0ec6)) (q (w 0x23fc142853904ce 0xe1e4e483868a23 0xe0428885310916 0x1bc437588ff138e) (w 0x236215ac539056a 0x1e6444983550d42 0x139449a8d8313b6 0x12e43b1451198be))) (q (q (w 0x28dc3de451983be 0x111c1f78519107e 0x7742b780eb0a22 0x105417b83110626) (w 0x12c46c986150c22 0x14e4133803d0a7e 0x3843f4451198be 0x20fc450879b0432)) (q (w 0x38228dcc5f03be 0x1ecc3c38c451ace 0x1444374851b0f96 0x2cc05c82b518be) (w 0x28c0e481ab055e 0x99c01e8397050a 0x245c28640a38a72 0x14fc39785310a46)))) (q (q (q (w 0x16ac52340b38a86 0x27c39e87c90f5e 0x3864b982671846 0x35c08680310aed) (w 0x82c10883150622 0x99c01e80a3072e 0x11543ac40a38a72 0x5345bd841517d2)) (q (w 0x150a0e4c5390a6e 0xac40e482b58cf6 0xaf407486d68393 0x99c01e81ab0392) (w 0x114c45e40e98a72 0x14fc4e484e3023e 0xaec0ce85390a86 0x47c10341c9872e))) (q (q (w 0x7242588d93023f 0x99c01e80e9033a 0x3a61cb80a30a72 0x343c5bd81450879) (w 0x2cc158811b0393 0x225410384b9033a 0x14e4453886f0ef2 0x7243ff411b872e)) (q (w 0x14fa0e4c8c11106 0x72427a843d8cf6 0x22820e4c3970562 0x260a286c7850972) (w 0x724288c2bd05ae 0x14c408d83970356 0x99c01e80a301d2 0x2704103411b8a72))))))) (q (q (q (q (q (q (w 0x3a4298811b033a 0x28c29c8267007a 0x1b5c5bd841481d3 0x27c29b87c5029a) (w 0x99c01e8c230356 0x67401e811e8237 0x2234047809e823f 0xa14133811f0f8a)) (q (w 0x134c29b409f872e 0xa1404f811a823f 0x1abc0bb409f872e 0x225410380f3033a) (w 0xf424588a70ef2 0x43208dc53104ce 0xb240a283130f9e 0x3cc27641c996f6))) (q (q (w 0x24746a987590a37 0x148e15887e9082a 0x15be3a88d9d0f79 0x6ac0e485230a21) (w 0x72629c8267007a 0x1dfc3d18ae51135 0x7240ce82070f8a 0xe5c04f85310236)) (q (w 0x23fc29c8267007a 0x1dd40798884813f 0x46e0ba8173011e 0x28c074809f0de1) (w 0xe5c1058b4c813f 0x101204fc0a3013e 0x3542e684ef19d2 0x12641dd8491001e)))) (q (q (q (w 0x16142688537021a 0x1844307856d1ba2 0xbec4d783130f9e 0x14fa051c1d505e6) (w 0x3ea074c9cd09c6 0xf41de85431726 0x1e0a07dc53904ce 0x2a4a0e4c7610c9a)) (q (w 0x72425c889f0762 0x12941d841c98a1a 0x178422485410872 0xf4074808f0392) (w 0xe1a103c53904ce 0x118c53e43878a72 0x72447f85e10702 0x3ec10380e90d9a))) (q (q (w 0x3ee29c8267007a 0x1f2c272897f0169 0x4a43b640b581f6 0x46c1ec80d10ec2) (w 0x1f2450386f681f7 0x1f2c4bf89ad122a 0x23fc4bd838101f6 0xf405a86f10dd2)) (q (w 0xde41a2853904ce 0x27c12b826104ba 0x2240638638816b 0x7452d86bb0106) (w 0x1e6435084bd1232 0x1dd43f18865107a 0x2a4c22c88931116 0xf542f084e505b6))))) (q (q (q (q (w 0xf429f85410892 0x31e62f853904ce 0x87c1f789cb0ded 0x4b46b3833109ba) (w 0x1b9c47f86430db2 0x134c62f80c70de2 0xde412e8261016a 0xf44e080a3082a)) (q (w 0x27c1a2853904ce 0x14c41c3848a8147 0x1f3c60c810c816b 0xf417982fb0626) (w 0x31e04f853904ce 0x86446c811102c5 0x14643bb883f0f36 0x3ee29c8267007a))) (q (q (w 0x4463b184b90f79 0x187c39a865b01f6 0x143430886a10bea 0x99c01e853f0962) (w 0x3ee04f83450a72 0x21a441f80430f35 0x77c3bb88a10fce 0x10e29c8267007a)) (q (w 0x1c8c03284870d15 0x1ecc3c3861f1506 0x25ec02187cb0ec6 0x1ba432d86430db2) (w 0x2a407d86f10dce 0xde44e480b50356 0xf417f89c1082a 0x27c1a2853904ce)))) (q (q (q (w 0x10e06380a30a62 0xd94032c9c10829 0x10e04f804306c6 0x1124051c2b70d79) (w 0x79a05ac5430166 0xfbc08189c50c8e 0x14e42778d6b09a2 0x17a416c816b0a6e)) (q (w 0xb0430a860f0936 0x77410781eb0416 0x48c07583150626 0x99c01e811b02ee) (w 0x308c1b383450a72 0x22c407040c7833a 0x266c06387b90cde 0x2d437886e711fe))) (q (q (w 0x27c1b381d3039e 0x2732063c043033a 0x22aa070c4ef1652 0x38444387530b72) (w 0x99c01e89c70d92 0x442070c72f0a72 0x17a4070866302ee 0xc440b5816701d6)) (q (w 0x15ec107858b062a 0x31c25886110c2a 0x27c29c8267007a 0x47c021819d1846) (w 0x239c05940c78a72 0x225433784b901e6 0x122c357886f0ef2 0x73c29c8267007a)))))) (q (q (q (q (q (w 0x1e2059c53103a6 0x13d435040798136 0x197437380b50a1a 0x11743198d488137) (w 0x199c33788b10f92 0x1e43e587b90e7a 0x99c01e80b30136 0x14c40e981cf0a72)) (q (w 0xd141b3819d018e 0x32a03cc043013e 0x150c22984490146 0x138a04dc0e90a7e) (w 0x224a051c3b108c6 0x200a059c8a106fa 0x2cc05ac61f0bea 0x1ba447f897b0146))) (q (q (w 0x99c01e809b0de2 0x14e40218079068a 0x18fc18a409b813e 0x83c2c581c9011e) (w 0xf404d8a8f139a 0x1e41c2869f04ce 0x14e402181cf03a2 0x25ec05a409b813e)) (q (w 0x225425c853f0dd2 0x99c01e88ad0ef2 0x1ea2051c5391392 0x2d43c288a115ca) (w 0x1bc437488ff12f6 0x272405183510a7e 0x99c01e809b0a62 0x1e41c2869f068a)))) (q (q (q (w 0x14e402181cf03a2 0x1e60c48043813e 0x26e30f85f51ba1 0x21043ce88ad06aa) (w 0x272429f86e912f6 0x275c20a409f8a72 0xe5c0be82b10626 0xd1404d40a39382)) (q (w 0xfbc5d188c48137 0xcc426e8cad042e 0x21343d488930266 0x27c05183450136) (w 0x1ba432186d912f6 0x14d429f86f10dce 0x14cc29c80791392 0xc4a04dc67b0086))) (q (q (w 0x26c6088d0f02fa 0x1d4a04dc0431382 0x1e9204fc8870102 0x292410f88c50e46) (w 0x9b404f8ceb0147 0xaf40ee82c104be 0x64414283150626 0x99c1cb80c902fa)) (q (w 0x2afa059c5350a66 0x14cc5ca80b59796 0x27c1498270818f 0xcb204fc8ab0ea6) (w 0x27c48a8a490146 0xc5418981dd0582 0x98412b817d0322 0x14cc57480c7082a))))) (q (q (q (q (w 0x2cc1a289c10a6a 0x14fc37889730c86 0x26c29c80791392 0x1e2a04fc0430a66) (w 0x64414280810e5e 0x187c1a283970192 0x1ba44b989c712f6 0x7242fa86f10dd6)) (q (w 0x273428686110af6 0xf404f84b1151e 0x14e403c89c904ce 0x10c29a809b0a66) (w 0x5ec36b8d3a813f 0xd9420a40a382fa 0x1b5c15e40b386c6 0x2cc1cb817b0322))) (q (q (w 0x10c13389c1013e 0x74c051409b8136 0x7440e781ad070a 0x10e02180790136) (w 0x150c229852710c1 0x214c098865d0dce 0x18c02187b50ede 0x1e629c8267007a)) (q (w 0x4f427a8a2f1465 0x1e42988857008a 0x1ed441b876f10c6 0x99c01e80630086) (w 0x10c3b783d30a72 0x14e4133803d00c6 0x26e12f8a4c80f3 0x218440d808d0892)))) (q (q (q (w 0x1144298c3701ca 0xf43da876f0a62 0x2152046c53904ce 0x14fc37888ff1466) (w 0x23442b813d09ea 0x1ed441b876f10c6 0xf4c29c8267007a 0x14e4133803d0ede)) (q (w 0x23403c8c46811b 0x31a03cc0630086 0x236623885d0596 0x27e031804300f2) (w 0xfbc1f8806b10bd 0x136425480868147 0x1b9c4cd86d90146 0x13d442d87d90a7e))) (q (q (w 0x214c25c809f010f 0x14cc29a8857008a 0x10c3b7886300f2 0x14e4133803d00c6) (w 0x1e4c0a68b7a808b 0x1e627a850510ae 0x214c25c8a2f01a1 0x1ed43b7853110aa)) (q (w 0x27e29c8267007a 0x1e4c47f8a7316f5 0x3cc29f82790de2 0x27c42b88550972) (w 0x1ed43b7886300f2 0x99c01e80630086 0x1cc19f40798a72 0x1e4c1b7814d10aa)))))))) (q (q (q (q (q (q (q (w 0x14e427a850510ae 0x48c519407390c6 0xb5c47f836f067e 0x14fc13c86f10f26) (w 0x2ce42b84b901e6 0x31e0ba86db1959 0x1cc04f80b310a9 0x1dbc3da8079188e)) (q (w 0x10c29c8267007a 0x214a022c04500c6 0x14cc42b8535010e 0x2343b784b910c6) (w 0x99c01e804510aa 0x10e03180430a72 0x7b45548a791005 0x1c9a021c043008b))) (q (q (w 0x23fc06840639382 0x1e61c4804280e7 0x22b2043c3651735 0x1822046c84d027a) (w 0x114c474409f811e 0xb2468140b3811e 0x1b9c22a8c668193 0x76c0058d108197)) (q (w 0x4f444340e18022 0x5dc0b9808f13b6 0x3a64ac8c7481cb 0x43207dc37b16cd) (w 0x97c15e4103801e 0x1e4409588408223 0xe5a08dc1751abe 0x282208fc98705f6)))) (q (q (q (w 0x23643ce412d88ba 0x8442b9413194b6 0x1414669416783da 0x12e444f416b99a2) (w 0xfac44e41ad8f06 0x1db425c883e8393 0x79e2d6894083bf 0x81e3b084b90f35)) (q (w 0x2dfc39142198a0a 0xb261318d80857b 0xb3a165c52b1b15 0xbfc04942cf86d6) (w 0x8be0a4822e8127 0x236a16dc61712fd 0x157c592435181ae 0xe060eb83f286fb))) (q (q (w 0xc021c3c4610cdd 0xacc1c0430199b6 0x74e0e983868703 0x6ca1c3c3b71925) (w 0x261c1cb43bd84b6 0xf0c1f643d386ee 0xfce4ea817687db 0x17b2202c3551481)) (q (w 0xa4c3ad4463874e 0x33e2243c21f129a 0x6f462944e584c2 0x76c0058011002a) (w 0x2d1461f45119a1a 0x10743d34519846e 0xd4a291c7830f92 0x2eba2afc1f3136e))))) (q (q (q (q (w 0x148c425459b92f6 0x13d429f4523913e 0x30b439b875c8b4b 0x16e60ca81a90f92) (w 0x22ca2e2c3550705 0xd4a1edc84307b6 0xc0da45c98546 0x6e433485570cee)) (q (w 0x15742b08cb48007 0x92c17181fd0006 0x246c2c6833104e6 0x256c4fe8683043e) (w 0xe09e865f0cc6 0x9ea0dcc377072d 0x255c65641fd9936 0xb8e09984f71526))) (q (q (w 0x15766b38d5d0f7d 0x12322b0c1a10b71 0xcf22c6c08f0006 0x16e6687831104ea) (w 0x174627a872d0531 0xe422eac45318d5 0x33f442945e98cfe 0x1bca304c85f10ae)) (q (w 0xbdc5e640df81be 0x18e604e81ae8c67 0x17ca31fc34b0661 0xf02326c0db01ba) (w 0x2bb4197464f8922 0x8d41a146678d3a 0x1e642e2883c8cdf 0x1bf42c9467f8f76)))) (q (q (q (w 0x24e04981e08d03 0x281a0f0c9c70b61 0x82c644468b86be 0x15ce6b0857f0ae6) (w 0x1a3e3a28bb51039 0xea41d3801717e9 0x1abe03f873a8d43 0x1d7a35bc13d09b5)) (q (w 0x1b6c35b46d780fe 0xd5440946b791b2 0x255c29e46f38266 0x32e06585408a7b) (w 0x2aca37bc4550102 0xf0c5bc47098bfa 0x271c635859300e2 0x1cac398899b0dfa))) (q (q (w 0xfc450385ad08a6 0x281c4af8cac8e27 0x1c8663f87c88e3b 0x292a2c4c5ad0b11) (w 0x12343e0472387e2 0xab4140448d9146 0x2ea2398c1f30e5b 0x114c3e44739876a)) (q (w 0x87c52847418f76 0xe5c0ce89868ecf 0x1e2e48888608eff 0x2c7a3d7c3530041) (w 0x1f7c3f047d98256 0x1c9a3f0c8c30f92 0x2b1a3f6c2d10452 0x16cc408480387e2)))))) (q (q (q (q (q (w 0x11c03d8004901b 0x1b6421b84d9195a 0x11542a086e71336 0x1fb419f400587e2) (w 0x7d45e240478682 0x1eb648f87ac80f7 0x1ac402e8145037d 0x27d439147ed9a3e)) (q (w 0x5140e148118dba 0x205e0f489e69027 0x247c0a281bf0679 0x204a406c5b3101a) (w 0x1c8c3e441498292 0x42409c7cb0f8e 0xc743f9422f845e 0x206e47f87068fe7))) (q (q (w 0x34ba41fccab0f8d 0x9fc01040298052 0x21de03a808110b7 0xf04231c3a908c5) (w 0x25ac55a85f90b82 0x3c404987b08b83 0x18e16680628127 0x2092379c4fb0de5)) (q (w 0x101441e48b18c0e 0x224c3cc87bb0eea 0x5cc46c8d68880b 0x22f66d087509173) (w 0x2e8a465c07f02ed 0x17c2d448cf846e 0x5840b9405f846e 0xc1c46e88ff0722)))) (q (q (q (w 0x17640b486ad0e2e 0xd7c30f416188a6 0x99611482648bb3 0x1ab646f86c10725) (w 0x1b0603f829b1275 0x23561f8821f129d 0x2464469c8d316dd 0x239614287ae91b7)) (q (w 0x1ebe14282930f5d 0x239e1c88d7b11c9 0x1644257847507ed 0x15f435d85d3096a) (w 0x10e421d8451089a 0x19d40da8001078e 0x18ec31a86c30df6 0x1a0c364826f048e))) (q (q (w 0x7fc17486d3138e 0x24ec46f86610cc6 0x23c07980d11b06 0xc8431d42478522) (w 0xfde07588ca878f 0x13245fc8031079d 0xc5223acaa5102e 0x1c5c0ee88ff07ee)) (q (w 0xfde0478c250d0e 0xfdc2bd854d0c29 0x4a43488b868afb 0x121425184788b23) (w 0xdbc037826488f3 0x99605089b280df 0x40a020c04102ed 0x7fc1364103800e))))) (q (q (q (q (w 0x8c0ff8bf6890b 0x9c413780c5009a 0x23fc4b9817702ea 0x26c34c402385d2) (w 0x117c24d8dd0809b 0x316104837c8137 0xe42104c4851b5d 0x8e46e83930046)) (q (w 0x3b408a80c102e5 0x3b6122863a8183 0x1912122c08f1241 0x1114140448588a6) (w 0x19d614988d08cc3 0x1362348c0230e2d 0x24417546c389ea 0x46405081c08df7))) (q (q (w 0xb5406a834291a3 0xb5616a83130687 0x2b5a474c99f09bd 0xd1450348119022) (w 0x32e22a80ca91e7 0x216247cc1f30af1 0x16cc02f40438086 0x14b4295852f18f2)) (q (w 0x23ee0fb8aa280bf 0x1d222c5c58b0c1d 0x2ddc3f44901833e 0x107c201490b803e) (w 0x440058bfc9223 0xa845ff8bc89237 0x22cc6b687c0923b 0x15fc07749238eaa)))) (q (q (q (w 0x4f45378918925f 0x4c445c88409233 0x22e61508c408263 0x15c249ec1e50389) (w 0x175a49fcaad07ba 0x66c3cc49418536 0x241c0f48010929f 0x17c02d8d3513ee)) (q (w 0x14b42ac8ba317aa 0x224a02fc2370a56 0x8b410949078d1a 0x255e61c82808427) (w 0x19fc160832918f9 0x1eec41e813d12b6 0xf62194c79909f6 0x68420283290cbe))) (q (q (w 0x221c0878ae71126 0x14b429787bb110a 0x14b40d387750a56 0x197435288e6821f) (w 0x219c0d28a33104a 0x16ac48a84fe834b 0x202c1a988248653 0x2af410f8607050a)) (q (w 0x85c1948925111e 0x253a194c89110ce 0x23b4395861f09f6 0x6943ba83290662) (w 0x182c44983c1069a 0x219c2fa85f90bf6 0x4f44428891111a 0x221c29787bb107a))))))) (q (q (q (q (q (q (w 0x14b408788530a56 0xd3448343298b0a 0x151c3ba81a5068a 0x224419486111ba6) (w 0x1eec41e813d110a 0x214c29588870a5e 0x692194c52d021e 0x13344498775069a)) (q (w 0x214c1948615194e 0x224441e813d021e 0x1eec442852b110e 0x1eb2087c52f0a5a) (w 0xc4c081810d01aa 0x29d42f38d2319ea 0x13342648b691162 0x221443386150c1e))) (q (q (w 0x356087852f0a5a 0x181c412856d1699 0x14b4442810f01aa 0x14ac2618808834b) (w 0x28d406f8c828653 0x18442fd8607104a 0x14b444281a50652 0x239a06ac0d5021e)) (q (w 0x34c414a41a591ba 0x12ac0b9429585ae 0xbec17985f08653 0x345c2dc839685e7) (w 0x7660ec83631a26 0x18520bcc08f02f1 0x1782202c3151712 0x93c4a2446588ca)))) (q (q (q (w 0x181c41844ff8122 0x120c30745b9913a 0x24c233fc20b0907 0x22f4147811d061a) (w 0x33bc3f485a70ea2 0x26ac44f8345135a 0x3740e6430d8f7a 0xc1413647ad8df2)) (q (w 0xc1646e89730726 0x16ac2d686251141 0xdf61eb837c8c4b 0x105e04784170d59) (w 0x35c418684fd069d 0x16e2186c5cf0afe 0x31cc1188c3319c6 0xd3e1b7863d0682))) (q (q (w 0xb443f485870905 0x16946c782988907 0xe41a283731866 0xd3c0ee84828533) (w 0xd0419f821704da 0x6ec186889f0532 0x48c09d879b0dea 0x25ec4a381730fb2)) (q (w 0x22432e88e30dfa 0x1d4435286a70d56 0xc746c4839311be 0x14c43bb80931852) (w 0x22142968897007a 0x21a43f3816f082e 0x9b61338039104e 0x2a4c11284f51865))))) (q (q (q (q (w 0x1ddc442876908a6 0x99c413803d0a6a 0x89644b826d0f7a 0x238c137808113c9) (w 0x221418e83930d4a 0x99c01e85350eee 0xd0410b826d0f7a 0x1ef40c588270072)) (q (w 0x140c29f430d84da 0x30a427b8225069f 0x1e6c29788970a66 0x85c18286f1061a) (w 0x1ef401c88270682 0x2a4c1a7422584da 0x221414c879b09ee 0x225c29985351852))) (q (q (w 0x1a9c4bd826d0f7a 0xd141c886ab128e 0xc1613687bd0a5e 0xc36136852f0f79) (w 0x26ac35589471a95 0x221418e87f30726 0x13dc01e85350eee 0x1e6c614830d112e)) (q (w 0xc14112814302a6 0xe4133826d0f7a 0x1b9c21e4153904e 0xfbc46742258db2) (w 0x9b665684dd113a 0x375418d8be30fd1 0x1a0437343058ab2 0x24fc2d585410aaa)))) (q (q (q (w 0x327c5268ca10892 0xfc426c84730df2 0xc362bf888510d6 0x48c18dc3051139) (w 0x2214112826d061a 0x228417c879a844b 0xc3627884f509ee 0x18543078975067d)) (q (w 0xe4413683450246 0x1b9c2bd88dd0db2 0x227c54981690de2 0x30a4442830d044a) (w 0x8443585330a6a 0x6fa112c03902a6 0x2f6440b8235079a 0x2d7211ac0470682))) (q (q (w 0x18543cd8c330962 0x161c1e68317194e 0xe40a98021102e 0x15042588a1884db) (w 0x31cc22e8a471866 0x189414f825f0ea2 0x8a412785b91602 0x1be413687e900d6)) (q (w 0x136c26e847307de 0x54c01082350246 0x9b601c886b1136 0x237447f82a90725) (w 0x8d4091826d0dc2 0x209c44d886b0072 0x8943de81530042 0x5cc07b847884db)))))) (q (q (q (q (q (w 0x116c22c812b09b6 0x251c14c85410f36 0x1aac32e86d912f6 0xe444a986a50d4e) (w 0x134c29b826d068a 0x8943de88271132 0x179c5fd40f7912e 0x5cc6198b690246)) (q (w 0xc1c65386150c1e 0x237447f83930722 0x2a4c0b486f10af6 0x3dc44a8531110a) (w 0x8943de882710d6 0x19fc18040f7912e 0x329c45c8047067e 0x29320b4c391068a))) (q (q (w 0x12c42248709193e 0x29ca136c53f0a82 0x23fc1c98169060e 0x26ac13686f111ba) (w 0x21ac01c80f7113e 0x54c01088271136 0x3de44b82250f7a 0x5a40a68ca70761)) (q (w 0x329c62741698afe 0xbac68c82ad046e 0x5d439b80750ea2 0x9b62bf87bd0072) (w 0xbb42fc858b1215 0xa9c1b580468533 0x313a154c89b193e 0xec41548ca10c7a)))) (q (q (q (w 0x9b409183050532 0x15fc0b486a50cba 0x8941c4889b10d6 0x2254298888509e2) (w 0x8444b80f7061a 0xefa0b4c03902a6 0xc6a136c715128e 0x30cc1d88a09029a)) (q (w 0x13c42eb85ab156a 0x2254298888508a6 0x11a14cc039061a 0x5841a2879b029a) (w 0x23742bd85870722 0x114c14c871704da 0x14c44428169113e 0x1ef407b830d112a))) (q (q (w 0x8444d8897044a 0x3de413803902a6 0xd140b98123008d 0x23fc1c98391060e) (w 0x328c3f4416191ba 0x16ac2d686251142 0x58438b85d302d3 0x226c2bd85871356)) (q (w 0x30cc27c861a82c3 0x18444d286b30bea 0x15540dd8b690dea 0x175c2c98451089a) (w 0x21a4435889902d2 0x30a4296888507e2 0x17c2dc81610a56 0x3dc29787bd1136))))) (q (q (q (q (w 0xe441381530042 0x2f2a0ddc7350e0e 0x1c24677822598ee 0x318c64f86f90bfa) (w 0x9b644d886b15ea 0x15545258ca71141 0xfc438381bb1976 0x227c614852d110a)) (q (w 0x17c2dc816104da 0x14ac29787bd1136 0x209c0a9802101ee 0x13343bb41bb8072) (w 0x6ea136c31d0c2a 0xe4c35488dd138e 0x1ef42dc816104da 0x8407b852f00be))) (q (q (w 0xe4413889b02a6 0xd9414e8c3e81ef 0xb41e741538452 0x255c1ef844502c3) (w 0x1fa40f48817154a 0x6ee44d886b02a6 0x22546c28b3b0595 0x1ccc40888ff128e)) (q (w 0xd9c30e879b0e6a 0x15542f385e3068a 0x163c435888516d2 0x16b42fa84b10042) (w 0x225c5348c2884db 0x16b4136852d0a62 0x6ec43581d3113e 0x12c40e780390a76)))) (q (q (q (w 0x209c6538c33154a 0x175a136c60f0bea 0x215214cc4530e22 0xa62154c0f704da) (w 0x106c47a429982d2 0xf42248ca10126 0x5bc01c804d0562 0xa6444f42cb8a72)) (q (w 0x221429588970596 0x3dc42a80390a62 0x206c39142998962 0x1a3444f8d851866) (w 0x13342a3804d0126 0x5bc21885370a96 0x291c5d942ed9852 0x227c13c81690f36))) (q (q (w 0x225c01e82cb0126 0x155417688850a5a 0xd940b7802116ae 0x1fa414c8c290962) (w 0x215429d81bb0552 0xa6630a803901ee 0xfc418686f71b49 0x14d46148897110a)) (q (w 0x6ec01085330a5e 0x31bc44a42a98072 0x9bc21b821707e2 0xa6415487bc8597) (w 0xa6607b88550a76 0x11a165c0810595 0x226c165802102f6 0xd8c1b287e882f7))))))))) (q (q (q (q (q (q (q (q (w 0xbb40bd8da485db 0x3742758bca82f7 0x6ec02386f9172a 0xb2a182c2ed1136) (w 0xb2e3a8856f08ae 0xb2e16581911b91 0x23c219817b0f79 0xd0410b826f0b2e)) (q (w 0x840b482cb0246 0x22f20bdc2ed060a 0x1ddc49387d91b76 0x30a429a803d0f7a) (w 0x5ec442852d0a62 0x266c37e83050042 0x1c5c386897311fe 0x161c4d581690ba6))) (q (q (w 0xe441382990af6 0xf020b4c0f710aa 0x1fa42c28231124a 0x6ec44d886b16ae) (w 0xe407b885517c6 0x22742ac812f0bf6 0xf4268417b82d2 0x2e3414cc52d04df)) (q (w 0x5ec2c38aa516d2 0x2f8c09781bb0bf6 0x21540b4889d0ab2 0x3de01c886b01ee) (w 0xf7c2fd829916d1 0x1564470812f154a 0x1a7a0b4c58710d6 0x21541cb826d0552)))) (q (q (q (w 0x9bc4e2889f0522 0x74414280390a9a 0x5a455285b90b0e 0x183a0b4c0f70042) (w 0x5a62c381690bf6 0x11140168a271549 0x32ec65e88170502 0xa140e881cf02d2)) (q (w 0x26140e6416981ee 0x17f41688cef18ee 0x13ec38e888482f7 0x5542dc8c29013a) (w 0x17fc48a8c330246 0xdc44a2891f0f36 0x2441a2836f04c2 0x1fa411482eb09fe))) (q (q (w 0xa6c3a8807b02f6 0x215407b828510d6 0x5ee01c8169060a 0x305a0ddc9ad1171) (w 0x1fa437c87090922 0x328452684270376 0x1e6a136c89b10d6 0xdac6198c291022)) (q (w 0x353c23f88850f7a 0x6fc04e8099008e 0x16413d82810f5a 0x15542ac856d0b72) (w 0x21ac37c82d117c6 0x1d4403d817b1136 0x2154136889f0536 0xa1401c8169060a))))) (q (q (q (q (w 0x19342ff409981ee 0xdc42b68945123e 0x13fc13d809106de 0x2643f4822905d6) (w 0xa6c0bd875100f6 0xc1442a826d113e 0x3dc142803910d6 0x2bcc42a409182d2)) (q (w 0x3dc14280390522 0xcf204cc0910042 0x32844d683bd0a8a 0x26444f89ab1ac2) (w 0xa1401c889b0fd2 0x266048816901ee 0x7544d58cef0bc5 0xbb41cb417b85a2))) (q (q (w 0x15640bd829110aa 0x244010809917c6 0xe407b828502d2 0x2460f482808073) (w 0xa0c10880750b75 0x19ca04cc1e917ca 0x14bc01e40f796d6 0x5ee27a8a9282d3)) (q (w 0x4b2136c1f50231 0x1604631412d8536 0x58214cc9650a2a 0x1af4140857507ba) (w 0x27ea0b0c58303d2 0x9ce1388273090e 0x1aea154c6070071 0x2762165c4b3096e)))) (q (q (q (w 0x80c00d824b05de 0x45c1c980c1022a 0x15645ea401b82ee 0x6e00d838e822b) (w 0x212a08bc1f31699 0x1712101c8ab027a 0x8e42d4424b92ba 0x125c0b6423987fe)) (q (w 0xbbe01186f085db 0x8dc13f820b1205 0xa6c46b8736860b 0xc361508726860f) (w 0xc5e3d387e11155 0x43218dc2911411 0x6b445a431d96d6 0x126c1f484d0835b))) (q (q (w 0xd3e30a860f042a 0x9bc24c83bb1615 0x10142bb43678c16 0x231c148886286e7) (w 0x36144d38d748763 0x1cbc67888b4877f 0xfa6079889687bb 0x7660ec81e50829)) (q (w 0xd440e6892f1689 0x26fc1b180c90476 0x7b44e081d9082a 0xc444c183130f9e) (w 0x1e434a40c985ae 0xda44c283510fe2 0xc4c3e781d90192 0xb5c18889c11306)))))) (q (q (q (q (q (w 0x17b4270870a8193 0x23dc12041cd8fee 0x79402c827b038a 0x118c0e240598546) (w 0xddc20a82a303ca 0x7662b4837b0c46 0x2732120c29d0abd 0x1f2a13dc1ad08a6)) (q (w 0x101642687a90c1a 0x105e22485e10e81 0x232c45185311111 0x13d4401441b91b2) (w 0x33dc12080648867 0x5c0cc810c886f 0xe142d783150306 0x26f402c85c903b2))) (q (q (w 0x10dc68b82a303ca 0x166064824119ee 0xed41dd826f0c29 0x74c18885cd041e) (w 0xf4086801701ae 0x27142e6418380b2 0x183c2fd84d1076a 0x60c18a820f0c2a)) (q (w 0x270420a8059007a 0x1f0403e86468307 0x1e445988430eaa 0x83c30785e70a42) (w 0xc4c18a82c103ba 0xd1406480590042 0x43406b812083a7 0x67401e818303a6)))) (q (q (q (w 0xe140c489c1082a 0x4861cb80590192 0x4840f58587069d 0x270420a8059007a) (w 0x183c2f381668243 0x48410582110622 0x105424489c1082a 0xfa446c41219382)) (q (w 0x1d5446480688307 0x87c29a88890322 0x1a40c187c080d3 0x1e7a034c03d0ef6) (w 0x19d45208755033a 0x228c29987c1112e 0x1a74341864100d2 0x1dec10f80cf0d36))) (q (q (w 0x1b245944069807a 0x106c1cb866304a6 0x6ac3aa8cf106f2 0x222404788b51086) (w 0x3cc06480210a62 0x1dec29987c1112e 0x22da067c059007a 0xe5c3cf837b02be)) (q (w 0x3cc06782af033a 0x1f044448897011e 0x1dec01085330a62 0x3244218059007a) (w 0x1a74320818283a7 0x7663bd813d065e 0xc5409981dd017d 0x6240be80810f3e))))) (q (q (q (q (w 0x22240c887551192 0x228c0ec87c10a6a 0xf403488b303a6 0x16401088b51086) (w 0x180c29240698192 0x94c07d862d083e 0x23541aa88b3116e 0x2224678879f0102)) (q (w 0x14cc29a81891146 0x1d5412f8285068a 0x18645d840bf855e 0x18b418888b70bce) (w 0x2b0c13884f103ba 0xfbc4cf89c70d06 0x94c2d1865f0cc6 0xf43bd89230306))) (q (q (w 0x1f412a825f050a 0x210c45a80bf0f82 0x1d5406480590042 0x4841a28397055e) (w 0x225c1dc88b281f7 0x228c29880cf1112 0x2fc3e0807d01f6 0xd141cb82af0eaa)) (q (w 0x32442181210042 0x22d402c803d0ef6 0x1d544648658817f 0x273c48a88b2819f) (w 0x296c45b865f12b6 0xdec12b82610252 0xabc0ce83970f3e 0x3244218021019e)))) (q (q (q (w 0xc440ee8059116a 0x1a4160831301d6 0xc4c6c38121017e 0x48405f80690582) (w 0x8403c81211226 0x2fe293806980b2 0x197409583291619 0x83439040fb8db2)) (q (w 0x1a9c4bd862101f6 0x78a090c4fb0d4a 0x1ac468f82d700ba 0xd140c1c79102fb) (w 0x1e9c1488d7b16e2 0xd141a681828313 0x2a3402583008307 0x60c1c882851ba2))) (q (q (w 0x185c0c4857f125e 0x130c23585dc8307 0x2acc2bf87c10b56 0x17d409089510c42) (w 0x1f143dc85d906be 0x1a9c07d897b0f6a 0x313a090c4fb0d4a 0x15fc6e88a8d0096)) (q (w 0x1ee410688e70f92 0x12e1c8828512e2 0x1f743fc88e70fa1 0x17dc6e887190cda) (w 0x94424785630bea 0x58c2ec8bb90c42 0x3ec32a872b02ca 0x185c303804b0256))))))) (q (q (q (q (q (q (w 0xd7c1c8820109f6 0x1bcc41b404b948a 0x156410b83ef0dda 0x21820c4c91511fa) (w 0x62442f85ad1ba2 0x188430f85ab0bea 0x5f441b418989f6 0x1cac0c4834506aa)) (q (w 0x12c40f87b501f6 0x134c303815d0242 0x214c21988588097 0xe3422f846b0e92) (w 0x20da07dc85110ba 0x124427a8d970612 0x2bd42fd8ad510b2 0x16b4430869901f6))) (q (q (w 0xf2c0b640fb8b56 0x1c2c24b847d0926 0x2052090c559147e 0x34c61b816d1002) (w 0x11cc240891901ba 0xfbc3da885d09a6 0x5cc25584de82bb 0x1a74320817d8dbe)) (q (w 0x5742f982c10666 0x20dc09e81210bf6 0x8c412c82570042 0x2aac377815d845a) (w 0x156410b83ef1552 0x3ec42f891511fa 0x12c3c984d30b56 0x1ed442e8607103e)))) (q (q (q (w 0x1ed410b815c81f7 0x2174377806b07de 0x207c2ac8aab1552 0x820aec4d30c0e) (w 0x24dc42983c3048a 0xf042c2880111c2 0x48441b85fb027a 0x108413182611736)) (q (w 0x1ac1f7815d0b46 0x15645548aab0dde 0x2174303881f09a6 0x5f20aec7b510a2) (w 0x165c383870511fe 0x4f4001817482fb 0x62403e89008313 0x14b442941898c0e))) (q (q (w 0x26cc10b817d07e2 0x5f6303881f10be 0x2843ed82d90621 0x207c0e9c1f3014a) (w 0x12a421d41d98c0e 0x764429860907e2 0x197c331899f0d92 0x20140be807502ea)) (q (w 0x4f40a588590312 0x311a0bec85f09a6 0x1fb20c4c5e306d6 0x34240c4836f1a46) (w 0x5f441b82d7022e 0x21443da80fb02ba 0x12c3038793103e 0xcdc0a2826881f7))))) (q (q (q (q (w 0xb5c269836f0d62 0x25dc02b8d0082bb 0xc4c32e8db480af 0x15c01081830d4a) (w 0x5743c385ff0246 0x3ec025861709a6 0x8202bc2d703aa 0x48c47f804709da)) (q (w 0xb0c22e8b3d0de2 0xa3c177415d89ea 0x11240108a2d0a82 0x574419804d0376) (w 0x20840eb81cf0152 0x13d4411882d0fa2 0xe042fd8dd082bb 0x16b435f83f482fb))) (q (q (w 0xbc433e84d909b6 0x116422d84b30946 0x1cd42a0853f1526 0x20b441086e10de2) (w 0x1daa0c1c4f50c0e 0xba40e38321032e 0x844868d7b0832 0x5dc0918137008e)) (q (w 0x60c46e88ff02e6 0x5743a2817d1066 0x1ec412181d7039e 0x208c41687d11042) (w 0x3ec025878f06de 0x4de30380571056 0x18d4010828b0045 0x25ec31880471772)))) (q (q (q (w 0x13c091817111ba 0x297c53086f10dd2 0x129c07e84ab149e 0x20ac27a813701f2) (w 0x90c0eb81cf01f6 0x20b43e888210f62 0x181c02b878f06de 0x36b4026404f8096)) (q (w 0x115c21c40fd83ae 0xfc403585b8826f 0x66c078415d87de 0x62630387b101e3) (w 0x1fc01082eb0e89 0x20920ebc075011e 0x3120ebc1d70a5a 0x16b418d85d307ae))) (q (q (w 0x19e40da8001044e 0x7fc334866b0cee 0x35ec020893506b2 0x198c4e38291121a) (w 0x60bb865d0d4a 0x3054418815d155d 0x14b41418115104a 0x8a440685b303ea)) (q (w 0x197c4fe80010042 0x20cc0c481d702ee 0x208c1b7804f01fa 0x1ec43e8878f105a) (w 0x134c303824300ae 0x1bba027c0fb0096 0x10ea02bcbe31976 0x1c1447f86cb1aaa)))))) (q (q (q (q (q (w 0x20c41f887230e0e 0x20bc296882500be 0x23cc11a415d8c0e 0x1214374882512f6) (w 0x35542538a4f0246 0x60c47f817702ea 0x20bc0ae882b09ea 0x1c220aec6071046)) (q (w 0xc3c2fe86f9044a 0x263462782a7177e 0x1564418815d1066 0x185c26980570aaa) (w 0x12ba0aec607105e 0x186c26a84cd0126 0x119c34c85ab0b26 0xf0c2d283c11056))) (q (q (w 0x17d42fd84b11742 0x82c6e88a8d0aee 0x1c1c39a8527020e 0xa1401186d50de2) (w 0x185c269857f189e 0x20bc3e888210f62 0x20c42aa8823105a 0x20c4c6070ab2)) (q (w 0x338c415821b01e2 0xa4401187070306 0x156441881891066 0x1f4441087b10aaa) (w 0x2a92078c607105a 0xd7449d4189899a 0x20ac0c480930002 0x1ec414880230306)))) (q (q (q (w 0x181c41687d11042 0x2e3407a8a748313 0x6244198573154a 0x3c45f181070b0e) (w 0x185c269815d0042 0x181c411882f0f62 0x23c2d3882481e3 0x320207ac021145a)) (q (w 0x161c07a81e9054e 0xe441a2880c81eb 0x1c1c41288dd079a 0x85c3a28ce300fe) (w 0xa0c4188285054a 0xc1440b85550502 0x208c417805703d2 0x185c07a883300ea))) (q (q (w 0x3e40b940578c0e 0x36bc0e382210276 0x23fc1c8835906ba 0x20aa07cc8dd12e6) (w 0x4ee07c8183033e 0x1f444108c571062 0x181c4198291105a 0x1f44410813a82bb)) (q (w 0x4ee1488607105a 0xf0416484291759 0xbd42f4814501a6 0x8ec0df85f30ff6) (w 0x33e45408801042e 0x7bc09d85b90ab2 0xa44412815d03ba 0x84516808f0112))))) (q (q (q (q (w 0x161c07a883300ae 0x20bc30b84d303f6 0xdf202bc6071046 0x165418d85d30436) (w 0x181c07c87070e2e 0x120207ac2910b5a 0xb4437c8c7705fa 0x15c5df830f0bfa)) (q (w 0x181c3d8878f01e2 0x37c381405789a6 0x1e9a078c2d7146a 0xa441b582fb1ba2) (w 0x7740f685e90366 0x28845a68217068a 0x3e616b85e30042 0x337455f8a110c25))) (q (q (w 0x7b42b6810714aa 0x178c07c8339169a 0x159416b81170ab2 0x134c027805701e2) (w 0x2d2027c0fb0096 0x34342fe86131afe 0x350202bc1ed0ada 0xb6405ac5770062)) (q (w 0x184a07cc5870622 0x161c18a80f914f2 0x15c4238cf3020e 0x181c188881c81f3) (w 0x5160508bf28277 0x1c5a0aec5e70c21 0x9542e989b30446 0x210a0c1c353050a)))) (q (q (q (w 0x1c5429689470b4a 0xa4400085d313b6 0x20742bd81830042 0x1f543d9883b0c0e) (w 0x2d42588243108a 0x181c40e82d901d6 0x57418a8dd11096 0x179c6e8884b0b5a)) (q (w 0x2124303881d0276 0x1242ca40b58ab2 0x194437e81770036 0x1bc437388dd11fe) (w 0x1f5427a81df0a7e 0x1263b688451072 0x207407c80b501f5 0x2d6269804f0c0e))) (q (q (w 0x12418f832101e9 0x211441c87d50eda 0x67c421803d0b5a 0x403e80890e8e) (w 0x8442287d50c0e 0x3ac2a283128093 0x1ecc303881d0092 0x1262ac88490aaa)) (q (w 0xa143788c230045 0x294c2a1838d08be 0x112442185fb0962 0x13407e8dd1151a) (w 0x15b401080491096 0x3e412180b503e6 0x181c40e80fb09a6 0x1ecc41d804b0f22)))))))) (q (q (q (q (q (w 0x211c42288390faa 0x1343eb4049809e 0x20ec5b9893f172a 0x2b5205aca670afe) (w 0x1f5c026845f0136 0x20ec53380b50a4e 0x27b4424409b908e 0x1bac4e385290bae)) (q (w 0x5c453040b58a7e 0x116422d8477095e 0x2240418217016a 0x8c36883930412) (w 0x1b9c1ac88dd12e6 0x13d429f89530de2 0xf0c42288390faa 0x24dc01082910ae2))) (q (q (w 0x181c40e809b1096 0x226218810e8107 0x210c041803d03bd 0x26c3d989370112) (w 0x2fca041c607103a 0x2fe4188825504ca 0x15e41e6883b06a6 0x226303881d03e6)) (q (w 0x2aa40448aab0fad 0x1852044c607103a 0x5ec42140b5899a 0x8c3b686f1016a) (w 0x1ecc41e89db048e 0xa4442288390faa 0x2aa412187d6816b 0x24dc01080b50106)))) (q (q (q (w 0x2074555809b1096 0x1a442e940838c0e 0x1f543d9829113b6 0xeaa05ac8451072) (w 0x150430d84b3096e 0x67c42184f50b4a 0x239c03e83590e8e 0x2374011894712f6)) (q (w 0x174c38b87150e1e 0x1f5441d8607103a 0x212c14888451072 0xf042fd812081eb) (w 0x168c1fc825904ae 0x16ac2d6884900d6 0x8207cc8471076 0x1ecc07c80f50112))) (q (q (w 0x16142bd809b1096 0x2aac04185870fae 0x2262698607103a 0x314c0038c1518b5) (w 0xfbc03540f583e6 0x1b3425688491aea 0x2d401180010b5a 0x3d4010829113b6)) (q (w 0x1f5c1218089107a 0x2aac041857b0b0e 0x2114024809b1096 0x1e443d987d51072) (w 0x12c303804f103a 0x24bc43f400181f6 0x263465383008047 0x8401183531066))))) (q (q (q (q (w 0xa141218297050e 0x29342fd838c8047 0xa443ab88bb1ba2 0x20b41a98021023a) (w 0x8c2ab855b10ea 0x1a2434983230716 0xa140798607058e 0x1342024c2e10402)) (q (w 0x293424d89c508d6 0x13e66d8dd1151a 0x20e0c881951191 0x1e6a044c24b14b5) (w 0x1e1c39d87610a36 0xb0407580888137 0x1f9205ac311062a 0x183404d40f98c0a))) (q (q (w 0x26e13886850c82 0x3ee1cb82fb1591 0x197a087c54f017d 0x16ac0d383d90b36) (w 0x224c27d810f0bc2 0x221c41e852f0f76 0x6843cc88850a56 0x18b2087c0bf0a5a)) (q (w 0x43c1bd85c30532 0x2fc296888d10ce 0xe141028066821f 0x153c0d083d91846) (w 0x34140d381a90042 0x3ec0878be90b92 0x219c29787bb0b9e 0x2fc2968885107a)))) (q (q (w 0x2fc2a48b0e80cf 0x13ec1668c7c81f7 0x223c07d889306aa 0x1e643068d6d0cbe) (w 0x1d3c5f48c230342 0xac415d82b70042 0x4f403382850556 0x14ac3dd883d110e)) (w 0x19e05f852f0a5a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714298),(1,710609924673056132605642268686),(2,145656971797817566969107077688709412519953),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(13,29233222134314316329596799643072931737703702249482),(14,2535548817783202240660741470543901),(15,12886425686),(16,1425454),(17,35737752182829),(20,824254950485975175),(21,70729023428980979902242951),(23,1103488573884522677),(28,1491030),(29,1646745),(30,15033811097),(32,1771099123350428106766),(33,1008911881928704047),(34,1499305),(35,8412562077157583814810),(36,26296239735153108550098962),(37,7084261361771176714269),(38,16174940333),(39,132504171708568),(40,8633724794875492786192),(41,66497856824778177679360139),(43,1022436974462861479),(44,123158255820975),(47,1058471271858659503),(49,100617327837352),(50,100617394946216),(51,1085473625552117838),(52,123158255820980),(53,15772237997),(55,71333523232276441975726225),(56,111225787599529900205940815),(57,15975272224433916600345),(59,129357461045743320324849679),(60,106115153797167),(61,96768768483463),(65,7121226926205807886385),(66,14955417426364607916704153666395979791),(67,1058452027855003821),(68,4611951758295274070038),(70,9298140900131283918875),(72,96768768680078),(73,100066162573335),(76,12323213264642600730703),(77,26255417349027553599630054752275128334),(79,2914797255920890142742),(81,7084328897073084194880),(85,16616688732437931716369072554770653190),(86,71032435610616092207415434),(88,1000285777286411091199117246489),(89,34155733468823774910734358),(90,6752255997239275806749),(91,12765583798204147130397),(93,37782879876059934434238478),(96,86448526675474818955157523),(98,3874140545991747928098),(99,32342160285471891861487630),(100,123158255853751),(101,3579082724901046591502),(102,9335151508813359055019),(103,4543690597877144389958563132596246),(104,10551929466763308425241),(106,16107970638),(111,14161469587),(112,1026919682631073959),(113,16980467894),(114,708167596529302829295919685654),(115,824254950418817166),(116,9335151511563211866289),(118,123616354638624696568184866),(119,1900739),(120,124259445203127),(122,8338856165106819391661),(123,1139536063742099609),(124,1139542662825124021),(126,132506252230829),(129,86871620378763),(131,1026940573888905384),(133,873798944165191818),(136,8855504605810728960144),(138,1058465773025312906),(139,12550856879),(140,932341341542989959),(141,10552519497145680912398),(143,9039985566143269421200),(150,111225787599529899735916561),(151,134156191023286),(152,10552519497145680912406),(155,12322933991431280402446),(159,1022417731935420554),(160,3579078225698459213853),(162,62569069307998209798430854),(163,8080547703228344787078),(164,1022419930287661190),(165,4612122917624860860447),(169,873804443132747949),(172,65893393987040002270527634),(174,15235481779),(175,37781108803954885181751310),(176,8892348570305299865769),(179,124257096310953),(180,11678245017),(181,76169927396920719559073873),(188,10551893420373029634070),(190,132504171683985),(210,15975754166773079351356),(214,1080987066072694873),(220,139101174407344),(221,1085474175374975149),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,873798944836411558),(227,14905419600110310195234),(228,1053965468308422745),(229,873793445264703622),(230,16376414429),(233,7637816838261268668480),(237,107214464712872),(239,837753100084912186),(240,15680241426590918516753),(243,37783101309056311880015901),(252,1017922379652120710),(254,8633913992795529773222),(257,8855419042361449373723),(259,702645111263797276),(262,15771877406),(265,1058442131310518414),(268,5756068766866727477337),(270,1080962878159519856),(279,8412557569709195894923),(284,1058470171138973835),(286,837765199746654346),(287,1053937981860438154),(294,1085495068646301872),(295,846779546028318867),(309,1139541010403442861),(310,113811198918791),(311,1008925627771322542),(313,747788327911460538984306098190),(316,3579078226246335963158),(317,72543814246047864993816657),(318,139103389302996),(330,981887535386157194),(340,1490999),(346,193530220519504),(350,37782326473739374294351901),(354,2535581007247792759327058047754287),(356,138554573168781),(357,123314123386405015691821122),(359,102816485187731),(362,102816619511955),(365,702630267856855070),(366,837769598330101906),(369,34156102444244244965580829),(373,842269349196734606),(374,66498779342142890883367052),(377,14094409909),(380,139102986395805),(384,9298244508216179687596),(385,123314123386407213708361757),(387,34155069282443883503108113),(388,3579082731498989117471),(389,129206442049670),(390,72846193157825370428661928),(395,4868357726707073502470844201951246),(396,102266795909178),(397,111225787599529898595065903),(398,564566249666992866259488620678),(402,1139542662825083061),(405,124259512279187),(410,9335061411529963667552),(411,103366643867787),(413,65893320177501174644793375),(417,842273747041968275),(419,1103507265045233832),(424,103366643605651),(429,1139543211641249949),(432,6368924221690545855929420603539496),(435,344405636910524068730956920114485793243288),(441,127557174747302),(449,11584825526706189361181),(451,1008923428546789520),(454,8892357580805304238225),(470,14794739153262386675778),(471,1139543210835968173),(472,9298239982621621100591),(478,1067478468093370536),(479,2914918868504595914774),(483,1012665177679264893948108488729),(487,113263121064070),(488,100066027823132),(489,9335133471322622247056),(493,38884462646547523806025379523173154863),(494,1080987069696835665),(498,1712329),(501,8634085116382599127127),(502,8560262142083443261511),(505,1288132310046334990),(507,3711960763352157328367388253741073),(510,139101979648157),(513,981897982156300426),(514,86447494099215538185011214),(515,1053962173263995018),(516,1053962173398212746),(518,76473561128674390548431036),(520,1711436585126142012),(523,71334224208541891988955166),(526,10551929455767118389273),(528,129207784546474),(530,1445717610041507888),(533,16980344893),(559,8892357580805304344770),(560,16980517057),(561,1999043),(562,1085497266461343889),(564,55311713847557664968933407),(565,8892357587952331268290),(567,1085497267669303441),(568,1026919682631073951),(570,1013423178138378409),(576,119860996235410),(580,2072745),(581,13892272158),(582,708169410360627974136431861807),(588,134155452784792),(591,6040436766),(592,1103480874954039442),(607,1139536063070961821),(608,126037084298715317290639386),(610,13577312602189237706800),(613,1026944424662892738),(619,124258706972807),(625,9298086840441269624910),(626,76171182140359338062487722),(645,139104060399829),(646,1134990677303369817),(648,1026933976819138728),(651,8412728729037172129949),(652,76171182131326297667141807),(656,8707921672960839467182),(657,86447051377357769156001904),(659,1974453),(669,1900725),(670,1562802403186245712),(674,15571116211),(683,30225137972940911122120722),(686,981871590654828571),(687,12282364079),(688,86447051553017398089875535),(702,4563995281031110533544574328234001),(708,896306371543924372040243961903),(709,16376537257),(710,32342123337929555341336607),(712,2398342468350616248334),(722,1585335794821455960),(728,13577312602188029632529),(732,15704965226),(734,1026919682966642856),(735,76473561164692741804105885),(736,1139543211641569480),(738,11585118260681968443421),(740,873804442864312489),(741,1135037413930401964),(744,4612208489316584456252),(746,100949475383920686996774982),(763,204517015191604),(767,76169411027718040785748122),(774,1288061931101593614),(791,9298212923638247186507),(793,139102986346675),(795,14942159955973048975366),(796,67707483715253095864959119),(797,15089887040847405711394),(799,11584848044703789326362),(800,3514655),(801,3547451),(802,3579064711052628901902),(804,153824247165813226898073070772647151149090),(805,3481873),(806,15167873171),(807,8412692694742863511746),(808,3547417),(809,34156102417216046910119953),(811,118759471022134),(813,3547421),(814,3383583),(816,932354536085250214),(818,14496923815),(819,15791237168294584082458),(823,842270998598467723),(824,26844250166),(825,2072792),(829,1974361),(830,14647165200672710262850),(833,3481903),(835,34155991687194967395319822),(837,114852565058373786924490781),(838,16980345020),(839,3772978839979452278384916831936566),(843,2072665),(844,16175169744),(848,13087752374),(849,80273610948675),(855,5756032712776511356943),(856,103366643867802),(857,14942313105852063088706),(858,80273610948709),(859,3394610782212584628246),(860,1080944184179867760),(861,15052993570294320398402),(862,132505111232681),(864,34155069282443883503075345),(865,12765709902292852555850),(866,34156139261164601313984526),(868,3481935),(869,3514703),(871,9335079443521531822237),(873,3449175),(875,9297807599670978142223),(876,3383643),(877,2842911),(879,3514715),(882,1053922586415644778),(886,134155586724023),(892,14094393525),(893,842269349196734603),(894,3383659),(895,32644945066125572801159182),(897,124259445129362),(900,16175005877),(901,134155586978004),(905,309519165923789313520307920956),(910,309519165923766794971609792538),(911,2292152473388911681105456876044358),(912,8855491084563197567006),(913,109412398870107956041179215),(914,684627416971264024),(915,1026919683100868776),(916,1441187618846343197),(918,1085463728604979342),(919,1080977169931051089),(920,1085468127255470222),(924,1008927827197239452),(928,8855364983771751915550),(947,264948790484262719457119920175),(959,8855306453474908422301),(965,8855301932278463569979),(966,127557241856135),(983,873798940607520785),(998,9298239962829606625341),(999,12282380423),(1001,100065759387672),(1005,864771402066083904),(1007,8855419025868774957083),(1010,9335151511563211907253),(1012,98967590600790),(1014,7158183480145871085702),(1016,1008886590141939808),(1018,64080595611984007657504902),(1019,15168413909),(1021,15168348338),(1023,1135006073687965820),(1024,15168299209),(1025,32342344757422828875407377),(1031,4169432588351825117201),(1033,7342856270845887489854323978526750),(1035,13288988841),(1036,16980312245),(1055,8634058098081557733406),(1069,96768432914478),(1083,792726998207307791),(1085,100616455315609),(1112,113261912186958),(1124,8264925050529462878257),(1125,1288072926217814033),(1126,12322934001327489499206),(1128,512565815771121345115649622159),(1129,1292601816894627896),(1131,157784281153584),(1132,1288079525166702614),(1133,37782289463144991978414094),(1134,3547457),(1136,15772483782),(1137,3383599),(1138,106664909217838),(1139,11806790006114720686140),(1140,1878051077896093722),(1141,157786428866640),(1142,3383611),(1143,2892091),(1144,8855148803293056737310),(1146,3579064711049407315990),(1148,124258102993071),(1149,124257096319111),(1150,15839617226),(1151,3547423),(1154,9335137989768072790221),(1156,100617059246215),(1158,1441214007528063023),(1159,819738701575430231),(1160,995415378242396298),(1162,15839617194),(1163,1585329197751664657),(1164,3357676757270472679438),(1165,68915929865478614002499726),(1166,1085495065290580110),(1167,873801144060690566),(1168,2914918868503522131982),(1172,139104596893867),(1173,2398346977998698528794),(1174,129206777725107),(1175,1974467),(1177,1292559484488826894),(1180,16980263090),(1181,2398346971950243561486),(1182,873798944836411561),(1183,1044959372391334082),(1184,13577312604387119996945),(1185,134156593594569),(1187,3514721),(1188,2892097),(1189,37782510941179012280967216),(1190,8855491099955487432747),(1193,3579082729848245289008),(1194,707150362641645626),(1197,3416379),(1201,1134987379708313724),(1203,100617126535338),(1204,85767947010076),(1205,16980418780),(1207,12886392896),(1208,12215107614),(1212,9335079443522806939842),(1213,3416445),(1217,106115422896301),(1219,1080963428250927248),(1220,1139542662825083057),(1221,139100838830253),(1222,128105319366710),(1223,500184299868763656465291255862),(1224,123157516910679),(1225,15033876576),(1226,132504104698031),(1227,16980394162),(1229,3383631),(1230,2892111),(1231,3416411),(1232,15772303538),(1233,138554102481008),(1234,16980443352),(1235,2744607),(1238,16174784685),(1239,103916131229862),(1240,127556637876399),(1241,100617059385486),(1242,1134992872366907451),(1243,1597606),(1248,229),(1249,102816619372691),(1250,132505715417264),(1251,3481969),(1252,1135030266030686301),(1258,12550856727),(1263,1053944579265749130),(1264,139102986608828),(1269,129207784136843),(1272,129207784038539),(1273,100617193595030),(1278,3416427),(1279,132506990543049),(1281,1080959577744744497),(1284,13577366650333239574576),(1285,7084252354570109820987),(1286,8855301946026721869968),(1287,7084401006900703273116),(1294,102816619479190),(1296,102816619511962),(1299,119310837670022),(1302,6715398548333900587023),(1305,1288077324264357913),(1306,124258908332215),(1312,26296350451642499535708185),(1313,139104597278893),(1317,13356005721448725102666),(1318,16174940336),(1325,1288061931101593622),(1327,3579082731499056414794),(1329,3579064711052628934726),(1331,132506319249577),(1333,15168348370),(1335,1292583126337929242),(1336,4169432588351825379376),(1338,129208187207880),(1339,9335151511563212128460),(1343,1589839395724034140),(1345,12765561280206010277917),(1347,4612122915974116999197),(1348,846779546229530781),(1349,12282175623),(1350,1974488),(1353,1585329197751697487),(1354,13356163207),(1357,190771777732688),(1359,4169450606599229603919),(1360,1288077325875011610),(1362,1769641),(1363,1585320400987488281),(1364,15168102569),(1365,15168102581),(1369,16376537304),(1370,16980476124),(1374,7969556451925602828336),(1375,14094360757),(1376,157240296464398),(1378,37783101295536166142435376),(1380,1999073),(1383,9335115476168116601026),(1384,1012721393541574235948121702410),(1385,134702456807590),(1387,104576695564619044209549341),(1389,175933739245628),(1390,247605237042488138627654451218),(1392,16376021075),(1394,10551947485558790660121),(1395,2072801),(1397,134155653800114),(1401,106115422879917),(1402,16175079637),(1403,3394610782210705539094),(1406,1135039063264952522),(1407,8670987639222433071242),(1408,7158129430352400441490),(1410,1445724207648178236),(1415,1139543212648267957),(1418,14020088509751939129436),(1421,1085495067505336465),(1422,12282306710),(1424,1085496717980950733),(1425,1585329197751664719),(1431,106397794988025603334725646),(1432,15168250022),(1436,29319845722916825340444701),(1437,1585335794821431325),(1438,3579082725447916797974),(1439,1139543212648243401),(1442,1135039063264878779),(1444,1135039612953690313),(1446,12550856870),(1448,8412710713539151020189),(1450,2150183021712667094620374800023562),(1451,1044959370579132584),(1452,1139544862318362829),(1454,4612122915974116933661),(1455,1998937),(1456,1085496717980852429),(1460,1044959372928204994),(1461,1026940025743884441),(1463,1441220604597854264),(1464,1441220604597854256),(1466,16980443317),(1467,139102986395829),(1470,16175005865),(1472,119310502117542),(1475,1441187618846277661),(1476,119310837670039),(1478,15772360905),(1479,279803768724232382397687652426),(1480,8891893646813913686075),(1482,1769653),(1483,3579082731498653745226),(1485,1058449279075934381),(1488,1135039612953764041),(1490,139104597016685),(1493,1288077325875011598),(1495,14020088505352482938909),(1496,13577902622674797863020),(1499,123615100291544634567647238),(1501,1441187618846318617),(1502,102816485294234),(1503,819754099772031030),(1504,15168381141),(1507,15772360917),(1509,119861331779730),(1511,1013409982253105206),(1512,8633913992245169733770),(1513,127558516859049),(1514,8670987648019868237962),(1515,4169401058206027431950),(1517,932341891634348177),(1518,139101174358189),(1519,8670996654669367443650),(1521,15168135349),(1524,927840490828922958),(1525,1288079523287638030),(1529,873796744135131270),(1530,1017928976990388370),(1532,12282355862),(1538,67707557569739948162424879),(1540,76473561110659443088392348),(1542,16376463449),(1544,132504104689837),(1545,11142189231282564939793),(1546,15167774855),(1549,16175087782),(1553,927828394320977935),(1554,13577312602188029493265),(1555,1085496717980573866),(1556,14631223386),(1557,7600896314770914394139),(1558,8855274911783164182555),(1559,15033172023),(1560,554652147894093435380882333750),(1561,16912924796),(1568,7158183480145401471149),(1569,128104850071694),(1570,810742502202261534),(1571,864790096045736000),(1572,824256600088977543),(1573,58035191638054383008211008),(1574,1135037413930442924),(1576,102816283992218),(1577,124258639724678),(1578,15772205222),(1579,15772483750),(1580,121510666330258),(1581,6862977020473640075402),(1584,8264857502583775559738),(1585,72846340947976033335263408),(1589,12322906976431257542726),(1593,16980476092),(1594,9335151511563211866284),(1595,134153036587155),(1597,1058470170803527855),(1598,126037084298715869127082010),(1601,123709286932626),(1602,792729753027223687),(1603,96768768532615),(1608,1085496717980590253),(1611,130303873360038),(1612,8707921672962785788108),(1614,139101174456496),(1616,16175169712),(1619,2072808),(1620,2072817),(1624,1139544860908757149),(1626,13355929156955920621615),(1628,8043735295270669844679),(1629,15168037033),(1630,8375632554165831827623),(1631,1769673),(1635,60150922525369571753476231),(1636,67707852726712808970059920),(1637,123159866613912),(1638,1115127105272613118710286232465629873531076614),(1640,9298086833846011830353),(1641,7600761199081552486428),(1642,8744810635517526139046),(1644,129207985979598),(1647,12282093703),(1648,100616455315603),(1649,13356005721448725102634),(1650,869281595943796752),(1654,7158160955549053763722),(1655,15570804917),(1656,8265069165717538734161),(1657,12282405030),(1658,12282380463),(1659,12282405039),(1661,37783101309056312416796689),(1662,12765628834200420999194),(1663,13355924648408021327914),(1668,12550856873),(1670,124806650757288),(1673,106115422871725),(1679,103366643867818),(1681,12550856839),(1682,8412557571358731853959),(1686,16980353237),(1689,1657454962584387632),(1691,9298240006267967250602),(1698,70729023428980979902259366),(1699,66195846802871445708161179),(1700,10604068894),(1703,1139513522210095258),(1704,120409946644614),(1705,810742502202212376),(1708,8265123242997524987979),(1710,981870484633411611),(1713,139100301918376),(1714,1008905284121591904),(1715,711654509138894875),(1717,837756402310529047),(1722,12322780866295170981919),(1725,1441214007528095791),(1729,2914801762269296582678),(1741,130304410247341),(1745,100616455266439),(1749,123315045737123898500644930),(1765,70729798237268071574225031),(1768,1999089),(1770,15772016809),(1773,9298244509318241452203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22435b82c115c1 0x3cc451879f1392 0xdd43bf40bf916e 0x3024696862a81f7) (w 0x225c07d80bf06ee 0x17f429a85310f82 0x1e442188890ef6 0x1640348021007a)) (q (w 0x324033c06701aa 0x153406440bf81aa 0x2fc6088b4d0cca 0xe9c51a406780ce) (w 0xd4405fc1bf0386 0x15a41de410f9a3e 0x48665a88c2823b 0x4ee2958cf50079))) (q (q (w 0x3f20b8c231184d 0xcdc08740fd925e 0x5ee49781ba821f 0x3920c1c0ef16d1) (w 0x3bc49f40e582de 0x6ce0ed891a8313 0x5f20dac1b716a9 0xa9c0b0417d925e)) (q (w 0x6de27a871282c3 0x5d2002c8030009 0x1f603e828f11ae 0x31320ddc57f0601) (w 0x5f66508a4d02fa 0x75e1b8836d1a19 0x31ca0ecc1570cdd 0x75c1e0862b0852)))) (q (q (q (w 0x78e2fc85870b0a 0x1e7a0f5c1d70c55 0x1bfc3d941ef8266 0x248425488e883f7) (w 0x336400841ff8cbe 0x1b5c3e540ad815a 0x8262448064840b 0x1fc0ba852b0fbd)) (q (w 0x1f2403381a90eba 0x444639421b832a 0x43406f89a08223 0xcc4160894d0626) (w 0x7cc4ad80210b8a 0xd5405a865f03ee 0x158446387c9185a 0x69c03387a71096))) (q (q (w 0x832110c1a1032a 0x153455e4223832a 0xd543d782230e42 0x6543c387cb0f72) (w 0x18a111c2210342 0x11d4031c55f053a 0x896033843119ea 0x26c2bd81dd06e5)) (q (w 0x894010829307ee 0x69c218822300fe 0x115c0d081a9032a 0x8204dc0670442) (w 0x20ec3d784570afa 0x19c0ca87b30442 0x33d42e480628443 0x18e04d883b0442))))) (q (q (q (q (w 0xc4c29581030229 0xcc413982c1042e 0x198c4ad86830b8a 0x84611860d0cbe) (w 0xd5405a81dd03e6 0x1d1c3af8ce50252 0x19c21880630e76 0x6a40ca81a70a72)) (q (w 0x21c03240638342 0x7b45648b45005e 0x1d4a043c063169a 0x19c3ad80bb0a56) (w 0x1d0c61180870ebe 0x19c218873b19ca 0x6840d481950a72 0x21e0318b4d03e6))) (q (q (w 0x47c16b898300c9 0x2d340f981ed0c1e 0x1c34612821a8137 0x9c434288e30c82) (w 0x15ec04381dd0342 0x7cc0108c230136 0x6540d48063169a 0x192043c0670862)) (q (w 0x26e579839706c6 0x7b404d8285010d 0x442031c063169a 0x18c24481a9072a) (w 0x1943028ac8810f 0x18c244808717ba 0x6e41bd8208810f 0x18e0318087072e)))) (q (q (q (w 0x21e3aa88c91825 0x2ec205ac06300b1 0x123433189c7174a 0xf4c2c28191081a) (w 0x27043028b7506ee 0x210c43988b500ce 0x18c05a802100f2 0x32205dc06300d2)) (q (w 0x2ee05d80c980c6 0x57c3cf80fb00d1 0x210c07587c1011e 0x2d3418a810b0582) (w 0x22dc43980670622 0x2ec031802100f2 0x155c16f806881f7 0x674421879f0b8a))) (q (q (w 0xa3432f809b12b6 0x360c0bb82850512 0x4243e0808f019e 0x2f416c831301d6) (w 0x7740f681f70fe2 0x22d445788b701f6 0x19c17f802100f2 0x26e05a80bb00c6)) (q (w 0x1e7a05ac45303cd 0x3ac0ce8ce50112 0xc4418a81910582 0x2265a688430152) (w 0x22dc044898700d1 0x18c05d802100f2 0xe5c4d780688113 0x18c02c80630112)))))) (q (q (q (q (q (w 0x10e41e188e080b3 0x1a1434386cb0af6 0x33c41ed80870102 0x77421888c90eaa) (w 0x1e445b88b500ce 0x2ec02c81f30042 0x24cc306406980c6 0x19c0c887c1011e)) (q (w 0x6743cf884303ba 0x7cc010807900d2 0xc4a040c06300b2 0x256c2e282c10206) (w 0x68c047860d0cbe 0x19c04080830f82 0x1e7c42188b7116a 0x1e404d8069033a))) (q (q (w 0x2ec02c81f30042 0x6ea02cc0c900c6 0x149c0324063935a 0x19e02c82b1056e) (w 0xe5c031c92f00c5 0x16602c846100ce 0x12e428684f50ef1 0x2f4a033c5430a82)) (q (w 0x1a664880ad0b06 0x1e64f88d3704fd 0x2065ea89eb0681 0x2314456858d1099) (w 0x1ed2041c8930f96 0x1efc3d987cb1296 0x22609e8cfc810f 0x168204dc22d0229)))) (q (q (q (w 0x2a4a054c42d0846 0x27ac0ad40bb933a 0x1e603c8bd48193 0x33e5e8822b0505) (w 0x213446283f11231 0x3ee44987cb115a 0x426004800f014d 0x1c9a085c62f1159)) (q (w 0x265c3468ab504c2 0x456224804c8223 0x47e34682611569 0x5ca0adc21f19fd) (w 0x1cf2089c38f0226 0x21c3da87c90536 0x57e1528c84810f 0x24f418882110a89))) (q (q (w 0x224a0cac1e50752 0x32f46a241b989ea 0x232c3aa41bb839e 0xd8c63b81588413) (w 0x94140415985a2 0xd7c4264025804e 0x32c2013c9b50f22 0x6e4443421b8c02)) (q (w 0x886153830c8373 0x16a2111c8d10505 0xe2112c5a1023a 0x185200fc01f00b2) (w 0x2a9411242278996 0xa9c35e42358ab2 0x17f4555812e8477 0x37406d89388483))))) (q (q (q (q (w 0x118c32785f081b7 0x1fd206ec6010c66 0x343400a81db0ff6 0x37400887270016) (w 0x150c2278daa81bb 0xa9462241db8a7e 0x1b6c5724245853e 0x1d143298830848f)) (q (w 0xcf2125c8330f1e 0xdb41688325019a 0x15ec01b83ec819b 0x1b242d880af026e) (w 0xa6c22b89c70c96 0x4ac6b38790806f 0x2a32057cd5d1082 0x23c42d4251899a))) (q (q (w 0xd2c473425380ea 0x7c29688b084b3 0x181c1258c2884c7 0x179c040424b92e2) (w 0x115c4a04081867a 0x30c1728adc84cb 0x58c1c783910492 0x30e32d88dd02ca)) (q (w 0xd2c3af84bf0e75 0x1d243a68759069a 0x1d420b1c34500b2 0x5340a187530002) (w 0x31cc3af835f0e76 0x34243588d1f023a 0x1643a481630e8e 0x109c526411d868a)))) (q (q (q (w 0x114c53141639942 0x92628f89e082cb 0x1262134cad10595 0x17e407b86730996) (w 0x2f1c5c683c081ef 0x14b4021802084e3 0x7dc02c8035014a 0xa144074035879a)) (q (w 0x216401084b9190e 0x21842bd852d0086 0x2a2c3b7878d0afe 0x2a2c01f803500b2) (w 0x1d243c685870b0a 0x45c5e8403580b2 0x25c29680430042 0x7dc1e68c55006a))) (q (q (w 0xd602c87db10aa 0x2a01fc13d09bd 0x348c62d800b9382 0x25e05281f1000e) (w 0x25c0738ced0361 0x1c004800d00b2 0x167c26b4097814a 0x16415f80b9088e)) (q (w 0x74405282810232 0x6c205cc1f1152a 0x316c02c80b90e5a 0x33b405281f117a2) (w 0x1c004800d012e 0x25e0f88da31a46 0x1f241018a330f05 0x2e62bf878c814b))))))) (q (q (q (q (q (q (w 0x179c1dd826f0c21 0x111c29887cf080e 0x31542bd8a710892 0xf343c684d70b0a) (w 0x2401a829103ee 0x14e404b8021000e 0x13c4215807681cf 0x29418486410006)) (q (w 0x25c54588b50042 0x1c004803505fe 0xf3462a88c31096 0x5bc455801f03ee) (w 0x14b405c8d230406 0x14b40a588b48007 0x212c00f8003118e 0xe05c88ab1a46))) (q (q (w 0x2e400185350f91 0x337c29884b101ce 0x301456288b68007 0x11240018843116a) (w 0xd9c1dd8407088e 0x372c66f84d10042 0x1614006852d1516 0x348c3c685670af6)) (q (w 0x2405c8531006a 0xf340fb8c55000e 0x7dc0ae83108007 0x28ca001c00309ae) (w 0xd63c287cb011a 0x29c203bc1fb0f8d 0x74450640978522 0x24344a48b22814b)))) (q (q (q (w 0x39e27285a28173 0x4660708d0d1835 0x1f6a090c6fd0241 0x1ad435186e5058a) (w 0x1c0a0aec9630d72 0x2eec05541f1859a 0x39c69b85188157 0x14ac01e41fb846e)) (q (w 0x73c10781fc8407 0x1342bf8188846f 0x9ce0828bf884df 0x62213fc57f1bb5) (w 0x6262bf8a4d049a 0x26c40f98bdb079d 0x269c04c407b80f6 0x97c48a40999196))) (q (q (w 0x157c10885bd188e 0x16442e8c57059a 0x1644028cf503e6 0x1640e98804849b) (w 0x97e02c8c4a83a7 0x33d42af82cd0441 0x164402885d0443 0x115c04c87b48507)) (q (w 0x3ac141886110a6 0x97c2af827717f2 0x20143a481d303e6 0x14ac42b409980b2) (w 0x218c2d686c50146 0x28e430885f15ce 0x4dc48b84a510a9 0x198c32e86c90dce))))) (q (q (q (q (w 0x311c05188591196 0x1ebc16680eb0132 0x218422b8cf517f2 0x214c12f87b50506) (w 0x20140f9885103a6 0x26602c8749049a 0x28e2188b890c25 0x184c43184b119f5)) (q (w 0x1643a48859194e 0x33d42f380a301aa 0x59c4f982111362 0x93442f8861057e) (w 0xa0414289b304aa 0x16440281f30132 0xa9c2938c468147 0xa044d982550146))) (q (q (w 0x16440281f30132 0x311c29382be8133 0x6540b340a380b2 0xa044d982550146) (w 0x20140f9809900ea 0x33dc623409980b2 0x164402829f054a 0x164402855f0132)) (q (w 0x15645908bde8133 0x267c25184d88147 0x1fc41241678d8e 0xe9463d41958e8a) (w 0x262c64e41d38752 0x38c63a424d86d2 0x9341b480590bf2 0x15ac1a3424d88c2)))) (q (q (q (w 0x9de2a68aa484bf 0xa0e02687090231 0x2b9c42b804b10c5 0x262144c8550a56) (w 0xa364b780438086 0x2212144c7930512 0x224c44387990096 0x843988750851f)) (q (w 0x1d4047807f113e 0xe444e80c70e3a 0x4ac025835f09f6 0xa0467985bc818f) (w 0x8423a81f31366 0xa4e2968075011e 0x228414981ff17d5 0x31c4608c330216))) (q (q (w 0x31e573852b0256 0xa1418b8251009d 0x4ae1af839111ce 0x1a9432e83f30235) (w 0x21bc45682930256 0xa2406388a71852 0x14b42958ae7051e 0x24642548920818f)) (q (w 0xfc43c7855d0526 0x1ea43d286070002 0x31c3d1879b0f3a 0x2b9c295852d051e) (w 0x1efc02587ca818f 0x31c08dc7870f7a 0x46a063cae70a56 0x5d208dcae70a56)))))) (q (q (q (q (q (w 0x12c3d3412b8526 0x35ec0c483b11156 0xe44142855f0042 0xa3c095865d0d4a) (w 0x9c00f852d19b2 0x3c40578ae70512 0x46c29580c70ab2 0x1e61168078815f)) (q (w 0x2f8c0b88583020d 0x12c3c740c78ab2 0xe43038c331852 0x12e2958ae7015e) (w 0x19cc08885870305 0x2be2fc81cd12d6 0x7ac31485c701ed 0x15941d48d0d03ae))) (q (q (w 0x157c166824481ef 0x27429b411199ea 0xa7c0d9409d807a 0xd94025411b854a) (w 0x8c4040852f06de 0x1442040c52b0a5a 0x3c401c412b8a5a 0xd341974171803e)) (q (w 0xd341984189827a 0x7ae2ac824083af 0x26520ffc78b1095 0x18e23082ab00c6) (w 0x14a002c0051049 0x1cac30e405380ba 0x2094618898c80bb 0x8c622d8648845b)))) (q (q (q (w 0x20c441985d51049 0x94625c88ea848b 0x15640e6428f81a2 0xa6623985ec852f) (w 0x16b45b8834d1609 0xa6e2fa85f9106a 0x66c1a280930d81 0x20a214ec51d0d1a)) (q (w 0xd34183813d0a56 0x20d2155c18b0f62 0x62c3d882ab053a 0x20945e7819f0e8a) (w 0xa7640e88330a5a 0xd340b186a515b5 0x170446588350cba 0x132c26180930a2e))) (q (q (w 0x208c41784cd0992 0x20943d8819f0e8a 0x207440f8a8d0316 0xa7629681a1053a) (w 0xa72155c54d1519 0x441a42af85f2 0xc9c2958829055e 0x62c01c81a1053a)) (q (w 0x15442a98036853b 0x232c14e86630a2e 0x14b441281950126 0x66c40f82ab1066) (w 0x20bc0cf87450342 0xde0c587b11046 0x228a0d0c55903f5 0x16144d241ef83de))))) (q (q (q (q (w 0xa761ef8b8083f7 0x1092069c0d30be5 0x250a155cd7b0522 0x16d456785f9167e) (w 0xac61568162855f 0x271c03885ad0821 0xade374897b0dd6 0x6ca15fc2ad1499)) (q (w 0x2a7c10e41b39886 0x12c42d58be91aca 0x189c521857b0b0e 0x87624c860f0c22) (w 0xb0e45b8cd10a81 0xf020c6c18d0149 0x29341c3892f02c6 0x2a3413d4163938a))) (q (q (w 0xacc027427b8962 0x282c43142c7925e 0x125430842cb804e 0x3642988bcb0902) (w 0x236409e8a6e81b3 0xb86451884305bf 0x9e1658027106d 0xb2e41482df1039)) (q (w 0x1dc43be82c50edd 0x12e40e481df0a1a 0x139c62c42e5835a 0xbbe4e083c085d3) (w 0x11aa178c9c112f1 0x270400a42f59382 0x464e08010802b 0x2daa17cc9c116a1)))) (q (q (q (w 0x270436742fd9382 0xc164e0845e8603 0x3492183c9c118c5 0x2704567430d9382) (w 0xc5e4e084be861f 0x11a191c9c108e1 0x270411740479382 0xca64e08516845f)) (q (w 0x41a197c9c10719 0x270402f41079382 0xcc64e085bc80bf 0x78a070c9c101c1) (w 0x270418e41e39382 0x89e4e08226863b 0x9c206ec9c101b9 0x270408c42719382))) (q (q (w 0x31e4e080c68233 0x46a095c9c10255 0x2704149411b9382 0x8864e082208527) (w 0x28a141c9c10505 0x270415740a39382 0x6ce4e081b2855f 0x264a0b1c9c102c5)) (q (w 0x164154433380b2 0x1be14f806e8553 0x33541a582ab0041 0x16ac421805910b2) (w 0x1fdc2b689910f3e 0x262418082ef112e 0x15ec2bf8585116a 0x31cc2148873194e)))))))) (q (q (q (q (q (q (q (w 0xaa43d842ab8d1a 0xc345a642a980b2 0xce63038868861b 0x9c219ec4490505) (w 0xfa1a3c55916c2 0x1b0a01fc39f073a 0x1d2a1a7c39f073a 0x2ec46641938326)) (q (w 0xe6c278850910e2 0x38c0d040bb873a 0x4cc0c587948343 0x10d422b81928267) (w 0x14c4432418b8d92 0x16ac05d8ab48327 0xe8452585931102 0x21c446686c713fa))) (q (q (w 0x2ee1cd839d0a56 0x2cc4177847b14d5 0xfec20086a303ee 0xcac5548aab044a) (w 0x64c05d88790ab2 0x21f419c88210732 0x1dc407983be8177 0xe741cd88070406)) (q (w 0x21a4110853110ca 0x208429987b70176 0xd1c05140bb8672 0xd3c27a8a9a8147) (w 0xa0c07e844910e2 0x26945be88810232 0x2ec436857f0a4e 0xe7c1ce8b968327)))) (q (q (q (w 0x2c00886a28443 0x1e5410d835b002a 0x13c427a84f71102 0xe6417a88710442) (w 0x1a6422480bb10da 0x9c45e38a670b6e 0xce441083990ab2 0x1bf402e40158326)) (q (w 0x201c1a68cb50bea 0x342411d88391ba2 0x1a6402685ab0232 0x16442783a10a4e) (w 0x21e444083391042 0x13d429e4015802a 0x2bd417a405d869e 0x54224805d10e2))) (q (q (w 0x2ec43683991102 0x5665481930962 0x298a02ecbc10e15 0xe6c43884530972) (w 0x1dc400a887d073a 0xa4c29787b68327 0x1b2c466843b10e2 0x156443c8a4b0e0a)) (q (w 0x20841d0839d0736 0x88600a887d0672 0x64c29b81050625 0x10c4110888115ce) (w 0x2084078886905ae 0xc4a082c0bb0672 0x219416b893901b2 0x88608283391042))))) (q (q (q (q (w 0x14d411080011101 0x164434810510ca 0x208419380bb10da 0x110c62d41058672) (w 0x2aac1128239020e 0x7cc2ac8dd511f2 0x1d448c87b68443 0x8e63518bd119c2)) (q (w 0x2ec436839f073a 0x208400181051072 0x8ac008423b8672 0x2aac11d80a11366) (w 0xce441081f31552 0x12bc0d98c0c8023 0x1b4c07582cd0bce 0x16643808bf919ea))) (q (q (w 0x2844d982170456 0xe7c1d0839d0736 0x4411c83391042 0xe740f9822110f2) (w 0x20e405d886d073e 0xce44108003020a 0x14d43db401190d2 0x166438286df007e)) (q (w 0x20e41d0839d043e 0x28605d886d020a 0x1a8c17782d90ff5 0x2aa411283ff07f2) (w 0x21e42ac8aab1002 0xc00888070142 0x219419c88210732 0x220410b81d68023)))) (q (q (q (w 0x1644278ae71366 0x21c43708643027a 0x201c00a887d119a 0xfc36e86c91aea) (w 0x41441c80bb10da 0x20841ce839b0022 0x6140c940a18672 0x267c05b879510d2)) (q (w 0xe6c43888cd0d8e 0x41441c839f073a 0x21f400880bb10da 0x2de05087b7002a) (w 0x20e405d813310d9 0x2dc05087b7020a 0x137c0c586dc8327 0x2843db80b70326))) (q (q (w 0x21b41cf839d0736 0x5443e80110176 0xe7c09984de8143 0x1b1c4cf803f0f6e) (w 0x4405080750876 0x2ec436839d0736 0x59201fc1051072 0x21c41a788810d2e)) (q (w 0x10ec363899f007e 0x21f400880a100ea 0xe6c05d886d002a 0xd2c1c14011873a) (w 0x97c04082dc802b 0x1564097870305ee 0x7dc00488e1041e 0x24b4381403f98aa)))))) (q (q (q (q (q (w 0x2b2050c55917ea 0x284007809b03d6 0x15640fc852d00be 0xfc62a88e1041e) (w 0x1934069816c80bf 0x6fc054852105b2 0xe9420189110b3a 0x26e0788aff17aa)) (q (w 0x28664182e905d9 0x2a60b6819b0941 0x17b405485850651 0x18461380e70142) (w 0x7c411280e100aa 0x26c009800f13d6 0x14bc2968ae70096 0xfc470820f0ab2))) (q (q (w 0x315402f81f300b2 0x1fec16c81bc807f 0x108411340558766 0x108417783e10ab2) (w 0x17e01f83a30ab2 0x14bc064816d0095 0x125c37682c900b2 0x19cc073847d125a)) (q (w 0x245457a8a6b0bf6 0xfc1d1842104e2 0x156402f87f70ff6 0xf241fc82ee80bf) (w 0x182c53a40618746 0xfc2ac8cb90bda 0x240198cc68143 0x32e41e780810be6)))) (q (q (q (w 0x90455281070e16 0x26050803f0ab2 0x15640308c99076a 0x3262030c8fd007e) (w 0x156403083bb0a5a 0x31c1408afe80c3 0x1c60a80330bb6 0xedc01f83cf14ea)) (q (w 0x2b9c1dd8afd0a5a 0x156402f80610b3a 0x8f2004c0090067 0x2d5c38180f1001e) (w 0x1c2c105827504be 0x2cc41f08afd060e 0xfc1d18559076a 0x18412d859d15ce))) (q (q (w 0x22019c03300be 0x46a004c0330a5a 0xce03a8253177a 0x30a201fc32f0bc1) (w 0x161c62b4045808a 0x19940bf828080bf 0x375401e4061839e 0x2860f2887a8103)) (q (w 0x1c2c10881e3046d 0x17e465384c708c6 0x9451340a98ce6 0x161c0f48817042a) (w 0x9601e853500c2 0x2d743a287d10009 0x181c14685b909ea 0x2f4419389911866))))) (q (q (q (q (w 0x205c5138007005a 0x4425880390a6a 0xa8c15282110c2a 0x2a401282850416) (w 0xf402280a10102 0x414d8832800b 0x30cc303828d0b72 0x32ec2f38cf50072)) (q (w 0xa9c15182110c1e 0x205a012c045050a 0x2a401281e90cc2 0x160028537007a) (w 0x12012c8f1010d 0x12a002c03d1baa 0x1429781a70336 0x161c0f68372800b))) (q (q (w 0x1865e0827c805b 0x181c61985a51055 0xf8c4ff40818072 0x17ec58a84d11066) (w 0x183c2e588310bea 0x1ba44bd858704e2 0x208c41a84f50b4a 0x332c25881cf1056)) (q (w 0x1402280390c0e 0xc72022c48904ee 0x14d4001831101ae 0x3bc01681ed163a) (w 0x9dc66580450b0e 0x1b9a002caa5000a 0x14fc2aa85590242 0x92427885ab04fa)))) (q (q (q (w 0x1e2c463868d18e6 0xd142698389069a 0x231c0a18000808b 0x8fc12d8c730f9a) (w 0x1ac40788d1f0ab2 0xe243038833066e 0x212c1a284d3113e 0x22d40d68267008a)) (q (w 0x19cc41a40458a72 0x16e41f8816709ea 0x21e01c84b10c0e 0x1294122833d18d5) (w 0xe425886070b72 0x14cc0028535010e 0x1a403c8322810f 0x14d4071855903d6))) (q (q (w 0x21c034c533000a 0xe4297899080f3 0x14bc03c8990810f 0x243c04340798072) (w 0x1e601c807902d2 0x1e401c85351161 0x1e42998c2880f3 0x21e20582ee80f3)) (q (w 0x14da050ccbf05dd 0xdbc08340a9830a 0x1692056c7ed06d6 0xb9445d836111de) (w 0x157c0108d7b129a 0x2dc414282010046 0x14e402c82ff16de 0x9ea05bc34d064e))))))) (q (q (q (q (q (q (w 0x14fc03387210a6a 0x1aac4bd89470c42 0xc245c880b70d4e 0xa3427a84d3069a) (w 0x19a05bc0590a72 0x19e29c853f04f6 0x2ee00f8617016d 0x239c05d8dd11095)) (q (w 0x13d430f85f508c6 0x237429c80590086 0x2ee374897b0de2 0x41c224804d1095) (w 0x12a455f8c6b02ca 0x20f41f884d908e6 0x77c0008535000a 0x7c05d834d1092))) (q (q (w 0x16402184f509a6 0x1b9c36c899b0a72 0xcdc14a86b08177 0x15a063c4d3068a) (w 0x48c5a6805798a2 0xb5c07880c718fa 0x13d426986e90176 0x1ddc25e83ac8177)) (q (w 0x31e00888990ce2 0x185c06380b70001 0x9ec29a83d505fe 0x112414181ad08b2) (w 0x14fc25884d3000a 0x14e402c80bb0a82 0x48c63e40b789ea 0xb5c5cd8c51068a)))) (q (q (q (w 0x71414285908177 0x181c41581f30132 0x7c439803d04ce 0x1f043cf884300fe) (w 0x14c444487550a66 0x5442940c78a56 0x209418980590582 0x190c52d8aa101d6)) (q (w 0x241417e40c991fe 0x14fc44984f1151a 0xad4224867b1676 0x138a069c8670f32) (w 0x150c2a084b10ce6 0x32437880d307ba 0x127c41e87991856 0x14cc00f853109a6))) (q (q (w 0xb6a064c0c70a56 0x34e10285050d5e 0x12c433984a50872 0x14c41ee85430a82) (w 0x39e366852b0a66 0x5ac077c6cd165d 0x2d6417e410581a6 0x4142fc867308c6)) (q (w 0x39c299853109e2 0x41600f80c70192 0x206400c82a1075d 0xb9c2fb401996fa) (w 0xb0c1aa801d0c3e 0x1d5c359871b0032 0x112c3a3873d0e7e 0x12cc2248cd308aa))))) (q (q (q (q (w 0x14fc2a084b1096e 0x14c439a80e7020a 0x14ac01e8533003e 0x39e00880c9018e) (w 0x2a8407583130329 0x4a452d860d0582 0x1cf439f8757003a 0x334c22a8cd10e8e)) (q (w 0x9a42a1401d8022 0x1e443c481750272 0x141416d85010f42 0x742a080d3080a) (w 0x31c299801f0a62 0x4407388ff0192 0x31c34b8542803b 0xbc448240d3803a))) (q (q (w 0x643a684cf05fa 0x34c224872f08aa 0x14ac01e8531003a 0x5200cc0c9018e) (w 0x16418987490582 0x183455080eb032a 0x1cf439d812914b6 0x2fe440e40158e8e)) (q (w 0x232c5d5860d01d6 0xa145c3401d80fe 0x25c413380990abe 0x1ecc295803d0a66) (w 0x2374064803d003a 0x1bc447f8643002a 0x14cc00f852b0032 0x2fe43c7401d8a62)))) (q (q (q (w 0x1fc4658bab01d6 0x190c00a801d12d2 0x32400c86f111fe 0x7c29884d3007a) (w 0x6ac00ac52b0a66 0x46200cc5330a56 0x29342bf82b916ea 0xc84076401d809a)) (q (w 0x1ca45dd8a410722 0x9c1c88862818f 0x268c5268b1b050a 0x7fc06340c9803a) (w 0xc0c41980590086 0x14ac06487f91176 0x113c22984490032 0x1b9c59d853f0d4a))) (q (q (w 0x4400f86070cba 0x1d0465487ca818f 0x2132064c5330a62 0x324063884b003a) (w 0x6432e86e71676 0x8200ec4530892 0x7c3d980d1057e 0xaec4a987b4818f)) (q (w 0x2ebc2d58417050a 0x2cec1aa86e912f6 0x31c20e80c90a0a 0x14cc298801d0a46) (w 0x114c2248019003e 0x1e941578026803b 0x23c020821f1276 0xaec15687930042)))))) (q (q (q (q (q (w 0x1e9c0798a4d050a 0x744b487910f2e 0x112400c801f09a6 0x2c3c3c0401d88a6) (w 0x24ac10f878509e2 0x354c1a58b5d1672 0xae4159876f0042 0x32614282bb055a)) (q (w 0x1d8c3c18129149a 0x114c00e876d0ec2 0x7600c85330892 0x16410b863f0edd) (w 0x1834064809304a6 0x1d843b1812914b6 0x32600c85330eda 0x1ed2027c7b9009d))) (q (q (w 0x13c14282bb170e 0x1bc447f88dd083a 0x1ec18c404f8a86 0x11b4010857f055a) (w 0x14cc3d980c7051e 0x190c0648019003e 0x742a186f111fe 0x1cb40f983d080f7)) (q (w 0xa3c0bb802100ea 0x1ec027896901e6 0x7c29984d30192 0x1bc432188ff0032) (w 0x2c200cc01d0a86 0x6c1a4808b0c6e 0x5dc09a81391776 0x23d4147809911ce)))) (q (q (q (w 0x1e243cb878f01e6 0x134c4b487a10f22 0x194447f88dd003e 0x13e00885430de2) (w 0x1ee02c82590085 0x2c620e87b912e2 0x22c00d83571999 0x10c4738125024e)) (q (w 0x207447a817700b2 0x1ecc3ea883b1ad6 0x14ac02780b1108a 0x7c303865111ba) (w 0x150c37888ff0a66 0x1ec3b540438022 0x10c3b9876d0ec2 0x23fc00c85230c0e))) (q (q (w 0x742a186f111ba 0x6600f852b0a66 0x7630a820f1699 0x10e4198607113d) (w 0xe441c7820106c1 0xc4a027c8dd0c86 0x10e021810105b2 0x1aca03dc0110cf9)) (q (w 0x4435d40b18022 0x3260088bb6818f 0xb12069c0111b55 0x4404240e78022) (w 0x6e008801a810b 0x76a076c0110461 0x4405541018022 0x12e297804a8023))))) (q (q (q (q (w 0x6ea055c46101f1 0xac0fe40f983a2 0x33630080cc8057 0x218c3af807d0f95) (w 0x30cc347883280fb 0x416303896f0b72 0x79c41541218072 0x20c440e878f106a)) (q (w 0x1342938118824b 0x112422988c7005a 0x8c1c841199126 0x22c19080110692) (w 0x23fc32881770036 0x23d4378813911ba 0x143407981190a86 0x1ff445f82ff0f0a))) (q (q (w 0x218c193801f1126 0xb34198401180b2 0x26cc016855f0276 0x1d4560401b8406) (w 0x8e101801b17f2 0x271c2bd84c51345 0x354414286631362 0x242401d855f0046)) (q (w 0x22dc29987cb1126 0x3742011c2030a56 0xb402687ff005e 0xa3c0598449118e) (w 0x3cc42681170042 0x8c3c2850d0022 0x1f2c45088831866 0x22dc29888930a66)))) (q (q (q (w 0x23449040118a56 0x37c5e540238216 0x14da017cb95157e 0xe441d8846508de) (w 0x258c32e81570d4a 0xc4c075834302e6 0x17fc091807d1a46 0xdbc12b826104ba)) (q (w 0x16443182d703aa 0x1f61a2802102de 0x364008804b0a6d 0x1ffc17d836b0be2) (w 0x1645a6831303da 0x1f60b7807d05ae 0xb5c691810f0625 0x15a03ec11700fa))) (q (q (w 0xb5c5a683130302 0x287202bc01101e2 0x5440a78181027e 0x1f402b87ca81b3) (w 0x1f60cd804a80af 0x2b4c56440df80b2 0x20fc3908076821f 0x4740f0894c80ef)) (q (w 0x39449d80410cc6 0x20c06a8a0300ee 0x15dc00480fd0af6 0x3ac018819f1846) (w 0x14ac2968ae705fe 0x75402c804b0a5e 0x337c0038c5b0042 0x43c0954007862a))))))))) (q (q (q (q (q (q (q (q (w 0x140fb80070063 0xb401840078a56 0x217a018c52d03ee 0x197c4fe85890012) (w 0x13404c886102f2 0x1dbc09e80f30062 0x20dc42987b510ae 0x7c06f800710c6)) (q (w 0x14bc2958ae700b2 0x1e691852d0a9e 0xd02018c5f50531 0x283a020c25504ba) (w 0x16fc314896706e2 0x7cc64b80591252 0xb4c2fe85f080ef 0x37e2ac8b568107))) (q (q (w 0x14609b80510875 0x16e2045c08b0191 0x17e428640c980b2 0x2072cb5f0ef6) (w 0x1ddc3b1814b00b2 0x1dec3bc87770fa6 0xfbc38f40eb81ca 0x2e4405b8235035a)) (q (w 0x1645ca876f094a 0x1de427a87770962 0x14d43ba80e50ef6 0x43e075807901d6) (w 0x54450e81f70e49 0x41c628814f0302 0x142588b9505ae 0x1dec08781df01d6)))) (q (q (q (w 0x6b2075c0eb00f2 0x15045c886f1034a 0x22c0b9410f869a 0x239c352865d02ee) (w 0x43c069867b035a 0x1d943be84a704f6 0x1ddc3bd84b70ee6 0x14cc3b185310eea)) (q (w 0x1643b7834d01d6 0x1ddc3e9876d01ca 0x53410c8b3c8117 0x9ec6a98c510246) (w 0x1dec3bb84a7154a 0x14cc3b1853101ca 0xb5c2588b9501d6 0x22e3bb87d30116))) (q (q (w 0x31440aa81570395 0x197c08940d385ae 0x81c1af84c10d4e 0x14dc3de8003015a) (w 0x48c02c885510d6 0x745ca87e918a2 0x143400f803905ae 0x12e444a84b10ce6)) (q (w 0x314407880d90116 0xb5c00e8b950fd2 0x22c25c801f0072 0x348c06940d98962) (w 0x743f480d901a7 0xe400f886b172a 0x36604584b10972 0x22dc31d832116dd))))) (q (q (q (q (w 0x103c5dd8673018e 0x197457b82e10d4a 0x3cc46c813d0946 0x12ec45787ef0962) (w 0x39642188a3096a 0xfac03b87670041 0x21cc25185590b0a 0x26945ca80d9112e)) (q (w 0x7342aa84f10962 0x210c451811f0bf2 0x3943e085351112 0x12c45ca8d650486) (w 0x225c02c8859000a 0x13a075c0d90116 0x2a0c15e86e10186 0x22bc3cf81ef1392))) (q (q (w 0x30e45b834d1146 0x16142fd80870161 0xc7c30a8611038e 0x1ac0e440878642) (w 0xf72058c3ef1ab2 0x10d42248283030e 0x2dbc352899b0162 0x129425180c3010e)) (q (w 0x12ec43988af0fde 0x222417f8843096a 0x90c07287c10a6a 0x142588b951aca) (w 0x22c44b805910b2 0x264406c80eb116e 0x31ca058c0d9112e 0x2872061c33504d6)))) (q (q (q (w 0x396630818103ee 0xc9c45188970002 0x30c45b8c5100b2 0xb5c2588b951aca) (w 0x264406c80050162 0x33a058c0d9112e 0x8410980c383e6 0x5dc068820900ea)) (q (w 0x445b786a50cba 0x359412180870ce6 0x12c402c8b9510b2 0x12ec43988af0fde) (w 0x3cc2988889096a 0x22c05885330f82 0x2a9406c8843112e 0x3642588c2f1056))) (q (q (w 0x264443980d28117 0x2e5406c88971aca 0x2c625880b10116 0x22c058801d1321) (w 0x7606c88970962 0xc845b787290a0d 0x1ec5dd863b0dc6 0x197420786a5018e)) (q (w 0x3cc16f88d90d6e 0x1c056804a80f7 0x7c43580590117 0x230a058c52b0072) (w 0x1b24000808900a2 0x197c3318023133e 0x240bb84a50946 0x153c25882930506)))))) (q (q (q (q (q (w 0x9dc058852f15ce 0x12c0cf80590a56 0x1ea028c01d00b2 0x1f8c41e88530946) (w 0x14b429c80511116 0x2c407984b50976 0x2e54083824300b2 0x7429582770962)) (q (w 0x21c469817680f7 0x221c42088570526 0x1fac452886f115a 0x2e54083824300f6) (w 0x14b457384b100b2 0x2c407984b50976 0x1ee00e852b04ee 0x128c2dc83f10595))) (q (q (w 0x9dc05880090c0e 0x1ec1318c290a56 0x14ac13b80b101e6 0x99439e407b803a) (w 0x2dbc35489c7033e 0x2404387c90e42 0x1f0c3dc854f0506 0x12c29687bb0f56)) (q (w 0x14bc3e580590f6a 0x2e54083824315ce 0x14bc3d9852b04ee 0x14bc258807b12e2) (w 0x9dc05884b50976 0x524628407b803a 0xb5c078804b020e 0x9dc02c8007172a)))) (q (q (q (w 0x6a412540878a56 0x209401b82830012 0x153c3038c330002 0x2c4296852f15ce) (w 0x21c193852b04ee 0x21c2958c290113 0x1ee00e84b100f6 0x181c25380510ed5)) (q (w 0x1d8c29587790eee 0x14b403d87750a5e 0x1ec3bc8089003a 0x7600e852b0962) (w 0x14637880730041 0x1b9c5dd863b0201 0x1974143828b0d4a 0x3cc04780d11276))) (q (q (w 0xedc3854073869a 0x14cc29a855914ea 0x842aa815a80f7 0x82043c9b10ae2) (w 0x239423440898166 0x1262047c34d0b1a 0x3662958b770c0a 0x9e400180ad0f35)) (q (w 0x1405888970a6e 0xe40b7801d112a 0x82058c86b003e 0xb5410b8117013e) (w 0x2d3418981dd021a 0x7c16b816f061a 0x2c429888850072 0x7c43580b101a6))))) (q (q (q (q (w 0xe400f89d50072 0x2c624c811e813f 0x15462a40d38bf2 0xfe41ff844105de) (w 0x15640358801074a 0xf1c06340558006 0x231c076845b0726 0x104c2798bbb009a)) (q (w 0x23d418486a50892 0xd4046884d0cba 0x7405b87fd117e 0xd612180f302de) (w 0x1346e885fb0609 0x33d40818bf2811b 0x22ac073802117f2 0x21bc4528003011a))) (q (q (w 0xd442088a9115a 0x22d201ac05502de 0x1974352808d11ce 0x210c45b88d9069a) (w 0x34c01a88731146 0xa3429b802f020e 0x1404f80f302de 0x14017812a806b)) (q (w 0x3ec254802280ab 0x2f4086402382de 0x2dc41a680490cce 0x446d813d0312) (w 0x197c4ad864102de 0x3cc0bb865d0d4a 0x22ac1a688e68093 0x1a94024886f1082)))) (q (q (q (w 0x12607981770cba 0x26441b858910c1 0x8c024885710be 0xa4c0bb865f13fa) (w 0x2402a80fd01aa 0xd4573852d000e 0x2f2a003c09f01e6 0x8e339893901b6)) (q (w 0x2724000853f1145 0x1974373802300ae 0x2b462881231466 0x14dc0178003020e) (w 0x1404f816f003a 0x3c41d482d7064e 0x3c41d4808b000e 0x372003c005000e))) (q (q (w 0x2dd466584e107ce 0x14ac6b18b95157e 0x126298802c806b 0x17e402480b10069) (w 0xb3457540358a56 0x12603285fd1556 0x13a41388a6b0141 0x1564035805587f6)) (q (w 0x14ac16381b080cb 0x1fe445d80728117 0x26607980b31096 0x35c08682550051) (w 0xa65fc855f19ea 0x20f444880e7111d 0xa401080991116 0x14c40b7801d0116))))))) (q (q (q (q (q (q (w 0x20f43ea80848053 0x19445b781770182 0x23d437888dd11fe 0x21654380f3154e) (w 0xa604f80650051 0x3d4112815d0041 0x5c1d2883b125e 0xa41d4800d0026)) (q (w 0x360ea80110a62 0x82009c16f0115 0x34400bc0750186 0x239c352865d02ee) (w 0x1941a68013116a 0x3443988891086 0x14ac298809f01e6 0x14c401680490022))) (q (q (w 0x1c01a852b051a 0x14c40168048801b 0x17cc69181c28027 0x31440aa84eb02ae) (w 0x1c00682d70026 0x208c1bf8316800f 0x5bc0a58000801b 0x3405881068027)) (q (w 0x1e3c0098c330bf2 0x20a400e882b04f2 0x12a006c0050c0e 0x162c5df4029806e) (w 0x64289821b14ee 0x17e42988825003a 0x12245df404b81c6 0x332c415804b01b2)))) (q (q (q (w 0xa4079800d0ce6 0x2c404f8607000e 0x181c00380290bf2 0xadc591404b813e) (w 0xd3400e8dd11066 0x2094415896f103a 0x3402580110a62 0x27c07986070052)) (q (w 0x1c0f585b90bfa 0xcfc2c28cee8133 0x332c275847b05de 0x2645ca86f905a2) (w 0x181c014800d1046 0x26604f80f3000e 0xa7441981e90111 0x332c26882711742))) (q (q (w 0x7430786150bf6 0x2262c3882b1046 0x6d2050c60701e6 0x13c09c8321063e) (w 0x1bc415b88f5010a 0x1cc4198b2308a6 0x7440e808b069a 0x20ac41687d102de)) (q (w 0x2845df824309a6 0x14c4412804b0022 0x25bc01480f3001a 0x1c04f86070132) (w 0x2a341f28cc8809f 0x94a039c04d058e 0x48c11481770082 0x1bc447a802111fe))))) (q (q (q (q (w 0x20cc59184530166 0x2845df804f00e6 0x14c4412804b0132 0x1c014882b001a) (w 0x27c079801d0c0e 0x36278811e800f 0x161c2ac81831549 0x8941d280548053)) (q (w 0xa629880290ab2 0x82020c02f12e1 0x12e2c4855501ea 0x239c35286fd1026) (w 0x25c40008327069a 0x1eec3da87b90f7a 0x311407e87c90f96 0x1efc29b8ae70082))) (q (q (w 0x14003820d1a92 0x2dc01188a0809f 0x12416b855918a2 0x7c44a8171112e) (w 0x372011c0050072 0x19cc24c85851996 0x1562fe81d5194e 0x266c2548dd10489)) (q (w 0x20427a86e714be 0x20941f880551866 0x7430385b91056 0x1402ac1eb0bfa) (w 0x13c297802f0046 0x312042c02f1852 0x2e453883c5063e 0x231c1d8845302ca)))) (q (q (q (w 0x1142e8408b8ffa 0x12a42f681650bea 0x22c27a8a5f08e6 0x3d413783ef0042) (w 0x742ac806b01e2 0x1bf404340458486 0x2a9c53186e70786 0x742bf804d0892)) (q (w 0x22c00b8bd6810f 0x42c4268087118e 0x11405b8057118a 0x90c011801d01a6) (w 0xa3400280850646 0x187a00bc04f0a5e 0x3262018c4d90062 0x1ec1dd857b1a66))) (q (q (w 0x23ea022c5590e16 0x8cc196809b0582 0x18742d58915042e 0xc44e480450bea) (w 0x23b436c897b138e 0x239c35286a70d52 0x8445a834d0522 0x3d413783ef1086)) (q (w 0x21cc2ac806b01e2 0x1c8a022c52f116e 0x239c35286fd0096 0x12e4398843069a) (w 0xc9c16b80e518a1 0x22cc03988b50096 0x5c06988b7008a 0xa3400280850646)))))) (q (q (q (q (q (w 0xc200bc04f0a5e 0x25ec1f7883d069a 0x156403580bb0db2 0x19c05b86e70dd2) (w 0x222406981b91126 0x2141918023002e 0x13c297828d000a 0xc62fc821c802f)) (q (w 0x8406f857b012d 0x297a022c01d00d2 0x16e412283f10952 0xc461984f5008a) (w 0x2c8c22986e71336 0x20ac41280731066 0x74303828d002e 0x214191852f0046))) (q (q (w 0x2a2200bc04f000a 0xd344b4884105ae 0x2374473834506be 0x1cc4558b230de2) (w 0x127c00e80d3115a 0x30a429788a310de 0x214191801710ae 0x5e0038005009e)) (q (w 0x1ba011c52b00e5 0x844b487b31b36 0xc6c1af834d0e7a 0x23744e388e7025a) (w 0x1f2455386f10dd6 0xd43e580230e82 0x1f04269802d0092 0x1ee43de8d490a56)))) (q (q (q (w 0x14cc3da89710a66 0x1f2a00bc007002e 0x8343e080b701a6 0x14020810712e2) (w 0x14d4298848b0a5a 0x4c2003c007002e 0x14fc378897111fe 0x14c4ef40179392)) (q (w 0x5c0ce89870446 0x20c2f883970666 0x124424e86f905e6 0x15b424c80ab09a2) (w 0x17423185850afe 0x2e542fe853b03d6 0x7402c80930a6e 0xaac19d8970802f))) (q (q (w 0x38c08f837b09e2 0x8e02c8039049a 0x25c430382790f1d 0x28b40bb40318072) (w 0x1bc440e815311fe 0x30cc040814b1046 0x16401c89710c0e 0x1040ce80308083)) (q (w 0x41c0118c2900b2 0x1640498005002e 0xe44c8801d000e 0x87200bc00700b2) (w 0x11842fc80e30fca 0x8e298800700b2 0x263406485ad0459 0x16429d81eb0af6))))) (q (q (q (q (w 0x54c0288b3a8063 0xe400e80190f1e 0x1c02c88251046 0x94446540198a62) (w 0x164044404188aa 0x2efc0ce80188097 0xc402087450096 0x744b88607104a)) (q (w 0x1c02c80930072 0x5c01180110a62 0x1c02c80391322 0xfc443b80ca802f) (w 0x3243a284f101d2 0x64408f892906f6 0x209423085f901c6 0x20ca00cc53500b2))) (q (q (w 0x1ac13783ef171e 0x181c412801d0ab2 0x45463540238072 0xfc452f84a9048a) (w 0x1b9c4cd80230192 0x64619808109ea 0x1544158825177e 0xe400e8c290c0e)) (q (w 0x14cc002853500b2 0x2b5a00bc017000e 0xdc412878f048e 0x30a43038c330b72) (w 0x2b9c004803912e2 0x1c02c852f0a5a 0x354a003c0170a56 0x5e0038773011a)))) (q (q (q (w 0x5c00cc02f0fa5 0x1400387770a6e 0x1ddc0178054802f 0x8e00380050ef2) (w 0xc8a017c0d30f09 0x5c29a802300e6 0x643bb4017800a 0x4c3c24019800e)) (q (w 0x1de43bd877701a6 0x1d8c00c8d53000e 0x1db2009c007000a 0x239c0788785069a) (w 0x1dcc022855901a6 0x8c19184530ede 0x2c8c37888dd000a 0x1e0c00985350eea))) (q (q (w 0x74003877b002e 0x297c27a802e8033 0x1e041f88c6b0952 0xc8c373899b0032) (w 0x1dd401184531646 0x5c3c180130a6a 0x1de43bd8777003a 0x122009c005000e)) (q (w 0x4c298802d00e6 0x84620876c802f 0xc6c1a2834d050a 0x23744e388e71412) (w 0x114c59186f10dd6 0xd43c280170f06 0xb402480650f02 0x1dbc3bd8773003a)))))))) (q (q (q (q (q (w 0x1c00985310eea 0x4e00387770fa6 0x4c00bc0590fa5 0x1daa009c0070eee) (w 0x1dcc3038001011e 0x2b9c3c287790eee 0x14b43ba852f0ec6 0x4c29580090f02)) (q (w 0x1ddc00b80070ede 0x3846294007800e 0x66400340098016 0x4e0d380068017) (w 0x20ac40e81410f1d 0x5e00f86071852 0x41c16c82550445 0x26dc0028cf50abe))) (q (q (w 0xf400b81f319ee 0x10fc48e4019800e 0x14da00ec04d0afe 0x51406740198032) (w 0x88467a8bf9020e 0x33dc4db8003000a 0x14dc003803d03e6 0x180414b83248007)) (q (w 0x7a010c21b06fe 0x7408340238632 0x29200ec0050a4e 0x183c2b681fd032e) (w 0x2e542fe81eb00ba 0xf429b801d03aa 0x3441a402f800e 0x7ea006c14b0612)))) (q (q (q (w 0x47c1fe830105fa 0x181c0064031800e 0xbc08389911852 0xc0118005003e) (w 0x33dc4b840038032 0x360018007007a 0x157c012825d1311 0x31144b8820d0222)) (q (w 0x1c01e801d001a 0x1400187c10a6e 0x2c02c80168007 0xc02c89710006) (w 0xa9c07c81608007 0x14d40548006801b 0x15b40c681fc802f 0x7ac293860f00ba))) (q (q (w 0xf40ea8b950bfa 0x247200cc003000e 0x1c01e857f02fe 0x1400180190646) (w 0x1e3c17188328047 0x30a42dc8825103a 0xc439c80770c0e 0x2bc08f84630ab2)) (q (w 0x7c003803d0bf2 0xc00c83230a6a 0x20ca00cc023000a 0x16e46198825036e) (w 0x7c01386071852 0x1c01e827300d2 0x6400185350046 0x8e1ee81208033))))) (q (q (q (w 0x264400180170031 0x7c003803d04e6 0xab401f40178006 0xc0c780168033) (w 0x18e41404003800e 0x15b41a28953050a 0x2f2c30789c918ee 0x2e542fe80cd0962)) (q (w 0xa2400186f917c6 0x1c01e8537003a 0x17e407b8060802f 0xbaa00ec0050ce6) (w 0x5c08381af013a 0x140038003007a 0x10244c7822c802f 0x10c2bd86071866))) (w 0x3345e5860f001e 0x1be45ca85fd0a4e 0x45c03485350072 0x3e003803d0006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084261361771176714298),(1,15034171578),(2,1786025),(3,152),(4,1017926777564397736),(5,1581213),(6,8892384599102989918377),(7,1008926175446425688),(8,16913227900),(9,1843393),(10,986390583445758096),(11,8265123235304366637153),(12,8892393609601316413585),(13,986401580373975182),(14,139102852178100),(15,1523798),(16,139104328523933),(17,5111761502069503446014576341467280),(20,15772377268),(21,8633913992795529773191),(22,13825925289),(24,139101241450653),(25,463042471469926981962423328783),(28,1491030),(29,1646745),(30,15033811097),(35,846779546028277914),(44,1581239),(47,15771967654),(49,16174817455),(52,129204831510687),(56,111225787599529900205940815),(60,12215115865),(62,15101067417),(72,96768768680078),(81,1085496717511172290),(90,37783101309056311812907037),(95,6899906536317224304774),(119,130576975463104840372707342),(122,8338856165106819391661),(130,5111761502068322764316366005264464),(131,119858848432296),(132,927828394523099279),(139,12550856879),(141,810745251450986638),(143,16980345005),(146,5111746643765315411758915523313718),(157,120408805621913),(163,8080547703228344787078),(172,73752518646206061589282972),(175,96218610016391),(177,8892339569155372351632),(189,132503701938349),(190,1135039612953428113),(202,7600878292668978028559),(208,1080993115736031407),(224,873796743799586950),(225,124804368777350),(230,16376414429),(233,129205704024239),(236,986391134678147211),(241,9335101964819008864443),(245,1925301),(254,8633913992795529773222),(278,576947765753763900217900073014),(279,842272097640358027),(295,846779546028318867),(310,113811198918791),(311,132506319437997),(319,1135039612953428139),(324,105563720745024),(326,15033958464),(340,12953305118),(344,132504909897873),(359,102816485187731),(373,842269349196734606),(380,995415927595483293),(382,119310703411353),(389,129206442049670),(391,1139540462795292866),(409,15033966688),(488,100066027823132),(494,1080987069696835665),(645,139104060399829),(659,1974453),(687,12282364079),(732,15704965226),(802,3579064711052628901902),(811,118759471022134),(814,3383583),(825,2072792),(837,114852565058373786924490781),(848,13087752374),(892,14094393525),(893,842269349196734603),(894,3383659),(1112,113261912186958),(1125,1288072926217814033),(1146,3579064711049407315990),(1151,3547423),(1166,1085495065290580110),(1167,873801144060690566),(1194,707150362641645626),(1201,1134987379708313724),(1208,12215107614),(1213,3416445),(1224,123157516910679),(1243,1597606),(1249,102816619372691),(1251,3481969),(1252,1135030266030686301),(1296,102816619511962),(1306,124258908332215),(1343,1589839395724034140),(1349,12282175623),(1350,1974488),(1369,16376537304),(1408,7158129430352400441490),(1425,1585329197751664719),(1444,1135039612953690313),(1454,4612122915974116933661),(1482,1769653),(1503,819754099772031030),(1509,119861331779730),(1521,15168135349),(1561,16912924796),(1572,824256600088977543),(1576,102816283992218),(1611,130303873360038),(1619,2072808),(1649,13356005721448725102634),(1659,12282405039),(1670,124806650757288),(1673,106115422871725),(1699,66195846802871445708161179),(1703,1139513522210095258),(1714,1008905284121591904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083882 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1e3c419897b0d15 0xa342dc8c330dd2 0x5ec4e4853f0c0e 0x1a40078107003a) (w 0xe4002801700f2 0x1c001803d022e 0xb3c5e58b94801f 0x44b140178df2)) (q (w 0xc9c29b826d12aa 0x45c00e822f0072 0xdbc12780470452 0x5c0838007007a) (w 0x50c0028003001e 0x5c083836f008e 0x1c01e8005001e 0x45c4c840018006))) (q (q (w 0x225c0018007007a 0x17f40ac40018002 0x41a007c0010006 0xf4689800f000a) (w 0x2c0018001000e 0x1c000818f0002 0x15ec303822c8003 0x165ae83d08007)) (q (w 0x112430381251065 0x11fc0e0806d085e 0x17b42f781cd09d2 0xa140fe802b0ada) (w 0x16ac1878011000a 0x133c17e860f0006 0x2e542fe85270962 0x75467b86a103d6)))) (q (q (q (w 0x5400f8531007a 0x42998289000e 0x170c28580188007 0x160008007007a) (w 0x5f2004cd0d0011 0x1c01e829f000a 0x47c28782fc800b 0x20ca005c0070ce6)) (q (w 0x20743c78831016a 0x2c0088607104a 0xa42af86a1000a 0xf40018009053e) (w 0x1c00a801f0a62 0xc2c0fe40038002 0x73c0f482a502be 0x42988007007a))) (q (q (w 0xf467b8990800b 0x540028003003e 0x2642005c001000e 0x2c6b2829f0abe) (w 0xf400a80050006 0xe00f8001000e 0x149c01081970045 0xc000853103d6)) (q (w 0x2e003803d19ee 0xbe42a084491691 0x16c277400f89e2 0xb640e085eb028e) (w 0x6c09d89b705f2 0x2a2c0f9803b01ea 0x42988007007a 0x13c453f800e802b))))) (q (q (q (q (w 0x1794053805b09de 0x2acc58081f50bea 0x9fc08485ab192e 0xa8448e85df02c6) (w 0x1c01e826f0afe 0x400885330a62 0xc401480230062 0x2400180150d42)) (q (w 0x65c00085310016 0x544c88003000e 0x4298800b0012 0x412001c003003e) (w 0x161c0068ca707ba 0x7a4002805f005a 0x14c4003803d0006 0x3ba001c01f0002))) (q (q (w 0x1fc32e88ff0dce 0x2882002c4551196 0x70c05f8a3509d6 0xb5c0ec8c491386) (w 0x260008007007a 0x74c0d080a31519 0x240008007007a 0x181c00287448017)) (q (w 0xc0048039000b 0x351c48f8c50801b 0x1bec175829f012a 0x4003803d0452) (w 0x15546718010801f 0x565f182d11a9e 0x5e5df811b0121 0x1d40198217002a)))) (q (q (q (w 0x48c47f86fd02ee 0x2c8c47a86f10dce 0xbf4158883308a6 0x208c00786570962) (w 0x1c01e86070b72 0x2c00480390002 0x1912006c003001a 0x115400ac4a7095a)) (q (w 0x6607f8745032a 0x15ec0f180710021 0x5c5f185fd0c1e 0x543758075138e) (w 0xac441984531646 0x195c25884c705fa 0x208c4188019001e 0x1c01e800d01fe))) (q (q (w 0x2401c80010a62 0x14c445880030016 0xc00480390002 0x24000853312e2) (w 0x2401c89910006 0x5400240038006 0xccc3038825032a 0x68c03183dd0552)) (q (w 0x14cc2988007007a 0xc02c80390002 0x403e80068003 0xc00980008007) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h59 h80 h92 h95 h107 h115 h119 h121 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u57 := (R u121 Z2912 121)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4017,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z981 18),Z1898,(R u121 Z2998 121)⟩,⟨⟨Z310,Z4101,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R Z2112 u107 107),Z3538⟩,⟨Z539,(R u59 Z1345 59),Z2343,Z3805⟩,⟨(R u111 Z763 111),Z1546,(R u115 Z2679 115),Z3935⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4036,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z342,(R Z4123 u107 107),Z342,Z342⟩,Z1212,(R u98 Z2163 98),Z3602⟩,⟨(R Z615 u92 92),Z1411,Z2375,Z3855⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4055,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1074,(R u111 Z1995 111),Z3337⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,(R Z2247 u60 60),Z3668⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),Z2793,Z3972⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4075,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2043,Z3463⟩,⟨Z459,(R u18 Z1290 18),(R u111 Z2303 111),Z3741⟩,⟨Z681,Z1526,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z934,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z1904,(R (R u59 (R (R Z3042 u51 51) u57 57) 59) u60 60)⟩,⟨⟨Z317,Z4105,Z317,Z317⟩,Z1186,(R u34 Z2126 34),Z3553⟩,⟨Z550,(R u59 Z1356 59),Z2358,Z3816⟩,⟨(R u80 Z806 80),Z1606,(R u124 Z2690 124),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,Z1216,(R u59 Z2184 59),Z3617⟩,⟨Z621,Z1452,Z2379,Z3868⟩,⟨(R u80 Z823 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2752 u119 119) u125 125),Z3960⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1082 18),Z2011,Z3380⟩,⟨(R u1 Z421 1),Z1262,(R u124 Z2266 124),Z3684⟩,⟨Z652,Z1502,(R u111 (R u80 Z2465 80) 111),Z3903⟩,⟨(R u82 Z901 82),(R u115 Z1778 115),Z2802,Z3977⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4081 u107 107),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1132,Z2053,Z3488⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R u111 Z2313 111),Z3759⟩,⟨(R u80 Z701 80),Z1530,(R u98 (R u82 Z2586 82) 98),Z3922⟩,⟨(R u115 Z950 115),(R u98 Z1840 98),(R u121 Z2948 121),(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4025,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u34 Z1911 34),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z329,Z4110,Z329,Z329⟩,Z1191,(R u98 Z2145 98),Z3579⟩,⟨Z569,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2364,Z3829⟩,⟨(R u80 Z811 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2710,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,Z1958,Z3317⟩,⟨⟨(R u80 Z381 80),Z4134,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1223,Z2223,Z3632⟩,⟨Z626,(R (R Z1471 u31 31) u61 61),(R u127 (R u111 Z2422 111) 127),Z3877⟩,⟨(R u80 Z828 80),(R u98 Z1731 98),Z2767,Z3964⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4066,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),Z2017,Z3439⟩,⟨(R u65 Z440 65),(R u121 Z1268 121),(R Z2271 u107 107),Z3716⟩,⟨Z658,Z1507,(R u80 Z2474 80),(R Z3907 u107 107)⟩,⟨(R u82 Z907 82),Z1799,(R (R Z2880 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨Z293,Z4085,Z293,Z293⟩,(R (R Z1154 u31 31) u55 55),Z2059,Z3495⟩,⟨Z518,(R u18 Z1306 18),Z2329,Z3764⟩,⟨Z735,Z1535,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3926⟩,⟨Z960,Z1866,(R (R (R u121 Z2961 121) u123 123) u125 125),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4030,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1025,(R u34 Z1923 34),Z3197⟩,⟨⟨Z334,(R Z4116 u107 107),Z334,Z334⟩,Z1200,(R u98 Z2154 98),Z3591⟩,⟨(R u80 Z592 80),Z1395,Z2369,Z3847⟩,⟨(R u80 Z815 80),Z1659,(R (R Z2726 u55 55) u61 61),Z3949⟩⟩,⟨⟨⟨Z158,Z4051,Z158,Z158⟩,Z1065,(R (R Z1983 u47 47) u55 55),Z3327⟩,⟨⟨(R u80 Z399 80),Z4144,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1227,Z2230,Z3639⟩,⟨Z632,Z1481,Z2435,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2783,Z3968⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),Z2025,Z3456⟩,⟨(R u65 Z447 65),(R u121 Z1277 121),(R (R Z2297 u47 47) u61 61),Z3733⟩,⟨Z666,Z1513,(R u121 (R u115 Z2525 115) 121),Z3911⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z3987⟩⟩,⟨⟨⟨Z305,Z4093,Z305,Z305⟩,(R Z1176 u95 95),(R Z2088 u57 57),Z3521⟩,⟨Z525,(R u82 Z1331 82),Z2335,Z3794⟩,⟨(R (R Z750 u31 31) u47 47),Z1540,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3930⟩,⟨Z964,Z1881,(R u124 (R u121 Z2992 121) 124),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4018,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z982 18),Z1900,(R u124 Z3003 124)⟩,⟨⟨Z314,Z4102,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3540⟩,⟨Z541,Z1349,Z2344,Z3806⟩,⟨(R u111 Z768 111),Z1547,(R u115 Z2680 115),Z3936⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,(R u98 Z1938 98),Z3221⟩,⟨⟨Z343,Z4124,Z343,Z343⟩,Z1213,(R u59 Z2173 59),Z3613⟩,⟨Z618,(R Z1416 u60 60),Z2376,Z3857⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1689 65) 98),(R (R Z2748 u119 119) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4056,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1076,Z1997,Z3339⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1236,(R u124 Z2261 124),Z3670⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2794,Z3973⟩⟩,⟨⟨⟨Z249,Z4078,Z249,Z249⟩,(R u82 Z1121 82),Z2045,Z3464⟩,⟨Z460,(R u18 Z1293 18),(R u111 Z2304 111),Z3745⟩,⟨(R Z694 u16 16),Z1527,(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨(R Z941 u51 51),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),Z1905,(R u124 Z3111 124)⟩,⟨⟨Z318,Z4106,Z318,Z318⟩,Z1187,(R u34 Z2131 34),Z3561⟩,⟨Z555,(R u59 Z1357 59),Z2361,Z3823⟩,⟨(R u80 Z807 80),Z1617,(R u124 Z2691 124),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4129,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1217,(R u59 Z2186 59),Z3618⟩,⟨Z622,Z1455,(R u127 (R u111 Z2411 111) 127),Z3873⟩,⟨(R u80 Z825 80),(R u34 Z1720 34),Z2753,Z3961⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2013,Z3395⟩,⟨(R u1 Z423 1),Z1264,Z2267,Z3686⟩,⟨Z653,Z1503,(R u111 Z2466 111),Z3904⟩,⟨(R u82 Z902 82),(R u115 Z1782 115),Z2804,Z3980⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4082 u107 107),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1150 u31 31),Z2054,Z3489⟩,⟨Z512,(R u18 Z1302 18),(R u111 Z2315 111),Z3761⟩,⟨(R u80 Z713 80),Z1532,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z951,(R u98 Z1841 98),(R u121 Z2958 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1012 82),(R u34 Z1916 34),(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨⟨Z330,Z4113,Z330,Z330⟩,Z1192,(R u98 Z2148 98),Z3581⟩,⟨Z575,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2365,Z3830⟩,⟨(R u80 Z812 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,Z1962,Z3318⟩,⟨⟨(R u80 Z387 80),Z4136,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1224,Z2224,Z3633⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2424 111) 127),Z3878⟩,⟨(R u80 Z829 80),(R u98 Z1732 98),Z2776,Z3965⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4067,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1100,Z2019,Z3445⟩,⟨(R u65 Z441 65),(R u121 Z1271 121),Z2276,Z3719⟩,⟨Z660,Z1509,(R u80 Z2476 80),Z3908⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4086,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2064,Z3496⟩,⟨Z519,(R u82 Z1319 82),Z2330,Z3765⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1536,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3927⟩,⟨(R u115 Z961 115),Z1874,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4033,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1027,(R u34 Z1924 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z335,(R Z4117 u107 107),Z335,Z335⟩,Z1202,(R u98 Z2157 98),Z3594⟩,⟨(R u80 Z598 80),Z1399,Z2370,Z3848⟩,⟨(R u80 Z816 80),(R u34 (R u1 Z1663 1) 34),Z2733,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z173,Z4052,Z173,Z173⟩,Z1069,(R (R Z1984 u47 47) u55 55),Z3328⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,Z1228,Z2232,Z3641⟩,⟨Z633,Z1490,Z2446,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2787,Z3969⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4071,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2028,Z3458⟩,⟨(R u65 Z449 65),(R u121 Z1280 121),(R (R Z2299 u47 47) u61 61),Z3735⟩,⟨Z670,Z1514,Z2541,Z3913⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1814 34),Z2898,Z3988⟩⟩,⟨⟨⟨Z307,Z4094,Z307,Z307⟩,(R (R Z1177 u95 95) u119 119),(R u121 Z2096 121),Z3524⟩,⟨Z529,(R u82 Z1332 82),Z2339,Z3800⟩,⟨(R u111 (R u80 Z754 80) 111),Z1541,Z2647,Z3931⟩,⟨Z970,Z1886,(R u124 (R u121 Z2994 121) 124),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4019,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),Z1901,(R u124 Z3004 124)⟩,⟨⟨Z315,(R Z4103 u107 107),Z315,Z315⟩,Z1182,(R u34 Z2119 34),Z3542⟩,⟨Z544,(R u59 Z1350 59),Z2345,Z3808⟩,⟨(R u80 Z804 80),Z1551,(R u124 (R u115 Z2681 115) 124),Z3939⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1046,(R u98 Z1942 98),Z3223⟩,⟨⟨Z345,Z4125,Z345,Z345⟩,Z1214,(R u59 Z2178 59),Z3614⟩,⟨Z619,(R Z1418 u60 60),Z2377,Z3861⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2750 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4057,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1077 18),(R u111 Z2002 111),Z3341⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2262,Z3680⟩,⟨Z650,Z1500,(R (R Z2461 u16 16) u64 64),Z3901⟩,⟨(R u18 Z894 18),Z1751,Z2795,Z3974⟩⟩,⟨⟨⟨Z261,Z4079,Z261,Z261⟩,Z1126,Z2047,Z3465⟩,⟨Z471,(R u18 Z1296 18),(R u111 Z2306 111),Z3756⟩,⟨(R Z695 u16 16),Z1528,(R u98 (R u82 Z2577 82) 98),Z3920⟩,⟨Z948,(R u98 Z1837 98),(R u121 Z2946 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4023 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z999 82),(R u34 Z1906 34),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z319,Z4107,Z319,Z319⟩,Z1189,(R u34 Z2132 34),Z3572⟩,⟨(R Z560 u107 107),(R u59 Z1361 59),Z2362,Z3826⟩,⟨(R u80 Z808 80),(R (R Z1628 u31 31) u64 64),(R u124 Z2693 124),Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4132,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1218,(R u59 Z2190 59),Z3619⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2416 111) 127),Z3874⟩,⟨(R u80 Z826 80),(R u34 (R Z1729 u2 2) 34),Z2755,Z3962⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2014,Z3397⟩,⟨(R u1 Z424 1),(R u121 Z1265 121),(R u124 Z2268 124),Z3688⟩,⟨Z654,Z1504,(R u111 (R u80 Z2468 80) 111),Z3905⟩,⟨(R u82 Z903 82),(R u115 Z1791 115),Z2805,Z3981⟩⟩,⟨⟨⟨Z277,Z4083,Z277,Z277⟩,(R (R Z1151 u31 31) u55 55),Z2056,Z3491⟩,⟨Z513,(R u18 Z1303 18),(R u111 Z2317 111),Z3762⟩,⟨Z722,Z1533,(R u115 Z2624 115),Z3924⟩,⟨(R u115 Z952 115),Z1850,(R (R (R u121 Z2959 121) u123 123) u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1021 u92 92),(R u34 Z1917 34),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z332,(R Z4114 u107 107),Z332,Z332⟩,Z1196,(R u98 Z2151 98),Z3582⟩,⟨(R Z588 u16 16),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2367,Z3831⟩,⟨(R u80 Z813 80),(R u80 Z1646 80),(R (R Z2722 u55 55) u61 61),Z3947⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,Z1063,(R (R Z1979 u47 47) u55 55),Z3321⟩,⟨⟨(R u80 Z388 80),Z4137,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1225,Z2227,Z3635⟩,⟨Z630,Z1478,(R u127 (R u111 Z2428 111) 127),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2781,Z3966⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4068 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2020,Z3451⟩,⟨(R u65 Z443 65),Z1273,Z2281,Z3724⟩,⟨Z663,Z1510,Z2488,Z3909⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R Z2882 u55 55),Z3985⟩⟩,⟨⟨⟨Z300,Z4089,Z300,Z300⟩,Z1156,Z2065,Z3498⟩,⟨Z522,(R u82 Z1322 82),Z2332,Z3773⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1538,(R (R u115 Z2643 115) u119 119),Z3928⟩,⟨(R u115 Z962 115),Z1875,Z2965,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R u98 Z1932 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z336,(R Z4119 u107 107),Z336,Z336⟩,Z1210,(R u98 Z2158 98),Z3595⟩,⟨(R u80 Z604 80),Z1400,Z2371,Z3849⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1666 1) 34),Z2736,Z3951⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,Z1070,(R u111 Z1986 111),Z3333⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,Z1231,Z2236,Z3661⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2788,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4072,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2031,Z3460⟩,⟨(R u65 Z450 65),Z1282,(R (R Z2300 u47 47) u61 61),Z3738⟩,⟨Z671,Z1515,(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨Z917,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3990⟩⟩,⟨⟨⟨Z308,Z4095,Z308,Z308⟩,(R Z1178 u119 119),(R u121 Z2100 121),Z3527⟩,⟨Z530,(R Z1337 u92 92),Z2341,Z3801⟩,⟨(R u111 (R u80 Z757 80) 111),Z1542,(R (R Z2671 u51 51) u60 60),Z3932⟩,⟨(R u18 Z971 18),Z1892,(R u124 (R u121 Z2995 121) 124),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4020,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z984 18),Z1903,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z316,Z4104,Z316,Z316⟩,Z1184,(R u34 Z2125 34),Z3543⟩,⟨Z546,(R u59 Z1351 59),Z2355,Z3809⟩,⟨(R u80 Z805 80),Z1552,(R u124 (R u115 Z2682 115) 124),Z3940⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4039 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z348,Z4126,Z348,Z348⟩,Z1215,(R u59 Z2180 59),Z3615⟩,⟨Z620,Z1447,Z2378,Z3866⟩,⟨(R u80 Z822 80),(R u98 (R u65 Z1694 65) 98),(R Z2751 u125 125),Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R Z2007 u119 119),Z3375⟩,⟨⟨(R u1 Z420 1),Z4164,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1259 u57 57),(R u124 Z2265 124),Z3682⟩,⟨Z651,Z1501,(R u111 Z2462 111),Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,Z2799,Z3976⟩⟩,⟨⟨⟨Z262,Z4080,Z262,Z262⟩,Z1129,Z2051,Z3467⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),Z2307,Z3758⟩,⟨(R u80 Z700 80),Z1529,(R u98 (R u82 Z2583 82) 98),Z3921⟩,⟨Z949,(R u98 Z1839 98),(R u121 Z2947 121),(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z320,Z4109,Z320,Z320⟩,Z1190,(R u34 Z2137 34),Z3575⟩,⟨Z565,(R Z1362 u31 31),Z2363,Z3827⟩,⟨(R u80 Z809 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2700,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,Z1955,(R Z3229 u128 128)⟩,⟨⟨(R Z378 u16 16),Z4133,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1222,(R Z2192 u47 47),Z3620⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2418 111) 127),Z3875⟩,⟨(R u80 Z827 80),(R u98 Z1730 98),Z2762,Z3963⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4065,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1093 18),Z2016,Z3399⟩,⟨(R u1 Z426 1),Z1267,(R u124 Z2269 124),Z3697⟩,⟨Z656,Z1506,(R u111 (R u80 Z2470 80) 111),Z3906⟩,⟨(R u82 Z906 82),(R Z1794 u107 107),Z2859,Z3982⟩⟩,⟨⟨⟨Z287,Z4084,Z287,Z287⟩,(R (R Z1153 u31 31) u55 55),Z2057,Z3493⟩,⟨Z517,(R u18 Z1305 18),(R Z2327 u125 125),Z3763⟩,⟨Z724,Z1534,(R u115 Z2630 115),Z3925⟩,⟨(R u115 Z953 115),Z1852,(R (R (R u121 Z2960 121) u123 123) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u34 Z1918 34),Z3177⟩,⟨⟨Z333,(R Z4115 u107 107),Z333,Z333⟩,Z1197,(R u98 Z2152 98),Z3589⟩,⟨(R Z590 u16 16),(R (R Z1393 u95 95) u123 123),Z2368,Z3832⟩,⟨(R u80 Z814 80),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3948⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,Z1064,(R (R Z1982 u47 47) u55 55),Z3325⟩,⟨⟨(R u80 Z396 80),Z4140,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1226,Z2228,Z3637⟩,⟨Z631,Z1479,(R u111 (R Z2430 u107 107) 111),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2782,Z3967⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4069,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2021,Z3452⟩,⟨(R u65 Z446 65),(R u121 Z1274 121),Z2294,Z3726⟩,⟨Z664,Z1512,(R (R Z2512 u51 51) u57 57),Z3910⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R (R Z2883 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z302,Z4090,Z302,Z302⟩,Z1158,Z2077,Z3500⟩,⟨Z524,(R u82 Z1323 82),Z2333,Z3774⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1539,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3929 u107 107)⟩,⟨(R u115 Z963 115),Z1877,(R (R Z2989 u57 57) u60 60),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z340,(R Z4120 u107 107),Z340,Z340⟩,Z1211,(R u98 Z2160 98),Z3596⟩,⟨(R u80 Z609 80),Z1406,Z2374,Z3854⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1668 1) 34),Z2745,Z3952⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4054 u107 107),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1072,(R u111 Z1993 111),Z3335⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1234,Z2241,Z3665⟩,⟨Z639,(R (R Z1496 u95 95) u125 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3898⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2789,Z3971⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4074,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2040,Z3462⟩,⟨(R u65 Z452 65),Z1288,(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨Z679,Z1516,(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨Z922,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z3991⟩⟩,⟨⟨⟨Z309,Z4096,Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R u121 Z2109 121),Z3536⟩,⟨Z531,Z1341,Z2342,Z3803⟩,⟨(R u111 (R u80 Z759 80) 111),Z1545,(R u124 (R u115 Z2678 115) 124),Z3933⟩,⟨(R u18 Z972 18),Z1894,(R u121 Z2997 121),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
