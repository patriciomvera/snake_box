import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2400259 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 614467) (lf 3162371) (lf 9518817198302440800262)) (node (lf 1237015) (lf 114363102478478) (lf 15436374118) (lf 1237015)) (node (lf 11342766215) (lf 53332555817037) (lf 136353267253326) (lf 11342766215)) (node (lf 16443220149) (lf 1648379043718676558) (lf 16443220149) (lf 16443220149))) (node (node (lf 13355835527) (lf 1876181) (lf 105562780467216) (lf 13355835527)) (node (lf 14429905047) (lf 1080978823225868432) (lf 126456051843126) (lf 14429905047)) (node (lf 1400875) (lf 1859683) (lf 1015898) (lf 1400875)) (node (lf 35737953558553) (lf 2007157) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 42333143965709) (lf 8486466154191170060422) (lf 113259898847256) (lf 42333143965709)) (node (lf 1269911) (lf 16443416725) (lf 1015866) (lf 1269911)) (node (lf 11476983951) (lf 127558852821158) (lf 136354877866086) (lf 11476983951)) (node (lf 136901614182553) (lf 4722911483303528562744) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 14026940557) (lf 113813212455051) (lf 10469720092) (lf 14026940557)) (node (lf 1400995) (lf 66526426882073) (lf 786499) (lf 1400995)) (node (lf 16174686353) (lf 1941707) (lf 16174686353) (lf 16174686353)) (node (lf 106115557138589) (lf 974943) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1597575) (lf 1663171) (lf 3350935) (lf 1597575)) (node (lf 100615582834835) (lf 62128917192783) (lf 1335410) (lf 100615582834835)) (node (lf 15503646887) (lf 68725987057693) (lf 15369683030) (lf 15503646887)) (node (lf 4353710855362368126998) (lf 62129856716849) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 7305658333200028598407) (lf 56630151012359) (lf 15369109520) (lf 7305658333200028598407)) (node (lf 14563877015) (lf 50033618214931) (lf 12214829110) (lf 14563877015)) (node (lf 1400971) (lf 860261) (lf 933984) (lf 1400971)) (node (lf 106115288719541) (lf 8121147507) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 43431850270727) (lf 14564270279) (lf 126454038577176) (lf 43431850270727)) (node (lf 1286297) (lf 4353854988144777674774) (lf 12885639232) (lf 1286297)) (node (lf 11812520078) (lf 66528037642343) (lf 16107143280) (lf 11812520078)) (node (lf 9150449853405299277976) (lf 136905574121688) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 1204243) (lf 15906480331) (lf 131951865233436) (lf 1204243)) (node (lf 1384611) (lf 136903762043081) (lf 16107724912) (lf 1384611)) (node (lf 8855301943827363070096) (lf 1859755) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 4362592311) (lf 778303) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 1335443) (lf 1646787) (lf 3195235) (lf 1335443)) (node (lf 14429659287) (lf 53331750363153) (lf 12214288438) (lf 14429659287)) (node (lf 11879653543) (lf 6376087639) (lf 136353804124246) (lf 11879653543)) (node (lf 101717107957911) (lf 132506990739664) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1138699) (lf 113812943986823) (lf 136349106503696) (lf 1138699)) (node (lf 1269787) (lf 117661905731730) (lf 14362001466) (lf 1269787)) (node (lf 11611234445) (lf 1941733) (lf 16107044965) (lf 11611234445)) (node (lf 106115288719513) (lf 7986896999) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1171595) (lf 15638077641) (lf 10201563160) (lf 1171595)) (node (lf 1581209) (lf 118211661586583) (lf 131954281152576) (lf 1581209)) (node (lf 12953460909) (lf 136904835915945) (lf 12953460909) (lf 12953460909)) (node (lf 279255615845777434) (lf 576529479565672540) (lf 279255615845777434) (lf 279255615845777434))) (node (node (lf 12013723795) (lf 1695823) (lf 12215148598) (lf 12013723795)) (node (lf 1876137) (lf 136903761928345) (lf 1597564) (lf 1876137)) (node (lf 819754100241744018) (lf 16175177933) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 576496490592567352) (lf 8658067553) (lf 576496490592567352) (lf 576496490592567352)))) (node (node (node (lf 11208302727) (lf 1745097) (lf 83572547584016) (lf 11208302727)) (node (lf 14429642899) (lf 132505178595529) (lf 117659958689846) (lf 14429642899)) (node (lf 12416589993) (lf 4722803383716721393744) (lf 15435874394) (lf 12416589993)) (node (lf 101167352135830) (lf 132506722107568) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11476885643) (lf 127007486173319) (lf 100065759117336) (lf 11476885643)) (node (lf 10537361547) (lf 14295916693) (lf 15435874362) (lf 10537361547)) (node (lf 15906349229) (lf 128108608643239) (lf 16644874360) (lf 15906349229)) (node (lf 136901614297241) (lf 7986798647) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13892706439) (lf 50033081294923) (lf 105563585773596) (lf 13892706439)) (node (lf 105563586494608) (lf 118211594469526) (lf 13826023502) (lf 105563586494608)) (node (lf 11879653521) (lf 9150634525732254580904) (lf 11879653521) (lf 11879653521)) (node (lf 35738222026781) (lf 1056879) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14161436819) (lf 4058707078566841466894) (lf 13825761358) (lf 14161436819)) (node (lf 1026919682631073954) (lf 423388948615282714) (lf 15369617486) (lf 1026919682631073954)) (node (lf 12148170901) (lf 1080994217999302828) (lf 12148170901) (lf 12148170901)) (node (lf 12953559225) (lf 8658034753) (lf 12953559225) (lf 12953559225))))) (node (node (node (node (lf 1138823) (lf 680003) (lf 3187075) (lf 1138823)) (node (lf 30238247673875) (lf 114363102445710) (lf 16107044899) (lf 30238247673875)) (node (lf 15503532199) (lf 68725987057755) (lf 13825441870) (lf 15503532199)) (node (lf 9002857885867424759956) (lf 1974385) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11208417415) (lf 1026937276964864194) (lf 113259361976336) (lf 11208417415)) (node (lf 118209782145159) (lf 1728595) (lf 131953610063926) (lf 118209782145159)) (node (lf 1342096881098178570) (lf 13060754226330580041762) (lf 1876064) (lf 1342096881098178570)) (node (lf 66524816023607) (lf 68727597867123) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 918828892453707914) (lf 5436416071) (lf 117657945423896) (lf 918828892453707914)) (node (lf 1269903) (lf 1761367) (lf 13087801408) (lf 1269903)) (node (lf 96768433111182) (lf 127558852591782) (lf 15436054630) (lf 96768433111182)) (node (lf 7084382990303170461848) (lf 4722911483303528431672) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 11879456905) (lf 13893197963) (lf 10469769244) (lf 11879456905)) (node (lf 1466531) (lf 66526963769369) (lf 1597536) (lf 1466531)) (node (lf 132504104607917) (lf 1941675) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115557073053) (lf 974911) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 1204363) (lf 1728707) (lf 3178821) (lf 1204363)) (node (lf 118207768879251) (lf 53331750412305) (lf 16643981347) (lf 118207768879251)) (node (lf 15503515783) (lf 6510338139) (lf 126458199326806) (lf 15503515783)) (node (lf 4353710855362368028694) (lf 62129722499121) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 900812294115631238) (lf 56630687883271) (lf 126453501706256) (lf 900812294115631238)) (node (lf 14563877001) (lf 118211795902611) (lf 12885426234) (lf 14563877001)) (node (lf 3020251149) (lf 958565) (lf 16643981408) (lf 3020251149)) (node (lf 101717107974297) (lf 8121147495) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 9731956875) (lf 15638012103) (lf 131951596797976) (lf 9731956875)) (node (lf 1286289) (lf 4353854987594686316566) (lf 12885688384) (lf 1286289)) (node (lf 11409866894) (lf 136905372803303) (lf 16643981426) (lf 11409866894)) (node (lf 279256166205636650) (lf 136905574121656) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 10403094675) (lf 14832771277) (lf 10469916700) (lf 10403094675)) (node (lf 1482915) (lf 119311441666201) (lf 1597554) (lf 1482915)) (node (lf 1466419) (lf 1663147) (lf 1466419) (lf 1466419)) (node (lf 4228341815) (lf 576525630872207422) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1597587) (lf 1679555) (lf 3211631) (lf 1597587)) (node (lf 100615582834823) (lf 62128917192721) (lf 105565330604086) (lf 100615582834823)) (node (lf 12416524455) (lf 6376087631) (lf 14362312790) (lf 12416524455)) (node (lf 101717107859607) (lf 132506990739632) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 2885787659) (lf 127008023060679) (lf 9664692240) (lf 2885787659)) (node (lf 50031738724379) (lf 1744981) (lf 737338) (lf 50031738724379)) (node (lf 15906218155) (lf 2007269) (lf 16108003440) (lf 15906218155)) (node (lf 136902151184567) (lf 7986896983) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13892706443) (lf 15638143177) (lf 10940022812) (lf 13892706443)) (node (lf 1581201) (lf 118761685926086) (lf 12885835840) (lf 1581201)) (node (lf 11879686289) (lf 136905372803273) (lf 11879686289) (lf 11879686289)) (node (lf 1548349) (lf 576529479565541436) (lf 1548349) (lf 1548349))) (node (node (lf 14161207443) (lf 44535523139655) (lf 1335354) (lf 14161207443)) (node (lf 1482925) (lf 977398781112287384) (lf 117661569302606) (lf 1482925)) (node (lf 98968060313746) (lf 16175177901) (lf 98968060313746) (lf 98968060313746)) (node (lf 576496490592567344) (lf 8658067521) (lf 576496490592567344) (lf 576496490592567344)))) (node (node (node (lf 13355786375) (lf 1876169) (lf 85771570872336) (lf 13355786375)) (node (lf 118209782145171) (lf 132505178595473) (lf 12214550582) (lf 118209782145171)) (node (lf 15637815465) (lf 576514084926357592) (lf 16107044954) (lf 15637815465)) (node (lf 101167352037526) (lf 1085497268139327664) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624369291) (lf 127008023044231) (lf 10201022488) (lf 13624369291)) (node (lf 85772310036618) (lf 14832836821) (lf 16107044922) (lf 85772310036618)) (node (lf 11879669927) (lf 128108608413863) (lf 1876092) (lf 11879669927)) (node (lf 136902151184565) (lf 7986667575) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 13892706439) (lf 50033081278475) (lf 13087506460) (lf 13892706439)) (node (lf 352291) (lf 1777753) (lf 14362894422) (lf 352291)) (node (lf 16174686377) (lf 9150666052578913616040) (lf 16174686377) (lf 16174686377)) (node (lf 68723839311931) (lf 1056863) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7748434236364146507923) (lf 114912858300615) (lf 14362632278) (lf 7748434236364146507923)) (node (lf 1368103) (lf 423388948615217178) (lf 126457662455886) (lf 1368103)) (node (lf 16443154611) (lf 7584211047) (lf 16443154611) (lf 16443154611)) (node (lf 12953559217) (lf 8657969249) (lf 12953559217) (lf 12953559217))))) (node (node (node (node (lf 1204359) (lf 811075) (lf 3178789) (lf 1204359)) (node (lf 47832447000599) (lf 113813011087502) (lf 16107462768) (lf 47832447000599)) (node (lf 127005875314855) (lf 53332555816989) (lf 14362034262) (lf 127005875314855)) (node (lf 1499191) (lf 62129856946257) (lf 1499191) (lf 1499191))) (node (node (lf 13355901063) (lf 1630279) (lf 9664413712) (lf 13355901063)) (node (lf 1253401) (lf 50033618231379) (lf 12214747190) (lf 1253401)) (node (lf 11611234443) (lf 1035953273856082082) (lf 15435874400) (lf 11611234443)) (node (lf 66524279136281) (lf 136905641074869) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 918828892453732493) (lf 5973286983) (lf 10201284632) (lf 918828892453732493)) (node (lf 1237135) (lf 4353854988144777773126) (lf 113262583201856) (lf 1237135)) (node (lf 11812552870) (lf 127008761233574) (lf 16107061360) (lf 11812552870)) (node (lf 9150449853405433594008) (lf 4722911483302723125304) (lf 9150449853405433594008) (lf 9150449853405433594008))) (node (node (lf 14027202705) (lf 927853687049044106) (lf 15369207836) (lf 14027202705)) (node (lf 1859747) (lf 136903762043093) (lf 1876163) (lf 1859747)) (node (lf 132503030833297) (lf 15906463915) (lf 132503030833297) (lf 132503030833297)) (node (lf 103915929829532) (lf 909407) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 1335435) (lf 1859779) (lf 3195205) (lf 1335435)) (node (lf 10268893319) (lf 62127843434513) (lf 16644333688) (lf 10268893319)) (node (lf 127005875298439) (lf 6510338135) (lf 131955757547606) (lf 127005875298439)) (node (lf 4353710854812276670486) (lf 132507057660081) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 900812294652502150) (lf 118211393167559) (lf 131951059927056) (lf 900812294652502150)) (node (lf 14564139161) (lf 117661972979906) (lf 1597498) (lf 14564139161)) (node (lf 11879686315) (lf 1876195) (lf 1015904) (lf 11879686315)) (node (lf 136901614297269) (lf 8121147479) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1187983) (lf 13490512009) (lf 10201481240) (lf 1187983)) (node (lf 1581213) (lf 119311441748167) (lf 15369502784) (lf 1581213)) (node (lf 1450033) (lf 132506789404841) (lf 1015922) (lf 1450033)) (node (lf 279256166205636634) (lf 136905573990584) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 12013707411) (lf 15906513101) (lf 136349911810076) (lf 12013707411)) (node (lf 1417385) (lf 136903762043033) (lf 16644595832) (lf 1417385)) (node (lf 63225878470707) (lf 129757540335786) (lf 63225878470707) (lf 63225878470707)) (node (lf 1581121) (lf 8658067577) (lf 1581121) (lf 1581121)))) (node (node (node (lf 873787397950750854) (lf 1745091) (lf 3187075) (lf 873787397950750854)) (node (lf 118209782161559) (lf 132505178595533) (lf 13087719478) (lf 118209782161559)) (node (lf 11342766217) (lf 6376054863) (lf 786522) (lf 11342766217)) (node (lf 828762948696850582) (lf 1085497268139327664) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10403045515) (lf 127008023109831) (lf 85772107743256) (lf 10403045515)) (node (lf 50031738707979) (lf 14564368595) (lf 786490) (lf 50031738707979)) (node (lf 12685025453) (lf 1892455) (lf 1876082) (lf 12685025453)) (node (lf 101717107875993) (lf 7986896951) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 13892706443) (lf 15638012041) (lf 100066027552796) (lf 13892706443)) (node (lf 10537345169) (lf 118761685926038) (lf 136352327729216) (lf 10537345169)) (node (lf 16174686381) (lf 136905372803241) (lf 16174686381) (lf 16174686381)) (node (lf 35738222026805) (lf 576529479028670524) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 12013756563) (lf 61028331806795) (lf 12886237248) (lf 12013756563)) (node (lf 1876141) (lf 1117012018828214424) (lf 13825163342) (lf 1876141)) (node (lf 12416622771) (lf 15906480301) (lf 12416622771) (lf 12416622771)) (node (lf 576496490592534576) (lf 8658034801) (lf 576496490592534576) (lf 576496490592534576)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 100065222246416) (lf 10134610055)) (node (lf 12282159239) (lf 132505178579089) (lf 12214599734) (lf 12282159239)) (node (lf 12416524425) (lf 576514084926357584) (lf 933978) (lf 12416524425)) (node (lf 100617260679318) (lf 531488535422451762) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13624500363) (lf 7896134315035445444742) (lf 105563317338136) (lf 13624500363)) (node (lf 414364153013288972) (lf 16443449557) (lf 933946) (lf 414364153013288972)) (node (lf 11879669903) (lf 127008828350631) (lf 131956831289446) (lf 11879669903)) (node (lf 136901614280857) (lf 2039929) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1695887) (lf 12175202411205714526218) (lf 113260167282716) (lf 1695887)) (node (lf 811043) (lf 66526963769431) (lf 737347) (lf 811043)) (node (lf 12953460881) (lf 1941731) (lf 12953460881) (lf 12953460881)) (node (lf 68723570860061) (lf 1056831) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 86321931657363) (lf 114912858267791) (lf 1335386) (lf 86321931657363)) (node (lf 56628540153895) (lf 423388398255423514) (lf 131955220676686) (lf 56628540153895)) (node (lf 12685090997) (lf 7584211023) (lf 12685090997) (lf 12685090997)) (node (lf 12953526449) (lf 8657969217) (lf 12953526449) (lf 12953526449))))) (node (node (node (node (lf 1335431) (lf 1630403) (lf 3326251) (lf 1335431)) (node (lf 10268893331) (lf 1712209) (lf 933923) (lf 10268893331)) (node (lf 12282290311) (lf 68725718605853) (lf 14362083414) (lf 12282290311)) (node (lf 4353710855362368127014) (lf 62129856946225) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 13356032135) (lf 56630687948871) (lf 9664462864) (lf 13356032135)) (node (lf 12416393367) (lf 63228026216531) (lf 136351656640566) (lf 12416393367)) (node (lf 1417387) (lf 827491) (lf 16107044960) (lf 1417387)) (node (lf 66524816023577) (lf 134705476960436) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1171471) (lf 14027399367) (lf 10201333784) (lf 1171471)) (node (lf 10335993998) (lf 4353854988144777773078) (lf 117660629778496) (lf 10335993998)) (node (lf 11812552846) (lf 1908841) (lf 136355548954736) (lf 11812552846)) (node (lf 9150449853405433495704) (lf 136904835801273) (lf 9150449853405433495704) (lf 9150449853405433495704))) (node (node (lf 7674638247921714299016) (lf 14027432139) (lf 126454307012636) (lf 7674638247921714299016)) (node (lf 10773348927599370633250) (lf 119311441764505) (lf 15436636262) (lf 10773348927599370633250)) (node (lf 132504104607913) (lf 1859787) (lf 132504104607913) (lf 132504104607913)) (node (lf 4362592315) (lf 909375) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 1597579) (lf 11953940565911115726914) (lf 3342667) (lf 1597579)) (node (lf 12282175639) (lf 53331750395921) (lf 1335420) (lf 12282175639)) (node (lf 8486322021408760414342) (lf 6510338127) (lf 14362230870) (lf 8486322021408760414342)) (node (lf 101717107957927) (lf 132506789224625) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 900812294652559497) (lf 127007486189767) (lf 9664610320) (lf 900812294652559497)) (node (lf 7969822186296669536392) (lf 116562394103954) (lf 13825065018) (lf 7969822186296669536392)) (node (lf 12684992683) (lf 1908965) (lf 15436914790) (lf 12684992683)) (node (lf 106115288719529) (lf 8121147447) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 13892722831) (lf 14564335817) (lf 136349643374616) (lf 13892722831)) (node (lf 1253521) (lf 119311441649815) (lf 126456722931776) (lf 1253521)) (node (lf 62126769446929) (lf 136904835915977) (lf 16644014200) (lf 62126769446929)) (node (lf 279256166205571098) (lf 136904768684216) (lf 279256166205571098) (lf 279256166205571098))) (node (node (lf 10403111059) (lf 15906611405) (lf 10469998620) (lf 10403111059)) (node (lf 1482921) (lf 136903762026649) (lf 1015875) (lf 1482921)) (node (lf 100617462112403) (lf 1941613) (lf 100617462112403) (lf 100617462112403)) (node (lf 35738356260921) (lf 8658067569) (lf 35738356260921) (lf 35738356260921)))) (node (node (node (lf 1105927) (lf 1679561) (lf 3219847) (lf 1105927)) (node (lf 12282159251) (lf 114912858316945) (lf 113261912113206) (lf 12282159251)) (node (lf 15637749927) (lf 53332555800657) (lf 1876058) (lf 15637749927)) (node (lf 101167352135846) (lf 132506990543024) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 11476787339) (lf 118211393151111) (lf 10939990040) (lf 11476787339)) (node (lf 10537361555) (lf 16443416787) (lf 1876026) (lf 10537361555)) (node (lf 15906250925) (lf 4353927054535982366758) (lf 16643981413) (lf 15906250925)) (node (lf 136901614297257) (lf 7986798679) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1171591) (lf 1663051) (lf 10469457948) (lf 1171591)) (node (lf 12953297049) (lf 118761685827734) (lf 12885917760) (lf 12953297049)) (node (lf 12953460905) (lf 8855486620552901755048) (lf 12953460905) (lf 12953460905)) (node (lf 35738222026797) (lf 1056887) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 14161240211) (lf 4058707078566841499662) (lf 1597603) (lf 14161240211)) (node (lf 1876149) (lf 423388948615282762) (lf 13825212494) (lf 1876149)) (node (lf 12685058227) (lf 132507057627309) (lf 12685058227) (lf 12685058227)) (node (lf 576496490458316848) (lf 8658034785) (lf 576496490458316848) (lf 576496490458316848)))) (node (node (node (lf 11208351879) (lf 1876173) (lf 9664151568) (lf 11208351879)) (node (lf 14429642887) (lf 941365585509941392) (lf 15369420854) (lf 14429642887)) (node (lf 15637881001) (lf 576514084926324816) (lf 16643981402) (lf 15637881001)) (node (lf 1515577) (lf 531487984525656114) (lf 1515577) (lf 1515577))) (node (node (lf 7453250302387237781643) (lf 8486430125394151096454) (lf 13087473688) (lf 7453250302387237781643)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 16643981370) (lf 8117414155484147122316)) (node (lf 11879637135) (lf 127558852821190) (lf 15435972710) (lf 11879637135)) (node (lf 136902151184553) (lf 4722911483303528562776) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 1187857) (lf 13893214411) (lf 117658213859356) (lf 1187857)) (node (lf 1368227) (lf 53332287348761) (lf 1597530) (lf 1368227)) (node (lf 16174817457) (lf 15906660523) (lf 16174817457) (lf 16174817457)) (node (lf 68723839311901) (lf 974959) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 954862087519248530) (lf 114363102478534) (lf 1335392) (lf 954862087519248530)) (node (lf 12282306727) (lf 53332555817045) (lf 13825359950) (lf 12282306727)) (node (lf 16443187381) (lf 7449927759) (lf 16443187381) (lf 16443187381)) (node (lf 106115490054320) (lf 8657838145) (lf 106115490054320) (lf 106115490054320))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15461bd837d09f5 0xa022a9c24f0445 0x14aa2aac285048e 0x11222abc5250692) (w 0xb8c225455985c6 0xa022adc5470a4e 0x14922aec04f052e 0xbd22acc5410ab2)) (q (w 0xbac111455f849e 0xd241d583be85d7 0x14f4149842a8ac3 0x7a40d181868ac7) (w 0x159e08b835a8acb 0xa0c2b4c2670aa5 0x146c18284688ad7 0x15be0ec84688adb))) (q (q (w 0xc7a2b8c347077d 0x7a424845738526 0xc34282457583ce 0xc4428a45778616) (w 0xa122bbc5770a0e 0x8d428c456b8ad6 0x28406345798a0a 0x92c19d83588af7)) (q (w 0xe6413683928afb 0x6600c802c8aff 0x1606123824f05ad 0xf122c1c349066d) (w 0xa5411145858692 0x5c22c3c247047e 0x76c0f8417182ea 0x162e08483408b13)))) (q (q (q (w 0x163626d847b0029 0x7ca2c7c05d092d 0xfcc296459183ce 0x137c23e80148b27) (w 0x123c278801488fb 0x130c23a801489bf 0x11fc271801488eb 0x12b4239801488ff)) (q (w 0x13c605b80b908e7 0xbaa2cac23504fd 0x17427b42eb85ce 0x14b418585208b2f) (w 0x125423880148b33 0x166e092814688e3 0xf322cec1090339 0x6e40cc459f85da))) (q (q (w 0x168e0a880f88b43 0x3e22d2c05d028d 0x3e223dc50908f6 0x1312247c53b091e) (w 0x168a2d3c4d106fa 0x38c0ce45a382ae 0x14406345a981be 0x81c10582d88b57)) (q (w 0x16be02e80c68b5b 0x16c626383b309a5 0x14aa2d9c15f03fd 0xd0a2dac3f107da) (w 0x9022dbc103069a 0x4241a145b9840e 0x16f6084814a8b77 0x16fe0ed81d908dd))))) (q (q (q (q (w 0x170625c81d908cd 0x170e26482a709a5 0x1716103820d0689 0x16a62d685a90029) (w 0x11e626c84790029 0x15fa03fc17900fd 0xdd41b645c782aa 0xb521bac25f024e)) (q (w 0xb9e17385c98556 0xe5c1c9825106b1 0x17360bd81728b97 0x173e07f81570291) (w 0x17461db83b10a1d 0x174e19783330795 0x175612782530731 0xa1412782670541))) (q (q (w 0xc1c28a45d78506 0xde22ecc4630a5a 0xa822edc33104da 0xf0a2eec219043a) (w 0x155c1e245df8746 0x178e0ef81f08bc3 0x7160e380ef0389 0x2ea0e3c16d0399)) (q (w 0xb8c1e145e5800a 0x17a61ed85848bcf 0x6322f5c1dd039d 0xc4c28a45ed82da) (w 0x105420045ef89ee 0x17c60ee83d2882b 0x100620184010001 0x179a201c2470b71)))) (q (q (q (w 0x6840c545e7834a 0xa1420182808be7 0x17d60a681f28807 0x17de0d081a3089d) (w 0x17e60b381e503fd 0x13d22fdc0ed01de 0x17be2f7830b061e 0x7422fec2990445)) (q (w 0x31a2ffc3e902da 0xcb419246018102 0x17c4231432581ca 0x12d423f80b70bb2) (w 0x7d2301c52d07b6 0x4840a546058346 0x5b40c3460781f6 0x182e040818a8c13))) (q (q (w 0x4d60978135028d 0x7fa306c111028d 0xa64141460f835e 0x149418585188c23) (w 0x18561d185028c27 0x13522f4c3e10bd1 0x8c0634617834a 0x2040c6461980b2)) (q (w 0x132c18584c88c37 0x187e11a82848c3b 0xf02310c1dd08b1 0x17414043c18692) (w 0x189601c81468c47 0x189e011802705ad 0xd62314c0f302d1 0x18ae1c883970236)))))) (q (q (q (q (q (w 0x722316c23705b1 0x5fc1d3462f81da 0xcda318c3c9079e 0x52a319c3e507c2) (w 0x17414246358252 0x10fc21b80148c6f 0x420a840a886f 0x3a400a4001841e)) (q (w 0xf24199863081d3 0x1414059845e8817 0xfc41ff84d6882b 0x179e1d785e6887f) (w 0x168a31cc33d0649 0x5bc0cc463b8352 0x168e2d1863b0c7b 0xfaa31dc3a907d5))) (q (q (w 0x231fc30b07e2 0xd0a12cc25904b6 0x178a12dc251048e 0xfe40f845e387e6) (w 0x6c126802c8c83 0xd2c1cc401b823a 0xaa41528000805b 0xe4c1bb82228003)) (q (w 0xb8c1e2411d8baa 0x8d416c42a58692 0x1836306814a8553 0x190e01d80350501) (w 0xb22322c3ab07d5 0xa2c13b46478102 0x1926182831a84ef 0x192e082834d0681)))) (q (q (q (w 0xc7a326c3030635 0x89c164464f8516 0x194e18183d08ca3 0xc7232ac3090635) (w 0xc0c18c4657850e 0x77405981cc8cb3 0xa04010827e8cb7 0xc72120c27f0482)) (q (w 0x89c162465d8512 0x198618582f68cbf 0x662331c1190335 0x4141a0466580e6) (w 0xd04013823c8ccf 0x159c1a24669867e 0xd2c1e44567867e 0x198618186608cd7))) (q (q (w 0xf3c336c11706ad 0xb6404a82f48cdf 0x69c0f8467185a6 0xeac1fa83be8ce7) (w 0xc0c18e43f58692 0x19de05982fa8ceb 0xb4a33cc0c90175 0xd2c1c8467b846a)) (q (w 0x19fe11282788cfb 0xf32340c1a103e9 0x83419246838366 0x6608a8018864b) (w 0x18e2036c06d00fd 0x38c0b9407f840e 0x5ce19983a6822b 0xaba11ec2070479))))) (q (q (q (q (w 0x82413242af8416 0xab610582ac84cb 0x43a158c20b0561 0xcbc2be410f81be) (w 0x8fe103823e874f 0xd5a2b4c2090ad1 0xcbc1ad4357865e 0xde6198837886b7)) (q (w 0x5c21acc32f06b1 0x38c2e6417181c6 0x36e06d81228afb 0xc8a091c20104b9) (w 0x22c17340dd81ba 0x9761fb85e68117 0x15ca173c0510c69 0x81c2c3432387f6))) (q (q (w 0x15861fc85608ae7 0x6322c3c0110b45 0xc3416445a383d6 0x96610082588b9b) (w 0xc7a2f3c3ff0635 0xc2c3264635861e 0x610180008c73 0xa92342c30b05f1)) (q (w 0x79c2c442a587ee 0x39e20280e68d0f 0xe02107c40d041d 0x105c20843818826) (w 0x83e20b820e880b 0x52203c409080d 0x3ac00a40df81be 0x396072801481d7)))) (q (q (q (w 0x52070c0e10029 0x120400a40e381c6 0x103624480148813 0x52208c4850029) (w 0x123400a441388a6 0x1e00380f8802b 0x3e2006c00d01f1 0x11dc07c40118022)) (q (w 0xc9c10280dc81f3 0x81608b83a681bb 0x3e2072c20d01c9 0x139c20440f989ca) (w 0xe9e275840c864f 0x104a204c4e90821 0x13b400a440d88b6 0x10461d78564802b))) (q (q (w 0xa92209c3f10c71 0x60c00842a58756 0x105e112827e8307 0x38a0b8c19102e1) (w 0x16420c8c00d000e 0x214163445383b6 0x27404b80e488b7 0xd2c2fa839888ef)) (q (w 0x12411482788903 0x2cc17c404986fe 0x12161b983968453 0x177a244c01f01bd) (w 0x69c2c2448d8752 0x13a6153865e89cb 0x17c21fac3a307e9 0xa8c16a44ed860e))))))) (q (q (q (q (q (q (w 0x17d60ec81f28acb 0xe4231cc02105b1 0x5342c845718ae2 0xbdc13983188b23) (w 0xb52139c2a7058a 0x1cc157465f8122 0x8cc344c2d705a6 0x1a2e04882d68467)) (q (w 0x1a361cb82510725 0xd02347c289063d 0xb5a348c3450496 0x1d40cc46938476) (w 0x86412386888d2b 0x8ce10c82328d2f 0xc7234cc19f0789 0x67c0f8469b8612))) (q (q (w 0x120632b84808d3b 0x7fa32bc09f0d25 0x5d408a46938366 0x43434fc19d0336) (w 0x11c33f410d813a 0x15a2350c0c705ae 0xd4c1114569856a 0xba417282228d47)) (q (w 0xcfc12486688d4b 0xbc417782228d4f 0x19ac15f863085df 0x9ac2a942bf8696) (w 0xd4c318426b8576 0xdc41c842f18432 0x86412886308aa7 0x1aa616d84128c63)))) (q (q (q (w 0x1202274c3b109d1 0x95c20b46ab83b6 0x88a20bc2c505ee 0x8d419f46ad86e2) (w 0x1ac615382c48d5f 0x1722359c3a107a5 0xe941e646b58132 0x116e16f845a8d6f)) (q (w 0x1a2220bc2a7082d 0xa02344c219045a 0xe8c1e946b9806e 0xc641c283d08d77) (w 0x9a41c843198746 0x9a614a834b0b2a 0x17f21c2c25f04fd 0x97c12043d1852a))) (q (q (w 0xd2c3574241842e 0x8e611c82848bfb 0x19ea35ec2b5055d 0x1afe11a82d700e6) (w 0x1b0603b806f0551 0x7061a881c1079d 0xb1a361c26d0445 0xbac34546c5854e)) (q (w 0x1b1e18282fa8d17 0xe42364c2a705ed 0xf3a137c22304de 0xaf40b946cb837e) (w 0xf2a367c3cb0d9b 0xf7418f46d18302 0x66c04b81148da7 0xf742ef46d5832e))))) (q (q (q (q (w 0xf741e245df87c6 0xf7435d43c587c6 0x8c03980de8daf 0x1b6e03280d88db3) (w 0x11c236ec3050bcd 0xc242f346df816e 0x1b8634d84548bcf 0x129a371c37d0b1d)) (q (w 0xc1418e46e5834e 0x1ba618f849c8dcf 0xc8a375c283092d 0x2e436f46ed85c6) (w 0xb7c186831e8dbf 0x1bc61d883ea8ddf 0x11c2379c25f0ab9 0x1bd624f8011001a))) (q (q (w 0x1b8e1be86e30dd5 0x1072375c28b0839 0x175437bc1610c9e 0xf941ec82db093a) (w 0x15aa37cc37d0946 0x92437c84970b1e 0x1be624f84950432 0x1bd237dc3050d09)) (q (w 0x154c35246f5800e 0x9cc25084990696 0xb6c24f849506fe 0x154e1f283df07b2) (w 0xc0c1398417092d 0xe8c1ec865284e7 0xdbc254849d082f 0xe8c2b84653894a)))) (q (q (q (w 0xf7c1ec82db0ca6 0x125a2b8c4a9094a 0x12741818553070a 0x12542b884a70d4a) (w 0xe1625484a5093e 0xf941ef83d904e5 0xdfc24b42738952 0xb6c139849c8aa7)) (q (w 0x126c1c28499094a 0x9cc37184a284e7 0xf941ec865884e7 0x1ba22b8c287070b) (w 0xa1c1f283d905b6 0x51a139c2730ca7 0xe340a3465982c2 0x1bf60aa81468dc7))) (q (q (w 0x52a37fc0550509 0x1ac2380c60d021e 0xf7c139822505b6 0x1ac424c470387ca) (w 0xf7c16d84a1046a 0x1294139822507ca 0xdbc20b43df8936 0x129c37c849f0c56)) (q (w 0x1c0c24c86a50ae2 0x129416d849f092a 0xf7c1bd84a3066a 0x105e254849b093a) (w 0xa041b6813d072d 0x105c12f829506e2 0xcd41bd83250946 0x5840a443df87be)))))) (q (q (q (q (q (w 0xb6c37b8398882f 0xdf425183e507b2 0x15c632983df092e 0x514315c363072d) (w 0x15c437b833b0ca6 0x9cc1f283d905b6 0xdf4251837f0942 0x9ce24e83df092e)) (q (w 0x18d21efc05d0505 0x127c37a45718516 0x194e08b810e8c6b 0x1272370c0cd0dc1) (w 0x1baa37ac41d0516 0x1b12375c58f009a 0xa3420e46c58766 0x1b6416b46f78946))) (q (q (w 0x5542e542d385a6 0x99c14f46d981da 0x1c0e02e85ee8df3 0xb5a382c1a1088d) (w 0x1c407146bd8d7a 0xbd40d980d88e0f 0x1576056821d0aba 0x1c261c981330021)) (q (w 0x6e4385c1fd01b1 0x6642be83ca8e1b 0xd5c31985570e1a 0xe341b6470d8a4e) (w 0x89407d870d00fe 0x8d4087861300ca 0x160431b81470c1a 0x190c01d803905ce)))) (q (q (q (w 0x17bc001800b0172 0x1c3638180c70aee 0x149c35284e50a55 0x111c06c81610de6) (w 0x7f416d80ad0c3a 0x184c380819905aa 0x1b0405b807500ee 0x148c1f083db01be)) (q (w 0x31c2bb85ef09c6 0x1c3e38181470e1a 0x15a6141856905ad 0x1c4611b862d0c6e) (w 0x118c1f485eb0b31 0x48405b80b1096a 0x148c38880df0e1e 0x1c0c06384e30e1a))) (q (q (w 0x60a2f5c5770bde 0x132c0ab81fb03fa 0x166430184530742 0x1d4035814d025a) (w 0x17ac23f81490296 0xf6c063870d0e22 0x12d42f787030a46 0x17fc294406b8aee)) (q (w 0x127428a84630166 0x15dc0a581210142 0x60e38184b500d6 0x3342ccc6810c39) (w 0xf6c0a4814d0306 0x1274048844707d2 0x1c0c03585770142 0x168c0b685288307))))) (q (q (q (q (w 0x60c07d83e10102 0x1ac050849d096a 0x92411f406b8aee 0x15de16c82d50307) (w 0x66a2d1c14f08a5 0xe8c12e45eb8212 0x38406f814a84bb 0x81c10486368c07)) (q (w 0x17404f87108e07 0x17fe2ff851c8e1b 0x4427281ad0a3d 0x11140b081530a36) (w 0x161c056861d01b2 0x183438081470332 0x184c16a82db06d6 0x1b0405b807500ee))) (q (q (w 0xf841ed803b08fa 0x1414386805d018e 0x1ac1858517061a 0x2b406c46c18bde) (w 0x51c0cc80650b0e 0xa6c28d45878e02 0xf6c30e80d909ca 0x18dc2bc862307c2)) (q (w 0xb5416d80b70d82 0x17bc02e80c700ee 0xc2c222830d0a0a 0x1c2415043e180d6) (w 0xd641f080d30352 0x2b42ae86a50a3e 0x6740cc80ff0276 0xb542c3822d0e06)))) (q (q (q (w 0x31c05b807500ee 0x188c31b823508fa 0xc34282870d0d82 0x174035830b0a2e) (w 0x17fc24d43e18bde 0x2c42c3812107c2 0x188c31b82350966 0xb5405b80750d82)) (q (w 0x145c386847d00ee 0x14142f7805d018e 0xf86035830d0616 0xbd22aec0ad0e15) (w 0x57c2ee83570796 0x161e032855d01b2 0x147c28d83490c65 0x161c17582ed052a))) (q (q (w 0x1c0c2ae81990afa 0x2c1168579044a 0x8d4380860d0172 0xc34282870d0c6e) (w 0x3ec035830b0a2e 0xe40a380650296 0x1b0431180c707c2 0x3622bcc5ef00ba)) (q (w 0x1774057858782be 0x63c08a82af02f2 0x1c040a580b90016 0x51c032802b046a) (w 0x1b0431b822d0c46 0xe430685170e1a 0x17bc02e80c707c2 0xc2c282857905aa)))))))) (q (q (q (q (q (q (q (w 0x18722bcc06b061a 0x6640cf81fd03ea 0x1c040a3814d0af2 0x18dc11a83e10072) (w 0xfa41ed80c70d82 0xc34282870d00ba 0x17bc035830b0a2e 0x8d401e870087c3)) (q (w 0xf222bcc2830502 0x70c0b4817f071e 0x1940fe8119038a 0xfa41ed8680838b) (w 0x28424d8091088a 0xc34185850507c2 0xb8c2f445ff80d6 0xd5c1e7851f034a))) (q (q (w 0x18740ab815f0a36 0x8b416781c50bfe 0x1c04092803d0c6e 0x126c04884450c26) (w 0x26423e8579029a 0x145c38683e10142 0x17bc02e830d0a0a 0x1a5a0e2c06b0616)) (q (w 0x1940af82a10bae 0x98402e80a10af2 0x11f40e282350c6e 0x141438683e10132) (w 0x1ac1858517061a 0xf6c0a685990bde 0x126c048844507d2 0xc3428283e10142)))) (q (q (q (w 0x51a0e2c06b0616 0x1740e282618252 0x1c341f0809908fa 0xc2c28b830d0a0a) (w 0xcda035c5ef00d6 0xad416b41c5844a 0xd1211bc2370c5a 0x1415743db846a)) (q (w 0x14e211bc62d046e 0x1abc29743e18ba6 0xaa22bcc32d065e 0x15a611a861f0ad2) (w 0xb3615a82cd0ad5 0x1666129824b05ad 0xb6416a80210305 0x7c01083448307))) (q (q (w 0x17be17a82d48bd3 0x17fe04e80970b19 0x2743834613818e 0x184230ec19b032e) (w 0xd2c1a042318462 0x18b614c85b88c23 0x16e2319c5d50d59 0x9242dc46ad8496)) (q (w 0x1b061a983908d5f 0x1a3a384c22704f1 0x1c2e268868f87f6 0x141222dc3bb08b5) (w 0x1b1a387c49b0776 0x57426946c787d2 0x1c1d34711885e 0x1a389c535001a))))) (q (q (q (q (w 0x11ca38ac15702a2 0x1c5e25b800d000e 0x1c66006800708f9 0x1c6e23881eb08e5) (w 0x1c7625981eb0935 0x51238fc3a309d9 0x3400380e101be 0xc1424d472181f2)) (q (w 0x51401a84888e47 0xa9c3424489828e 0x1c8600887208d0b 0x1c006801108e9) (w 0x15c23a4725899a 0x1ca618486d68e4f 0x1cae028805701d5 0x1c9a396c0750339))) (q (q (w 0x15c070472780a2 0x5540a28149024a 0x1cc6056865e8e5f 0x12aa399c2dd098d) (w 0x42439ac49303d6 0x1ce6145831c8e6f 0x135239dc6910479 0xc1c0ee81b90dae)) (q (w 0x3240f584590926 0x34425584c909a6 0x46408981448daf 0x34436b84d68e7b) (w 0x1cfe093814a8daf 0x13041f483dd0d35 0x115c25a81e70516 0x31c026841f0192)))) (q (q (q (w 0x1b5c0f385af095e 0x1d0e02b80c68e83 0x1d02369c3e90da5 0x15d436b40a7814e) (w 0xa2c14984fc8e83 0xc0c182846e8e8b 0x1d26083814a8e8f 0xa4c373474b8e82)) (q (w 0x12ec20f84570966 0x79c1f483dd016e 0x115c37384b28e9b 0x107c23982930172) (w 0x79c1f483dd0976 0x54c25a874d8e9a 0x79c3a5814702aa 0x29c06180a70dae))) (q (q (w 0x1d3e25b80108e97 0x79c3a587518e2e 0x1d040da81ab0dae 0x1d4e0f387508e97) (w 0x41c3aac0570291 0x6ac0da8753025a 0x1d4e3a586d70e82 0xf7425a82dd0c91)) (q (w 0x6e425884bf07d2 0x12cc05b84570e82 0x1d2c01c875308e6 0x1b5e36b81e7014e) (w 0x1cc233cc0050cf1 0x1b5c33c85a900ee 0x1d04047874b0072 0x177431140a7814e)))))) (q (q (q (q (q (w 0x6cc2e582f506d6 0x42411f813b0226 0x3d412480a1033a 0x1a9233cc0d90266) (w 0x34c03381c9052e 0x3cc07a81310cf2 0x4ec00d81130b5a 0x2840ce8109047e)) (q (w 0xa9426841318492 0x132c03384d50536 0x133426780430d4a 0x19e606986f3087a) (w 0x6a4390822105e9 0x4c433c80d90366 0x67c084813b047e 0xb5412480b70b5a))) (q (q (w 0x30c03b82d90036 0x16a403a819d0226 0x12f200dc0a1014e 0x6b425f84c1091a) (w 0x79c25b81310022 0x67c1ee80c30036 0x67408980b7014e 0xb6416a82db00ea)) (q (w 0x6e05085a900ee 0x12ec098c1610ab9 0x1d3c0d684bf09ca 0xf740f3843b0972) (w 0x44c05b80a707c6 0x1d40ce810905b6 0x1236050807705aa 0x1342098c13105a9)))) (q (q (q (w 0x6b426a81310b0a 0xf7424684cf0e4a 0x44c05b819f07c6 0x42403b82d505b6) (w 0x2840fe8075033a 0x4c40a980d88263 0x2dc053814703fa 0x6e050801b0b52)) (q (w 0x6a098c1090305 0x1bec265401b8186 0x13960d68724891b 0x2c422c848d0991) (w 0x15dc151801b0172 0x115a246c0a10212 0x2e405884b50df6 0x28408485770546))) (q (q (w 0x6c24681e70966 0x190c36d8488891b 0x2c2d680a7091a 0x28400d80b90072) (w 0x11a4347845c891b 0x13d4347851a8abb 0x19e61f4855d0df6 0x10d236bc3e905f1)) (q (w 0x111236dc46d05c6 0x18923a0c51f05c6 0x6c01a848d03fa 0x4243118576891b) (w 0x1234173474b8142 0x16641ac401b8036 0x1d3e1468278891b 0x193e1f483dd0c9d))))) (q (q (q (q (w 0xa2c32782db0d41 0xf9c257841f096a 0x15ec02e804d07d2 0x1a823a9c0a10036) (w 0x2841f483e70516 0x14ac2c185268d43 0x149426581b30732 0x8941f383e30d42)) (q (w 0x1e40ce80fb05ae 0x13f2350c0a105aa 0x6cc1cc8501054a 0x131422084fb0b2e) (w 0x15ec053819f0d42 0x1bee05986fa8d43 0x109c21280cd0836 0x1a5c2cc86a10842))) (q (q (w 0x674084813f047e 0xb5416b82a300f2 0x1442d4805d009a 0x1a860f380a10af6) (w 0x1d5e15186fb0849 0x4c43acc1270289 0x7f420d80110eae 0x10a406681a9035e)) (q (w 0x1740268421084e 0x2842bd80510b52 0x4c600d875303ce 0x6bc0fe87590021) (w 0x5d432784c509f2 0x10a616d8109033a 0x146c28c82a50889 0x19e42ae80b30a3e)))) (q (q (q (w 0x67c1f480cd0732 0x175426844f9814e 0x10f426784d5054a 0xbd4246855f09f2) (w 0xb6c0f380a7033e 0x67408982ab0546 0x2842bd818300f2 0x1c9408e870a854b)) (q (w 0x6b41e384cd098a 0x44c09f82a50366 0x60c1558079033a 0x2842d683e90852) (w 0xb6c0f3857b00ba 0xe642f08526823b 0x60c24682ab0abe 0x29c0cf83e307ba))) (q (q (w 0x6bc0d9852b05b6 0x87414f8396854b 0x13e608487588853 0x6bc0fe8011054a) (w 0x47429184cb0352 0x16a402e86a10262 0x28400d857b00a2 0x43200dc75303ce)) (q (w 0x5d40ce410d800a 0x47605381c9020e 0x4c608c81130ea9 0x15c152c0bb018d) (w 0x47406680050006 0x157600d80a10262 0x17560a4873f02d1 0x178638b81e70e49))))))) (q (q (q (q (q (q (w 0x2ec06580570ba9 0x15c06385e10e5e 0x15740d981ad020e 0x6c00180050262) (w 0x1cd200dc0a10b5a 0x14438d41318aea 0xe405d455d80ae 0x7f40a185d5819a)) (q (w 0x6c2ae8131018e 0x1c5c0f586348bc3 0x1c6c04f85e08cf3 0x19e40a88143024a) (w 0x4c40dd81bf0aba 0xc1422b41438036 0x7ac25b45e1896a 0x1d62350c0110c6a))) (q (q (w 0x6fc0a186a102a2 0x50e00d81310376 0x1c2e16a82db0c9d 0xbe6059830505f1) (w 0x127438582a30e3a 0x4c41f480cd08aa 0x10740f5858f0132 0x1c2e0f58147009a)) (q (w 0x1576385855d028d 0x6fc0f5863502a2 0x1c2e00d81310376 0xa9607080230549) (w 0x7ac31a81270e15 0x6c09881bb037e 0x1a8409381468e17 0x51c09282a48d43)))) (q (q (q (w 0x6fc0dd86a10cf2 0x7f40a184ad019a 0x50e385801b0262 0x12bc14586e70e39) (w 0x107c25a814300ba 0xf7406680d308ae 0x6c385813107d2 0xf74324871c8287)) (q (w 0x127417180cd08aa 0x10e40a184a70262 0xfa400d81eb014e 0x15c089810e854b) (w 0x12f2089c147028a 0x6c24884c104ba 0xa9421d8143097e 0x50e15284b5014e))) (q (q (w 0x9761f483dd0c91 0x16a2152c09f0e85 0xc2429046798142 0x13fa350c74708c2) (w 0x1a8418d46158c2a 0xf8c1ee83c28e17 0x177e17185de8e2f 0x176233ac2930ce9)) (q (w 0x8c0a445d98d42 0xc941b6471b803a 0xf34129866c8e3b 0x864337472f8796) (w 0x19be3978173057a 0xe4a39ac21d053d 0xa9c1cf47478696 0x1d560df83ca8ea7))))) (q (q (q (q (w 0x153a3abc3510681 0x16d62da852d07ee 0x10fe21f85930995 0x12a22c9c1b3032d) (w 0x57c25182930dc2 0x1b86069841d093a 0x50c1e6818103c9 0x15723adc1eb0932)) (q (w 0x1b840ff875b025e 0x127416f84990286 0xfa41ee82db019a 0x15760f581e70926) (w 0x157425382e30939 0xf3a2aec1eb0872 0x37c30e46e18366 0xb7417084468eb7))) (q (q (w 0x113c16f852a85c3 0xb8c22142e185c2 0x1e408a444f8a0e 0x89c19b475d82f6) (w 0xd5c1c78146866f 0xb9c30e425184a2 0x1d8631b84c48ebf 0x10f426382df0995)) (q (w 0xb8c265476383ce 0x6643ae83cd09aa 0x1d8c050801b05aa 0x15740f382db087a) (w 0x1dc2ea84888037 0x113c28845d58416 0x1d960d9876385c2 0xe405d80750332)))) (q (q (q (w 0x30c060814705aa 0x17562ea82db019a 0xfa423682f90a55 0x1774311823e85f3) (w 0xb5416b82af0432 0x1a0c17082f9089e 0x1d405d857d0076 0x66c0cc8109020e)) (q (w 0x57c16d80cd0182 0x6c2ae85d503fa 0x1a0c3b1405f80be 0x66416a80750afa) (w 0xa8c227c2db0182 0x15742ea81fd00be 0x1a0c218405f8036 0x109c0cc875d05c6))) (q (q (w 0x57420c80c1089e 0xb6c2ea81fd00be 0x13ca02fc01b0aba 0x65a227c44105be) (w 0x1d740cc45d582f6 0x14140d9868305aa 0x145417182df0a3e 0xb6c02f84450182)) (q (w 0x163202fc01b0aba 0xd4c21447678b52 0x1a0c370866f02e6 0x113416f85288853) (w 0x1d960a187648ed3 0x66402880790b51 0x2842bd82a505aa 0x1c8409c8428854b)))))) (q (q (q (q (q (w 0x3fc084817b03fe 0x66c0cc805d027e 0x10a634185d3018e 0x57c2d981350e41) (w 0x11123b5c5d30cde 0x1b261f482df0d92 0x145423184ed0a59 0x17641ee87690d92)) (q (w 0x117c20a86c68d93 0x95c36485050a0e 0x85c06f8045007e 0x7fc336813b0422) (w 0x1dac07981810b66 0x27437080ff0742 0x174c2be81970212 0x10a404b80c5019a))) (q (q (w 0xa943b1868301a6 0x6c2ae876500be 0xdc0a2401b85b6 0xb7434584c6806f) (w 0x95412683cf09aa 0x3fc083802b042e 0x130c26682db0336 0x1ccc26a403f811e)) (q (w 0xae4160865f079a 0x32401f80af00da 0x23c0cc82db019e 0x34405381310996) (w 0x52200dc01b03ce 0xaf43194037806e 0x52201fc3cf0796 0xa0a022c11b022e)))) (q (q (q (w 0x161a02fc6ad04a2 0x1b603282a105d6 0xf22126c2270b99 0xccc110832f05e6) (w 0x101c20742218436 0x128c144849684ab 0x101e10e82f28573 0x17fa207c32f0cd9)) (q (w 0xfcc229455d8142 0x64600881908afb 0x1aea14cc2990d81 0xc4436245ff87da) (w 0x197e09386fc8c67 0x13a2336c24f0d2d 0x86c17843138626 0x13a61d986b085e3))) (q (q (w 0x184a345c30f0d1d 0xfec32e46138af6 0x168e1fe85a28cbb 0x1cba166c20b0599) (w 0xfb431d468f8ba6 0x1a5e1f983d287db 0xbf2339c3f70ce5 0xc2c18e42fd8622)) (q (w 0x1aee0f486808d5b 0xc7a18ac3150589 0xf9418c46c187ee 0xf960f386aa8633) (w 0x642355c30b0635 0xc3422d419181f2 0x116e18884e8861b 0x1972274c2e90d11))))) (q (q (q (q (w 0xc2c36e430f861e 0x1b2607a86d88cbb 0x114a34dc3f10d35 0xc44358445387fe) (w 0xc661ec83188623 0xf9202fc60d00bd 0xffc24043d987fe 0x120600e863887cb)) (q (w 0x1ba231cc1070d3d 0x7ac00d83e907ba 0x1b660c087208d63 0x179236ec0b30d09) (w 0xdac0a546e98006 0x1bda397c2870502 0x125c0a4815d02be 0x1ac40f581310e5e))) (q (q (w 0x4c406986f48def 0x194a37ac6b103d6 0x1272397c0270676 0x128c069841d0526) (w 0x1cbc09883990e67 0x125c35882870506 0x1bd637b81eb0dea 0x4c437a815f0e65)) (q (w 0x127237ac6b103d6 0x7ac35886f50dd6 0xcbc09c872083d7 0x1952358c399072e) (w 0x10ca37ac3e907ba 0x117237bc5030516 0x1bd2399c41b0516 0x6a40ff47658036)))) (q (q (q (w 0x6bc0d487208ed3 0x3c00984748ed7 0x1dbe0ee85fe8edb 0x64231ec0970c79) (w 0x18740cc80ff090a 0x25c00580130c7a 0x13341aa84e5090b 0x13961cb83730732)) (q (w 0xf8c1ee86990909 0xe641a384cd0036 0x79c0f584e509aa 0x47c1b18392890b) (w 0x67409381750e4a 0x4c0f381450c3a 0x13960f580970016 0x6c1f483e30589))) (q (q (w 0xb160f38143098e 0xa1434cc36b028d 0x89411384c500ba 0x50c26385c3058a) (w 0x79c0f58109099e 0x1741338264858b 0xdcc09381470e3a 0x3fc162863d0e4a)) (q (w 0x2c0f384e50212 0x31a162c48503d6 0xfa41f182270c8e 0x131c08484cf0036) (w 0x41c23a80390af6 0x1c9c0f581470292 0x18da242c1e7058a 0x1312272c6230c5a))))))))) (q (q (q (q (q (q (q (q (w 0xf42bd84e5090a 0x42408384750072 0xb143938149028e 0xb22162c1eb03ce) (w 0x141a242c3e907c6 0x5dc0cc462d863e 0x1dac39081ff0ee3 0x4d434985ca8ee7)) (q (w 0x173c0a380f50266 0x11fa3bac1490212 0x20404b8327049a 0x41c13080c70c26) (w 0x6c1f181490212 0x1d9422e424d83d6 0x934066850309ee 0x87c14f424d858a))) (q (q (w 0x3043b9862b0436 0x3060f582c501a6 0x6642d480790aed 0x1dd4060421f8286) (w 0xb140f581470b9e 0x6c36940c1849a 0x180c01e84e4849b 0x51c3b9863d0142)) (q (w 0x42438187750b9e 0x79407b8149020e 0x1b4e0fc80cd0eea 0x1d9619783310725) (w 0x1d943b586d303fd 0xb140f580c10eea 0x7fc06287708183 0xb1406081eb0352)))) (q (q (q (w 0x87c20384288da7 0x34406180c5053e 0x1a3408483590366 0x4bc09c81450726) (w 0x15c02e81eb0d62 0x1c84060804d00a2 0x101e16287650da6 0x6cc1b984f90d91)) (q (w 0x1b4c390840703fe 0x101e162876503d6 0x3fc27cc0c50335 0x3040f58407035e) (w 0x8fc16b40c1858a 0x101e38484c6858b 0x1a3a358c143099e 0x13e40a446d38212))) (q (q (w 0x89c3a747098da6 0x66408486b08e9f 0x11c1f483e7033a 0xa340f58727012e) (w 0x174262804d0842 0x63c33746b183ce 0x7ac0b784cd0212 0x79c39384d10d62)) (q (w 0x1dc60938724831f 0x5bc0a286d5036e 0x30426886b103d6 0x3040c781e70e4e) (w 0x6640d68770831f 0x31c01c847500ea 0x79c0f5810701fe 0xf8c11386470d63))))) (q (q (q (q (w 0x133c0a3801b07d2 0x7ac0c781490212 0xe410f464783ce 0x191c26380a10af6) (w 0x4240a381e704e2 0x7ac0c78149020e 0x11d401e84028c8f 0x131435880970142)) (q (w 0x4240a381e70c8e 0x7ac0c78149020e 0x4d436c8708831f 0xef41f086930b9e) (w 0x63c0f580c10366 0x10a40c086cc8c8f 0x34c06180c50e12 0x63c32381b30d26))) (q (q (w 0x1b72061c1eb0182 0x1944263418f860a 0x16a2214c0810142 0x1d408384890072) (w 0x50c2d681990336 0xe43b680e28b53 0x1c9c0a48147020e 0x1614267464780ea)) (q (w 0x6740cc8737033e 0x135400d83e307ba 0x30c06084d10c8e 0xbf2323c1e703d6) (w 0xe424446b184ae 0x25c3b684750913 0x79c0f58647013a 0x89411387608c8f)))) (q (q (q (w 0x42401e84cf090a 0x1c9c23a8149028e 0x2740508097098e 0x79c0f5801b0102) (w 0x1b7632380c70db3 0x72408f867f0b75 0x66c0ce80a702ea 0x11c0f583e907ce)) (q (w 0x1b740268421051a 0x191c36c85af098a 0x30c06081e709a2 0x133c10f84068cff) (w 0xa340f583e907ce 0x101e0f385af098a 0x108420381090cfd 0x11c026805700a2))) (q (q (w 0x134432386d90dba 0x101e06081eb03ce 0xd6e1a0869106b5 0xd6c19681270ed5) (w 0x30c060819b035e 0x191e0a281eb080e 0x7433fc09701c1 0x5240a280370c8e)) (q (w 0x1612323c1eb0b8a 0x67c00d83e307ba 0xa3418f85248b0b 0xf742c2842b09f6) (w 0x10c2215c01b07d2 0x14042a085110e9e 0x30c1f483e70856 0x149a215c143008e)))))) (q (q (q (q (q (w 0x10ac21684fd0c9e 0x30400d804d00ba 0x7ac27c81490c8e 0x193c218442b8292) (w 0x6c1e244f98a02 0x161631e8010878b 0x1494283833709ed 0x7141ef43378aae)) (q (w 0x109c14684f7038b 0xf9c1f185570a4a 0x10ac08480fb0186 0xa1c20380d303d6) (w 0x108c1a481c48c8f 0x158c14482930862 0x3041f383e30c8e 0x10ac08480fb0186))) (q (q (w 0xa1c20380d303d6 0x146c0c78544838b 0x25c2d785a90a1a 0x188c0a3803d0812) (w 0x149c216874500ba 0x30414381c508d2 0x3340f5842b020e 0x149a0c7c40701a6)) (q (w 0xf7400d80c1063e 0x16e2060c18f07d2 0xe414285550af6 0xdac20141c5807a) (w 0x37c04b80c70b52 0x1743818147038a 0x7ac2158109020e 0x25c005821e8ac7)))) (q (q (q (w 0xf9c1f183368c8f 0xf9c1f18582866f 0x191c18f833687cf 0x30c00d83e907ba) (w 0x10ac084810701f6 0x158c060818f03d6 0x28435e8576866f 0xaba2c1c109020e)) (q (w 0x160e2c1823f0432 0x149427b822707cd 0x6c1f483dd063e 0x424060818f01f6) (w 0x3060f5842b0ac6 0x6c06084f90a55 0x158c20380d30186 0x2842d4857a8183))) (q (q (w 0xf74316805103d6 0x3040c7801b07d2 0x16342ae821e8187 0x41c19b80c10186) (w 0x158c0f5842b0212 0x30e1a583ca8183 0x37a02cc0590461 0x13220c7c61d020e)) (q (w 0xf7406584590c92 0x8c60f3801b07d2 0x4760f5809d0239 0xcde04b809d0c05) (w 0x8c60f382310841 0x33420d86490849 0x57400d83e907ba 0x8c614982310182))))) (q (q (q (q (w 0x1c0c0fe8585031d 0x5440ab852309ee 0x79c213828d0996 0xf9e11880c103d6) (w 0x79c1f3815d0995 0x132a1f3c2310182 0x141a203c23103ce 0x15ec040842b890a)) (q (w 0xf7c32182250b5e 0x574213828d09ee 0x6c1f38051080e 0x8c414380c103d6) (w 0x109c14684f68463 0x101e0b7819687cf 0x13e61e5817b0331 0x342b1c0110c05))) (q (q (w 0x5440ab80f90e2a 0xf8c1ee83be8b53 0x44193462d8036 0x55c0a88715001a) (w 0x41c04e81948c8f 0x133c0d486468c93 0x6a400846478a5e 0x3400880148c9f)) (q (w 0x6cc348c539000e 0x1b6608c81510352 0x7ac23a81070e7d 0x8a236ec1e70e4e) (w 0x116426483070b86 0x64c0a542298172 0x135a384c1eb018e 0x1b741f487090452)))) (q (q (q (w 0x6b4392812d0e4e 0x131c060811903d6 0x31a114c1e70286 0x1cec1a246dd8e5a) (w 0x1cde2e1839e8e13 0x134c0b584c707c6 0x1c241908097033a 0x6b4392873f00ba)) (q (w 0x7ac06081e70232 0x1cee0a18229000a 0xc5611385c30629 0x6c1f1873b0c8e) (w 0x1742628143098e 0x4640d687250e7e 0x1cee0f381eb0182 0x79c38e85c30d61))) (q (q (w 0x42406380b10992 0x8a404b873b027e 0x6b4392812d026e 0x46436c84d5098e) (w 0x3040f581e70286 0x1a5604b86948453 0x1ac600182630805 0x63c19b86950b5d)) (q (w 0x176a36cc70300ba 0x1c74311873b826e 0x17400181c504c6 0x3040f584c50db2) (w 0x1b4a0e2c1e70706 0x66c08385770eba 0xe0c0f580a10332 0x1d3c18a84c68e9f))))))) (q (q (q (q (q (q (w 0xf8c19a81c504e2 0x1d7a0e2c1e70036 0x71426781090b8a 0x79c26a81eb03ce) (w 0x2400a41c58452 0xc5629c8585031e 0x242c6855d0b59 0x1b5c182847e8a73)) (q (w 0x10340598539054e 0x2423e80cd074e 0xc542e98585031e 0x55c0a8822903d6) (w 0x141a18ac0c1038a 0x103629485150c66 0xfa41ee85ad863e 0x28404082310036))) (q (q (w 0x17742af46d783d6 0x144412b874b05aa 0xa8c15380b30d8e 0x33406882f908da) (w 0x5740cd80030706 0xc542a5852b0a3e 0x7ac36b80c1038a 0x5ec00642f98452)) (q (w 0x66417c85d30da6 0x55c18a86d70336 0x7ac11481c502a2 0x14b20e2c3830182) (w 0x14a42ab862d0746 0x17ac18f81c5077a 0x6c1f483dd0352 0x662114c23103d6)))) (q (q (q (w 0x8a400581eb022a 0x642114c0c103fa 0x4240ce8341065a 0xf141a383490c8e) (w 0x7140f581e7033e 0x716060815702a2 0x63c09f8695018d 0x7ac07c81c50336)) (q (w 0x716060815702a2 0x66c083824d08fd 0x8a40e281a90c7a 0x132a0e2c23103d6) (w 0x6c1f483dd063e 0x7160e2823103ce 0x1312114c2250b99 0xfa42d6424d8ca2))) (q (q (w 0x71405080810036 0x7160f583dd0462 0xb9a118c5dd05e5 0x6a438a42f98212) (w 0x57c2998409031e 0xc54327861c862b 0x5440ab853305f2 0xc5608485c502be)) (q (w 0x67408e809701d5 0x7ac30e8175035a 0x13440ad81550e4a 0x4760f380c1038a) (w 0x4242e2831505ce 0xc560e280c103d6 0x131c113801b0909 0xc5426781eb0af6))))) (q (q (q (q (w 0x1394262860103ce 0x15ec18a81c509a2 0x9321a3c1e703d6 0x6c1f483e304c6) (w 0x2040f5857b098e 0x79c18a84cf018e 0x7ac1a380c7066e 0x1162126c1e70eda)) (q (w 0x132c05b84c90d8e 0x18dc12b803b0c06 0x93405881e70eda 0x36403680ae868f) (w 0x66436c81790172 0x139401581430142 0x7ac13d8247052a 0x1c940b084cd062a))) (q (q (w 0x714268815b02aa 0x9340f3876d0182 0x50c0cc406d868e 0x131c2e182fc82f3) (w 0x95c0b784c902f2 0x190c3118603066e 0x1c940f584c500da 0x714268815b02aa)) (q (w 0x2c40f3876d0182 0xf8c188406d849a 0x89c269827b8036 0x7ac10f84c70992) (w 0x9c40f38315099e 0x160c15842fd80da 0x89c13d431183d6 0x89c2bb84c6844f)))) (q (q (q (w 0x52c26484d30622 0x133c17e800b0072 0x9c412681e7062a 0xf8c036842900da) (w 0x133c0f5801b07d2 0x672036c1e7062a 0x1c9c09f809702de 0x55439281eb00da)) (q (w 0x3040e284d102b6 0x41c08e406d83ce 0x7ac03680030012 0x11a412e851a80db) (w 0x71400d80cd0a4e 0x6e060806d02be 0x1b60028009031d 0x183a033c04f00cd))) (q (q (w 0x2540cc40c182ce 0x59e18385fe823b 0x1c006801101c9 0x4406f41c5865a) (w 0x7ae15b817283cf 0x89e2a483a30a89 0x93623583070a39 0x8e213dc3a3094d)) (q (w 0xc24187423980b6 0xbf6012819a856f 0x662188c7630635 0x4240cb43158136) (w 0xf2c36683ce868f 0xf1605085ea8693 0xf2c3aa81bb0389 0x10a60e985fe87d3)))))) (q (q (q (q (q (w 0x121604b809d086d 0x155e008800701c1 0x12ba0e7c01b039d 0xb7c31943138626) (w 0xee429f455f810a 0x5b41da81888b07 0x44003847e8313 0xed430445ad801a)) (q (w 0x148c2d645c38036 0x4400383268b5b 0x1c4a2e6c52f001a 0x6c0e645dd8022) (w 0x183e00d83ea8c13 0x18b61da83bb0a1d 0x187231ec06b07d5 0x13432c4647806e))) (q (q (w 0x18be079862e8c9f 0x522328c055028d 0x15f236bc05b020e 0x40c3ab4713829a) (w 0xfcc00d81f08e2b 0x32420a474b83b6 0x1d2a0e6c01b039a 0x76c0e644158346)) (q (w 0x131c3a581a10886 0x12c424c850f02da 0x196c066845e839b 0x19d2221c16d0036) (w 0x110c282467587de 0x12c424c850f039a 0x5dc0ba85b2839b 0x141c1ff85908887)))) (q (q (q (w 0x16461ff81f28933 0x5123a7c01b0a0e 0x142a3aac12101f6 0xffc2fa475786f6) (w 0x1d7e00d863c8beb 0x144a0e3c01b038d 0x6c34e41cd839a 0x1dae0ed83f30ec3)) (q (w 0x5b40e5c01b0395 0x1dc618185fe8edb 0x1dc23b9c50f0a0a 0x1dcc288477183b6) (w 0x12c428981db0a0e 0x6b40db847a8ee7 0xe641bb86a28eeb 0xffc3b04377872e))) (q (q (w 0x12c428981db0a0e 0x144c0ed84988d47 0x17437c44998962 0x1d1c1cb868d0e3a) (w 0x49c1b9864f028e 0x1cac130818e8d1b 0x191c07f847b0b0a 0x142424c868d0eea)) (q (w 0x11ee0e6877309b6 0x12c428981db0e9d 0x191c35986d28933 0xc0c3518499029a) (w 0x141c1ff84db0a0a 0x1dcc258851303b6 0x1c1a23dc47b039a 0x17ac0cb80370e36))))) (q (q (q (q (w 0x11ec26344998212 0x136e00d86f088f7 0x1426347817b0cdd 0x1632287c3a90a1d) (w 0x47c333458d8112 0x199e16d868a8c8f 0x5de0bb817d032d 0x1b52346c1db039d)) (q (w 0xfc1c946a381fe 0xeb41d9854a807f 0x153c209851e8d67 0x1c6e04086328de3) (w 0xf4a306c0550c19 0xe8434b474f8606 0x1dce02d814a8ec3 0x1d1421182890859))) (q (q (w 0xd461a88342885b 0x13d21f7c3ef0a4d 0xc6c18f83030516 0x1dd60a981468e8b) (w 0x1b962fb86e50871 0x185e2fb86170879 0x5660ac80ff0291 0x155e07c800d0aad)) (q (w 0x17723bbc22508b5 0x37c0cb45dd8a6a 0x1ab20cbc007001a 0xc0c21247798606) (w 0x2cc22e477b8866 0x41436a477d89ea 0xcac19483be820b 0xcae1a583ce8653)))) (q (q (q (w 0xcfe1068207067d 0x1b521dfc2dd0825 0x6440cb4117822e 0x1dfe1d484fe832f) (w 0x143e359850f0a21 0x18d631a81a30d21 0x14fa348c305061d 0x17462e8850b0766)) (q (w 0x65a359c16d0ea5 0xc1422c41978b0a 0x1d4e16d87768b0b 0x1282096c12d0aad) (w 0x12923bbc3b50762 0x12fa2c1c7770b06 0xf0625c84bb0782 0xc7c37b86550e65))) (q (q (w 0xfec1f885488f03 0x65e07c81968f07 0xfaa38cc0110e31 0xb8c28047858a1e) (w 0x145c38c47878882 0x1e2617184be8e33 0xa2c21882e30831 0x1e2e18d831d0f0e)) (q (w 0x1e3622882e30a9d 0x11b23c4c7890875 0xc0c37b478f8612 0x1e323c8c31f0636) (w 0x144a3c9c78b0606 0x153a289c45105be 0x1e4c3c8478f8f1e 0x1e562ec85fe8f27)))))))) (q (q (q (q (q (q (q (w 0x1462188c5d90621 0x1122282c505076e 0x5dc36a479785be 0x14843a0874482ef) (w 0x1d163c587930ef6 0x14fa3b4c1e10ed1 0x152a1d5c3a90756 0xa2c217477b8762)) (q (w 0xeac1f5478b89fe 0x18ee31d854c8f27 0x1502082c0ef0209 0xfac1d5c3ab0ef6) (w 0x1dfe3bf85008ef7 0x13fa3ccc3b10a79 0xb5a27dc4fb0762 0x1c0f3479b846a))) (q (q (w 0xbd20f3c00d01f2 0x92616a82d90492 0x1b5217ac5e10965 0x14722f0c5d30cde) (w 0x334188466f860a 0x17e607685f88623 0x1cce37b83090e65 0x1e7622582df0a19)) (q (w 0x106e20d829308d1 0x1e7e29e83b70a19 0x1e8623383b708bd 0x1e8e21d82df0961) (w 0x10d621a82df08bd 0x130425e85df097d 0x5e222fc01b0876 0x23c24241798142)))) (q (q (q (w 0x74600d81d0890b 0x14e22efc01b0cb5 0x84c1204539801e 0x13e60d684f88483) (w 0x172a32dc30b0ce9 0x86c31845cb8eca 0x87e050821e8437 0x18121e1c3f70785)) (q (w 0x3d41bb460583d2 0xc2e18586c486ef 0xfa284c5d30a11 0x4c29c403f8eca) (w 0x62600d81888a73 0x86a318c3f10e9d 0xeec359421b849e 0x17d600d85f48ceb))) (q (q (w 0x1cd21fcc3f90c09 0x27433f46058432 0x120401086bc8cff 0x3bc0d781168903) (w 0x59c28d4117891a 0x7740b3448d88d2 0x12cc183845682cf 0x14a43ca852c8d67)) (q (w 0x3bc35146bd8a56 0x1492362c1af0d47 0x14b4294852707ea 0x1bc6378852a8e6b) (w 0x12d23a7c10906b5 0x6c25d841f0646 0x1d8c18887348f2b 0x12c416e84b48e6b))))) (q (q (q (q (w 0x1e5600d87950963 0x1c2c16e87570a19 0x1c7c23147578f26 0x14b42948515096a) (w 0x1cd406b87578eae 0xdfc27e47358f2a 0x1e3a2a8c5510a7a 0xc7c18e82e101ae)) (q (w 0x14442a384310526 0x7fc0ae87350a56 0x6c22f84b48e6b 0xfb222fc1b1033e) (w 0x14a4293852506f6 0x6c422f83110a5a 0x6c43b186f10e6a 0x3142f541b18e6a))) (q (q (w 0xda42de814503fa 0x1b140d8810906b6 0x12d439484568363 0x74c00d84c1097a) (w 0xc442d6445f8eae 0x117c06b81e103c6 0x12fc00d878481af 0x35c2a3854106f6)) (q (w 0x786084817681af 0x6c40fc86c501ae 0x4242e2849881af 0x1d941b987208363) (w 0x16cc0af81a90b96 0x1c22188c0d70182 0x17a41cb834504fa 0x1d94390813306d2)))) (q (q (q (w 0x57c0d481450292 0x30418885b30212 0x1bd422b40c181ae 0x4ce00d84c1096a) (w 0x13da13ec7810d79 0x140a188c52506fe 0x1e04188445f86fe 0xd94272827c8de3)) (q (w 0x17437883ea84fb 0x1924287827d028e 0x794221813301a6 0x7ec0e985cb0272) (w 0x3040fc85fb0ec6 0x7e40f080cd01ae 0x1ac2060c0d10182 0x85433840d780aa))) (q (q (w 0xc0c28c4133840e 0x796050819883c3 0x5740fcc65b083d 0x7ec21481fe83f7) (w 0x7ee25e83090966 0x4f638e813d0501 0x12ec22b81fb0969 0x9f61d5860f03f7)) (q (w 0x10a6233871f0a31 0x7ec13e837b0a7e 0x11a40ee848c84fb 0x7ee0fd827d0a8a) (w 0x15242a1837b0c75 0x7ee0fd84c10036 0x67c25e83a30781 0x10a425c427d8756)))))) (q (q (q (q (q (w 0x13b428d43c18a7e 0xdec11384bb08d2 0x183c13e43c18782 0x7ee1e081fb0756) (w 0x13042a6837b09b5 0x7ee0fd85490a86 0x10ec25a86ed083d 0x78c0a881fe84fb)) (q (w 0x1464181831882a3 0x14fc292855903c7 0x3340fd431986f6 0x15041bd877a83f7) (w 0xf0625f801b0a8e 0x6bc08241fb83f6 0xe761d1839c820b 0xda40a281fd0789))) (q (q (w 0x41406081090e9e 0x55c24c410583f6 0xb6c2b24157835e 0x3bc0d785f883f7) (w 0x1741b18146835f 0xe642bf8581053e 0x57c05080d3022e 0x7f622f8542822f)) (q (w 0x57c0d781170b95 0x1c82060c0c1020a 0x1d9406083730ed2 0x4140af86c50b96) (w 0x6a409387208183 0x5142e281570932 0x57c3b280c10212 0xdec25c40c1820a)))) (q (q (q (w 0xdec29241058976 0x4840e541178a4e 0x6a625884be82af 0x4ce108820b0265) (w 0x6be2a3837b0a81 0x12ec25c83f50979 0x12c130420b8982 0x15641bd855a84c3)) (q (w 0x135c1fa84d28853 0x115a1fac4cf09a2 0x18c222fc6550196 0x89c28d848d83b6) (w 0x19ca258c549044f 0x9f2272c44b03b6 0x130425d878908be 0x1cec140427d8036))) (q (q (w 0x98c02a81470e3a 0xdec193445f8252 0xc642a144ed8812 0x13942a4431986f6) (w 0x1dec10583f50632 0x10a431f87408633 0xeac13e83190f1a 0x2543b3427d8182)) (q (w 0x1d3416d82a48633 0xe8c06785610f2a 0x130425d84b9097a 0xa9600d80a70956) (w 0xdec2a181e30a7d 0x9f415283ab07d6 0x82c1fa84b10182 0x1e434f41e38182))))) (q (q (q (q (w 0x6ac008420b833a 0x1e4111811d06ea 0x8b429787670116 0x1dec2a8837b08be) (w 0xb5c09982a5064a 0xb6c16a820b01fe 0xb7423d827d012a 0x12ea0f1c0c103c6)) (q (w 0x78c2688549044e 0x1c0c30141e38182 0x9f602680d8844f 0x11ea152c0950b19) (w 0xfd616d82dd05aa 0x1be03782a5086d 0x7d2152c319086d 0x72218cc31f0712))) (q (q (w 0x1d6c07480eb014a 0x4ce1618133054a 0xfaa152c5850991 0x1a2411143198632) (w 0xbae045801305d6 0x16ba1c4c0510af5 0x78c1e04429812e 0x86415a82c483c7)) (q (w 0xf435c42af855e 0xf060258658858b 0x2258c6450a31 0xb1c243822b0486) (w 0x18cc29f86330592 0x8ae15785768003 0xca400080810b55 0xc418d86c10602)))) (q (q (q (w 0xeac1c4847b05ba 0x1b8c1b640018182 0x4a413180550502 0x90e3b885428063) (w 0xe8c31881ef0e2d 0x6c25584bd0982 0x10a418941ef87d6 0x6c25c8473097a)) (q (w 0x1dc426f42af85ba 0xb1e23a8473074e 0xc0616e864d0981 0x140c30a848d0989) (w 0xb1c189c37f0852 0x415783eb0602 0xabe060847b0756 0xabc121c243099d))) (q (q (w 0xabe060847b0602 0xb74157864d0a99 0x1302157c0c108f6 0x3040f743018826) (w 0xc4c2a141ef8756 0x304180831b0606 0x304000813303de 0xdcc1ca41ef855e)) (q (w 0x15cc0d5875102aa 0x1c92189c4b70f12 0x13140d582eb06ea 0xbaa194c4cd087a) (w 0x6ac24785030b8e 0xca43b8853b0f1a 0xdfc12142eb85c6 0xc94060860f05d6))))))) (q (q (q (q (q (q (w 0x16242a642438756 0x78c060824309a6 0x814189801b033e 0x1e4105831501fe) (w 0xb6c1fa82d70556 0xabc099809b03de 0x60f180010182 0x12cc0f7c01b0961)) (q (w 0xdfc01884f4840b 0x146423e82050487 0x512102c1e3064a 0x1b22157c15b01fe) (w 0x1a8c0c842eb86e6 0x354015431382de 0xab410c82b5015e 0xc4c0ca807b01fe))) (q (q (w 0x2241e985d900fa 0x19040cf81a7088a 0x132429083a303b6 0x1474259801b0a2e) (w 0x3040f1820505d6 0x90c0f7402b8002 0x78c192851908fa 0x67c189819880f7)) (q (w 0x26c00d85170c82 0x1324259852103b6 0x304015807b05d6 0x600084b303c6) (w 0x12ba015c0c5066d 0x199203dc4b906fe 0xf4413f407d80f2 0x356050822a815f)))) (q (q (q (w 0x1a5a0cac2c708f9 0xf043c841ef8612 0xd400582050d62 0x81600081e30072) (w 0x814018c03101a9 0x35619281e30016 0x35416e803108f5 0x78c19280c10016)) (q (w 0x65405b870a8063 0x35600080c10062 0x1bc1fa80770265 0x35416e82e308f6) (w 0x600080c10062 0xc601d80350805 0x23c3b1830b0a95 0xe242d585110102))) (q (q (w 0x56000851f002a 0x12413c824504b1 0xc7418f82ff04ee 0xdfc03485370916) (w 0x10c414580010a82 0x11c214804d0a02 0x147c00a8097018e 0x1424040158002)) (q (w 0x12602e8226806b 0x1a62d4859b0019 0x1d6c0ce808f0391 0x3ac07480df01c6) (w 0x3561b5828080df 0x1afc16980e507b5 0x3ae13180e9846a 0x1a9a099c7610791))))) (q (q (q (q (w 0x2140c441958696 0x187a10cc1a5040b 0x185c249422780a6 0x8400e82d68487) (w 0x15ec16b823f048b 0x1ac33b423f8142 0x9de035831a84b3 0x10f213fc06b0e71)) (q (w 0xdfc26742ad8192 0xdfc28c42b5898a 0xd5438c42c789ea 0x5c6038817085a7) (w 0x109208ec1b90239 0x1ac18e42eb8b46 0xc4e37d845c85ff 0x12d218dc56f09a1))) (q (q (w 0x1ac3a2431d84fe 0xbde03582f68653 0xdd627b83f10a05 0xd12081c10306a1) (w 0x12d21a8c23b0216 0x10b417f43c1861e 0x1e0c1f7852c87a7 0x9f613e80c687d7)) (q (w 0xebe1d783b50a95 0xebc25283a9094d 0xc7e035831e87df 0xbea191c06b0645) (w 0x1ac16442fb80d6 0xb2e03582ca8593 0xfb213cc06b04f1 0x1ac1ec43ed80d6)))) (q (q (q (w 0x10a6035869a87b3 0x136a1f2c06b07c9 0x1ac2f3447d80d6 0x121e03586e68903) (w 0x302245c06b0ca9 0x1ac00040c180d6 0x78e03581e28003 0x5218cc06b0631)) (q (w 0x743a4401580d6 0x12c61f8854c80d7 0x6fc36783550d95 0xbf21aac0ef06aa) (w 0x7c08742fd804e 0x6fc0dd8720803f 0x15fc336829e89b7 0x13961a5815f0732))) (q (q (w 0x3341d085f108d5 0xd743a3816307d2 0x12f42a6834b07ae 0x58e1d781850b06) (w 0xd8c2fe864f09c9 0x160c0b1815f0e8e 0x58e31683af030a 0xd1201ac01d0069)) (q (w 0x8d411b802306ce 0xe860c285830c5a 0x13ac29a825f0d49 0x13ac075862d075e) (w 0x18b40c285830742 0x6142c1822701d7 0x91407442278c5a 0x1514191842e81d3)))))) (q (q (q (q (w 0x1a9429480af052e 0x13ac29a82db05ca 0x3ac2ca8235075e 0x2be31681850b06) (w 0x187c057822701d1 0x160c31684eb01d6 0x19bc17f40af830a 0x33c21785290516)) (q (w 0x13fc1eb80c908d6 0x5fc0f540e9815e 0x12f2075c66b0656 0x5fc0e141eb8d0e) (w 0x53c065842e844f 0x6842f181f508d6 0x3a422683e307ae 0x916181827e81d3))) (q (q (w 0x334235869109fd 0x2be28e8529015e 0x2bc26980e90a99 0x14741818162815f) (w 0x3a605785450a9a 0x151418183d90979 0x6142c183af015e 0x14742a680e909a6)) (q (w 0x53424c40af8a52 0x3a60f981f1033e 0x58e0d685d50799 0xc5214bc57d0a99) (w 0x26c2e4431582de 0x1405186388137 0xebe0b186d48743 0x66c2f585090331)))) (q (q (q (w 0x2bc25283e98366 0x174408483ae89cb 0xc8e1918710875f 0x6cc29484eb0932) (w 0x144605784a509a6 0x134c0c083230d25 0xb6c29480af094a 0xba41ab83cb0d9a)) (q (w 0xe0c16d85110ba2 0x2bc25284d30366 0xe0c05084e48647 0xebc05784a509a6) (w 0x2bc25284d30366 0x1744050819a875f 0xb6c191851101fe 0x129426981b3075e))) (w 0x323815e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961887142613322904313953),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,74961887142624318423302241),(12,109962371203209),(13,516155),(15,1035927981128999055),(21,106664910053514),(22,1121528813870252208),(24,8486466158036507517062),(26,14429577351),(27,11812520075),(31,9187564043773922443440),(34,15637749902),(36,113809252499590),(44,132505044328583),(47,70428415458710186940809350),(51,7674777876552794341512),(52,8412584591306959995019),(53,100616723685511),(54,101167351808135),(55,74960559017599351705911430),(61,126457662529594),(62,116010826260627),(63,15235342503),(69,118211795427475),(77,972895731307700371),(83,12416393279),(87,7986888759),(96,136352395354240),(97,1121530463808970936),(106,114363102224526),(107,126458200187019),(109,163830185680906),(110,23757373539),(111,873790146729820294),(112,873792345753075846),(113,873796743799586950),(114,124804368777350),(115,14315123789751604543522),(116,69822624243674539060871228),(117,1121528813870317779),(124,107214464712872),(129,136904701427881),(130,131956831281210),(134,15503646855),(135,1035927981128999046),(137,1035929631336038570),(138,12081062034),(139,131956831281248),(142,1121514516997619865),(145,1486230763086635018),(150,1026919682966642856),(152,12886392895),(153,75264192533107112520720444),(154,12684992654),(158,8707899145068306055345),(161,14429921343),(168,106115221528733),(171,94012271190066),(172,100616656527502),(177,1121515066753458342),(179,4612231017210325721117),(184,12416606359),(185,16443408564),(187,103916198355110),(188,118209782366271),(193,8486470663288824971407),(196,517946396499173398),(199,873799495061749898),(200,1026919683100868776),(202,616566985868164853188513087682),(203,8412544060560386654376),(212,136353803870266),(215,1117024664419237999),(216,127005942538416),(224,1121523315305160857),(226,124806650757288),(227,517946946456313882),(229,32989308665898),(230,14362787926),(231,32989308600346),(232,32438948806682),(240,1035896640617848925),(241,74962256289190918019350625),(242,118209849516210),(243,1026919682631073959),(245,576529479431102520),(247,4612208489314839396381),(252,5313225305310689452090),(253,118207567044691),(254,126457662636143),(258,4243142982560129671193),(261,116010759012502),(263,14499591248083033849922),(268,4464630027627574779929),(269,16711819465),(271,69521167655635010467184703),(272,136904567341208),(275,9039769388963176186008),(276,7342335619424651501590),(277,8486470661086043586694),(280,72543556027690973073178768),(281,127008090284233),(283,118211392749703),(284,127007486197895),(286,963883583378350214),(287,69521204589668203077492890),(288,1035945575999725773),(289,9150449851754151936057),(290,4722929486155488026641),(292,9150553451042148909206),(294,85770296508509),(296,8597218681173321253006),(298,2711851),(300,414381198463688733),(301,127007620407462),(302,436899197540098077),(304,11812348043),(306,113263389532298),(308,9187564043225576104141),(309,1026942225639678146),(311,596757225045801650684908077250),(313,119309226336310),(315,70375254491224),(316,495439944778039310),(317,9150404784419448447030),(318,864776900698112150),(319,576514084792033297),(331,62676525342768),(332,1121528814205788361),(338,864776896872423488),(340,1040449725517127830),(342,105563652882456),(343,132503433461929),(344,14363025554),(346,1035941176878686272),(347,563012082338488349),(348,8855364996965891448886),(351,9187564043226448634072),(354,114363102224523),(355,126457662529626),(356,531473140380385302),(357,531472590289027094),(358,8412692696942356586638),(361,9187564044322738634842),(368,136349643120727),(371,1360011),(373,5313225305310219477051),(375,9187505488733100589209),(376,136905372664009),(378,10469744698),(379,50583642456138),(380,15503646859),(381,50583642390554),(382,109413756493959),(383,70375254491216),(384,53332421574714),(389,4243188036150737166358),(390,436896998114123801),(391,62128917282895),(392,126457662529632),(393,62265435531203597015040059),(394,968375087236817043),(396,316948317538137040139917443128),(397,8855301932278463569979),(398,576511335140376593),(399,70375254458448),(401,1121461735808442432),(402,1884387),(403,1035908187906162790),(404,9150512885655724359777),(405,1121528813870317752),(411,873798943158419594),(415,15571148995),(419,127005942538418),(420,136904768422068),(424,127008761372807),(426,136905372475561),(427,1080992019110232232),(428,1117020816129196200),(429,9150666051479267508390),(442,13825482830),(443,75264524556531677361733805),(444,131957301805228),(448,1765472634030309454),(450,4612185971318447603792),(452,118209782169739),(462,4612231018861204095026),(464,14429905031),(467,80273610948722),(469,16644882551),(479,563016480385097815),(480,62128581632058),(481,4464643554371925901368),(482,127008022921399),(488,8892357580805304344770),(489,8855364976077251027036),(492,616566985867709923647262564411),(493,1040455773166624934),(495,13960339654),(496,15369437304),(498,616566985867583820107105157180),(499,927820695659610193),(500,1121528261564096662),(501,1966209),(502,563016481593212990),(503,16644489335),(506,7748497284557959864409),(508,66524816007216),(512,14351864145614343323654),(513,8486466158039661658246),(514,3219811),(515,828762948898177171),(516,1080944184179867760),(517,136904768684244),(518,117654187343894),(519,1080992019110232231),(520,544971292731129894),(521,68725987041368),(522,563016478237351991),(523,132502292406414),(525,8855139796093801996316),(532,68725986951197),(533,7895638857495125418006),(534,1080977169931051089),(538,7895909108658951888924),(539,684627416971264024),(543,1572993),(545,132504104640691),(551,7896134288640320413774),(553,563003284097818672),(557,517963990832963654),(559,131956832067723),(568,819735405792378934),(569,80273610948666),(570,864771402066083904),(571,124806851911818),(572,927821796849270862),(573,14362869846),(574,576523981604839483),(575,80273610948704),(576,563003285641371677),(578,100615448510488),(579,576514084724932637),(580,873795095136190603),(581,576529478290440221),(582,4612208489316584267835),(583,98967590600828),(588,1040438178900009136),(600,8657977441),(621,9187505475537685840044),(623,80273610948732),(628,136903627759817),(630,8855473063568490938479),(632,86322065752122),(636,1121523862846480534),(637,126457662595150),(642,126458199466074),(644,9187559539074112315559),(647,16644751479),(649,963853891463290969),(668,13087727702),(680,131956832059503),(681,927841586246377526),(682,113813011112078),(683,1026919682631098536),(684,1117019161626460249),(686,100615448510550),(687,4243188036150669795353),(689,564559297457987292908827525254),(691,74962256293719262832951494),(692,8523422700980246069390),(693,68916778559838786648817806),(694,1080949679992873053),(696,576514084523597841),(697,72846267160992591470190726),(698,12214345791),(699,8486470663288824971398),(700,125908511481958),(701,118209782169742),(702,68723839295536),(703,132506722082992),(704,118211527385238),(705,15436529783),(707,1085464827445575824),(709,127558852821175),(711,100065155334198),(712,436884902144081968),(713,1121502422369714342),(714,1040449725382910154),(715,9597354062),(716,128107534688406),(718,127005875388566),(719,1121530462063755417),(720,1121496924475826326),(722,13892976810),(723,1080977173152391232),(725,10335993995),(726,98967590600800),(727,13892796566),(728,117660630048832),(729,132504104698040),(730,2031745),(731,132506654916777),(732,1035945575462789254),(733,127558852591799),(734,127005875323022),(735,85766269542459),(736,1035913683047817277),(737,517946396499173414),(738,15503745190),(739,132506722082989),(742,1035926881885814886),(743,106115154387086),(744,15436791927),(745,16711983288),(746,1103483076057931942),(747,8855414550312466382990),(748,1278045),(749,131957301846188),(750,98967590600818),(751,562999985160208413),(752,9187559539074112348340),(754,85772309971079),(756,127008760782983),(757,127005942538390),(758,35667554709024130031992854),(759,74961333870937287085457558),(761,35665710034614558912618518),(762,436884901942657053),(763,1116976274834137143),(765,1085473625417785500),(767,563016481593065532),(768,10335928343),(769,873778601589293190),(770,117112015798416),(771,9529810983),(772,32989308665882),(773,5571448169104933314598),(774,113810863366283),(776,1121528813870399654),(777,824243403734728790),(780,113810661916807),(781,5571448169104866164774),(782,873799495061913738),(783,1040449725315760270),(784,7084252354570109820987),(785,13960339658),(786,96767426281611),(787,118761685573767),(788,8855301946026721869968),(789,132505111232683),(791,1116998273120706712),(794,74960116241692341310070841),(795,13893189830),(796,100615381467271),(798,70376663924798),(799,4612217503663067455550),(800,544971293200973880),(801,114363102093451),(803,1040455771153162409),(805,1085494518957400233),(807,16174629009),(808,113811266027659),(809,1049465169229701254),(811,127008090284167),(814,436899197540114461),(815,16174653582),(816,563003285842837578),(817,824256049930616982),(819,119304595710031),(820,70126220951341723301773506),(821,1121530463808970968),(823,62678673104925),(825,4464548950739855573017),(826,4243192539750297198647),(828,968374534997622918),(829,1040450275608510671),(830,1121528814205984976),(831,873798944500670602),(832,4722659250933976137753),(833,1121530462130938039),(834,4243188036700694306842),(837,62128917250127),(838,562985691508981786),(839,9187577558973266985127),(840,508960090314367005),(841,1121502422705299632),(842,101167351947411),(844,13624541326),(846,833236304170303548),(847,100616455241874),(848,10469777501),(849,12349530281),(850,9187505488733838868674),(852,119305401016411),(853,576514084792131672),(854,576514084792131664),(855,1035947225669755014),(857,85770296336442),(858,118761685950611),(859,1121515068766748853),(861,576496490122706969),(862,136349911613500),(865,8744783628215627874498),(866,12953510057),(867,3579078218551902052378),(869,1121523865061171369),(872,1121523863249158325),(873,9187577558970179969191),(874,101167352152230),(875,113811735838855),(876,113811803005066),(877,9150287705671201398812),(878,824250001341440142),(879,819741454247182390),(880,1121523865061171383),(882,1116992773347090489),(884,10470252679),(885,819733753773039670),(887,576514084456497177),(889,13893214353),(891,927820696397815889),(892,941365585442832528),(893,436899197137412125),(894,132502762373262),(895,113813011087499),(896,1035927981263011974),(897,1695939),(898,684599924280991799),(899,873796744135131270),(900,8523413693231168536710),(902,125358755668103),(903,117659958960218),(905,97315168198715),(906,136904701657257),(909,680106771759169623),(912,1026919682899542184),(913,819708464736944157),(914,864790096045736000),(915,105562915332160),(917,106664775794831),(918,824250001677009043),(919,128106460790951),(920,118211594363033),(921,7600761199081552584785),(923,58032793291071434896441394),(926,12416532649),(927,11611193486),(929,10335993991),(931,1121528814205984944),(933,68723839295544),(936,98967590600762),(937,977390528264626263),(938,11811512359),(940,11812577446),(941,7158165463545855164550),(942,16443400371),(943,70376663924795),(945,136353804386393),(946,16175112368),(949,101713214709819),(950,517946946456313898),(951,4612231017210392829981),(953,113810863341703),(954,95119165497486),(955,126456051982451),(956,576529478290464848),(958,927827290380263451),(959,136353267245134),(963,9150512885652569923662),(964,1116976276981882938),(965,927820695726727249),(966,1116976278793887833),(967,1116978477548707933),(971,8486186877131357364311),(972,1080990362393010288),(973,1040450275608486038),(974,8855401009271242760281),(975,1080990368768385136),(976,1035945572509343772),(977,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2400259,get4 s2400259 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2400259 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12941eb80c109a5 0xc8e19183af815e 0xbfa0f2c44303c9 0xe5c33784e5850e) (w 0x17740a8813908d6 0x1a4c24c85d103ca 0x57c1d781b306aa 0x13ac26983230a8a)) (q (w 0x14a405784a507ae 0x126405085d08273 0x54627580af094a 0x1b6402e86250b5d) (w 0x15dc03e822a83cb 0x5440cd810703ca 0x129427584990ba2 0x17d42354151815e))) (q (q (w 0x12f434a83a70172 0x41c09f85d10af6 0x4e4294819b0bd6 0x7960a680af094a) (w 0x2742e882f9074d 0x12940f280a1012e 0xd5a057c151015e 0xf5c0f541518b32)) (q (w 0x153409c80af033e 0x4e608c86a2815f 0x30a0f2c3690c8d 0xb20f5c1ad0baa) (w 0x1d1a17cc67d026e 0x2bc31e432386e6 0x23404383a6875f 0x144637080c08933)))) (q (q (q (w 0x18f229ac0510df9 0x2c244453b86fa 0x122633984d28017 0x1dcc02ac05501c5) (w 0x9e614682788ab7 0x132a146c0a308e9 0xb7c24545618606 0x27c04c84748917)) (q (w 0x15be00d84aa8acb 0x161626982df08b5 0x158a2c4c0b103a1 0x197c006c00d000e) (w 0x88c33e82408ac7 0x10f2120c29907a2 0xcfa1e8c4930abe 0x214249458d8696))) (q (q (w 0x1b941214599887a 0x166e0ec81c68487 0xcfe1a5833f0cd1 0x155a2d1c09d0d3d) (w 0x95406d45a9824e 0x49c3ba40db8246 0x5f60be86d08247 0xf3a12ac29305fd)) (q (w 0x952113c3c9044e 0x7c0a2425587f6 0x1a44283401f828e 0x6960d283c28793) (w 0x9621fdc1a30c81 0x17fc25345c9860a 0x17560ed83d48b97 0x5a22f1c5e90b79))))) (q (q (q (q (w 0x12e01b814b0096 0x179e25f81a30955 0x9422f4c3b50ebd 0x17c602e86430072) (w 0x1b642f8857b01ad 0x17c6077805d035a 0xa1206ac05d01a9 0xe3c0a4872f06d6)) (q (w 0xf7a06ac05d01aa 0x3540a582510e5e 0x3bc02e834b0be2 0x93e12782a081ab) (w 0x3bc128c25306ad 0x9021abc5e10796 0x5540c8424186e2 0x106616f8418871f))) (q (q (w 0x149a2fcc79d0a4d 0x8821f3c42d07ce 0x12ca110c5d30372 0x7e625d84c103f2) (w 0xef40d983e1032d 0x17f63d18276832f 0x33417a82ff0969 0x7a42b783dd0036)) (q (w 0x1ba2307c623050e 0x11cc30c8615819a 0xbfa30bc01b04c6 0x12d414983dd05ea) (w 0x33400d841f0976 0x7a42b7815d02be 0x2c436384b28c33 0x1e8c18f46258036)))) (q (q (q (w 0x189631285af0132 0x5240f486170add 0xe6230bc05d0c32 0xa4c14184bb0e5e) (w 0x107c22b8625050e 0x12d406980cd01a2 0x95c30c81490c2e 0xf7400d805d0c1e)) (q (w 0x12bc0f4856f030a 0x6c24843998036 0x16f21ccc3990c1f 0x28419b80d70252) (w 0x15aa06bc05d0e06 0x15ae1e586af057a 0x17c0c98015079e 0xec01e814b0b7a))) (q (q (w 0xcdc050809d07ba 0x18da30bc05d0e06 0x1e8c30b83e30452 0x23c25b84b508f6) (w 0xe6400d80810142 0x1b6400180308453 0x29e2d780a70bd6 0x2e405b86390c05)) (q (w 0x16bc38180a701b2 0xbd427240a780ba 0x50c36c80b90c86 0xf7400d84b5014e) (w 0x29e1cc82290b5e 0x8a627c85eb0be1 0x1c0c2f8856b0a21 0x1b6400185d300ba)))))) (q (q (q (q (q (w 0x8c217ac0c10366 0xb140b181eb0aaa 0xbd42de8109007a 0x1a411480a1011e) (w 0x3040d985d30db2 0xe641ee80a70b9e 0x16f4018406980ba 0x1940a440318072)) (q (w 0x29e2de8109058a 0xf3c3b180150855 0x64c1ef82250d5e 0x16940a5805f00ca) (w 0xc40538403007a 0x274050808f066e 0x17438183dd0102 0x2c0328642802b))) (q (q (w 0x9740bc87a28063 0x12d422b84b300ea 0xf600d810701be 0xf42f2872d0c05) (w 0x33c381805d0b5e 0x542d780310196 0x12bc1cc80690e06 0xfa406040158036)) (q (w 0x13dc245845c8063 0x23c06684f30882 0xf601885030142 0x1782034c12f0b49) (w 0x7fc0bb86d30302 0x29e06081b30362 0x4242f080a105e9 0xb1206fc0c10366)))) (q (q (q (w 0x9411a80e10462 0x2a6054814b0bae 0x1714054801d00a9 0x5ec1e5835704a6) (w 0x164c36a807102c6 0x57406081b301be 0x76018803d014e 0xc610382090509)) (q (w 0xf614282670505 0x30200ec3eb0039 0x3140cc40558b6a 0x1824090816b028e) (w 0x6cc066877d039e 0xdd4060869303a6 0x1c600e84af02be 0x5f2053c1b300a9))) (q (q (w 0x29c0d885b30be2 0x1c82054c05502be 0x16cc3b280a900d2 0x29c351815f014e) (w 0x103a00ec01d00e2 0xb741e140698676 0x2e007800a80e3 0x9e2053c1250a69)) (q (w 0xfdc00040a986fa 0x3607c800c8003 0x3a2060c3b30591 0xffc18c40df87fa) (w 0x7b421f81f281d3 0x61de800081f3 0x652092c3f30ba9 0xd2c01f412f8b1a))))) (q (q (q (q (w 0x2360468742807f 0x5de2aa86c30501 0x1520bcc0b308c5 0x92c0344193832e) (w 0x1ac1b4834480d3 0x17ac2e28707004a 0x1540d98109068e 0x58c12883ca80d7)) (q (w 0x6cc2f086c502f6 0x58e02a859300d6 0x1212015c4e30055 0xac216855d0dde) (w 0x6040cc81ff02ba 0x58c34785e10a12 0x6cc00e827100d6 0x1a3a015c3eb00aa))) (q (q (w 0x6640cd85770eba 0x6cc00e82710142 0x1ae015800300aa 0x14920aec3c90039) (w 0x740ae83b70d22 0x3343d0415d8f3e 0x1ae035850502ba 0x17641e9875f0969)) (q (w 0x15441f5806b019a 0x10d2035c01d04e2 0x57618f85130852 0xaa035c0d300d5) (w 0xae035810905ce 0xdb4132829d0df1 0xdcc09380a7072e 0x9c41a4819306a6)))) (q (q (q (w 0x6c41928355003a 0x1540d9802b02be 0xbcc302862a80d7 0x6641a986830142) (w 0x155c221817d0302 0x741388147026a 0x34c2d983bd07c2 0x57c06685fb01a2)) (q (w 0x7601580550366 0x3140cc844300d5 0x15401581b3003a 0xae2c6803e803b) (w 0xfe18f873304ed 0x7a02ac1090689 0x444331406b824e 0xc0c18784c4814f))) (q (q (w 0x4d626884c909ae 0x140a0b1c5e70921 0x77c260417b8606 0x13d20bec5bf08ae) (w 0x56c1c7417b82f6 0x14041bf85408303 0x4a42ad814a8327 0xd1c08480890e0e)) (q (w 0x5ac2ce40898bd6 0x6561908325073e 0x65e268837b099d 0x9ba0ccc24d0a99) (w 0x7320d9c2bb04d6 0x13120efc47b003a 0x12ea0f9c4d10512 0x4a402541ff8512))))))) (q (q (q (q (q (q (w 0x8a60b685de8097 0x6ce1a581b3057d 0x1312118c37f0881 0x13220ecc45d03b2) (w 0xb2125c4450342 0x902126c74704da 0xb8c1e14241843a 0x97613186fe84a3)) (q (w 0x11d4083836b0ee5 0x16142654265803a 0x89405d80c9087a 0x11d404e86370b5e) (w 0x131c132801d0992 0x884003409d803a 0x1e02d81070e7e 0x240038119031d))) (q (q (w 0x41c0a48003000a 0x6b4036400780b6 0x18e2003c003000e 0x28c11b405b800a) (w 0x492003c00700db 0x28e2be82ff0716 0xd6a092c0ef0c51 0x16a110c341023e)) (q (w 0xe1c1ea405b8126 0xed4057409387e2 0x79c0e28610846f 0x99601e822283cf) (w 0x7d42a4814f0865 0x53e1f183d70e96 0x99611a857904c9 0x12f2133c7970a49)))) (q (q (q (w 0x50c1e2426b8036 0x9b60ba812c8287 0x9432381490b3a 0x1c2417e85e30042) (w 0x1542c5832f0286 0x8600a82710212 0xf8c0ef82a70329 0x4240a182e708ee)) (q (w 0x86098826b0042 0x63c0ce80a704d9 0x107c12284b48287 0x6c00a83dd0196) (w 0x1acc1e08014831f 0x17f20cac01b031e 0x12d40948107043e 0x1343278417019e))) (q (q (w 0x6c00a827107ba 0x4ee09d8142843f 0xf7410f831d083d 0x15bc2ba8021002a) (w 0x65425d818f0d66 0x9fc20f40218036 0x6c00a83dd01a6 0x31a00ac0210606)) (q (w 0x12d2010c09f0c2a 0x1de200ac01b002a 0x15c0a5414387e2 0x1441d3418f8216) (w 0x9ac1d7419580ae 0x9162588528843f 0x161a10fc4b1043d 0x6c2136c149082e))))) (q (q (q (q (w 0x9be192826b0d3a 0x95c28e819904b1 0x9e6235805d0502 0x36a144c0b30a39) (w 0xbec09580330082 0x1474019c0bd039e 0x10bc0cc828904e2 0x11ac0ee827900ca)) (q (w 0xa240e740418a9a 0x17402081470242 0x153425e846b03ba 0x34c244854a8083) (w 0x9ac143878b0cfa 0xc241ea836f05fe 0xdfc29f846b0a52 0x9ac05785450c7a))) (q (q (w 0x10a205ec44d09fe 0xadc05e80cf0f16 0x13fc23581dd0a52 0x9142a684bd0082) (w 0x1a3426980cd017b 0x5d42ce40db8a9a 0x73e04785ea8257 0x2122c74b0979)) (q (w 0x176a13cc1070212 0x1fc1b68137071a 0x147203fc6370c46 0x52c03f82570b92) (w 0x17d4269413780ba 0x13fc1be854502be 0x4de0a6821f026e 0x134a14ec6bb09a5)))) (q (q (q (w 0x11ac0a68297019a 0xade06d8121026e 0xaee0af829709a5 0x11ac066868109a5) (w 0x534258826b0512 0x129422684bd056e 0x1512162c097010e 0x16bc27f837d0576)) (q (w 0x2c40a6821f058a 0xa5a15dc4bd056e 0x15140af84d3029a 0x11aa14bc21f06fa) (w 0x12640648129026e 0x2c415d8195018e 0xa7209bc4bd056e 0xa24252846b019a))) (q (q (w 0x113414b84ff01ae 0xaec0ca80c7026e 0x53425e82b70162 0x17cc25241378962) (w 0x9ac057808101ae 0x1740a480fb089a 0x2c406d40af826e 0x6562d284bd0242)) (q (w 0x16bc06680af09a5 0x36a057c137032a 0x12f4057846b0512 0x2be09b85a50242) (w 0x134c0d082450a99 0x177206dc44d019a 0x76c0ba826f0c8e 0x49c33f854d0b3a)))))) (q (q (q (q (q (w 0x6c42698145006e 0x12c4275801d0212 0x13fc1bf853f026e 0x36c05e4137843e) (w 0x12f40578137094a 0x2bc0648040815f 0x1e2c0cc82fe8083 0x32425880cf0082)) (q (w 0x4441a14041815e 0x10429440af8236 0x7439385bc8083 0x19fa05ec59d012e) (w 0x167405e81290986 0xdf43af40bd803a 0xe5405484d081b7 0x89411e8421048e))) (q (q (w 0x5242dd8047009a 0x47c39e84c506be 0x7242d78647014e 0x1874037817500ea) (w 0xef408682e70e0e 0x7405e81090986 0x1742624047814a 0x5140c084d101b6)) (q (w 0x6dc39281270e7e 0x133421f816f0daa 0x16c405e84ab0212 0x29600e804709aa) (w 0x12c04e80db0989 0x3bc07981eb09a2 0x11c26a80a5022a 0x2f42558109087e)))) (q (q (q (w 0x1cda023c01d0b62 0x6040dc82210642 0x424266816f0daa 0x7402080bd02d6) (w 0x135c190839c813b 0x2240f5870909aa 0x38c07981ab0096 0x130c09c809d022a)) (q (w 0x131c05e816b0212 0x10f402d85b10082 0x16a2044c01d008e 0x6c40a28175036a) (w 0x1334023843d0112 0x11e00e80bd0212 0x130c0c8816f0e55 0x22600e80bd099a))) (q (q (w 0xb5416d868b0995 0x5c403c82a9098a 0x55436a811509a2 0x4242de808901e6) (w 0x22609c801d017a 0x4b40b7828d0d3d 0x133409c80890252 0x22605e8109003a)) (q (w 0x5d409381e50321 0x11c04481b1028a 0x7408484cd017a 0x2261c18197008f) (w 0x276220837d0895 0x72a052c30704b1 0x29e0b685c30eaa 0x2a616d822705c1))))) (q (q (q (q (w 0x2f605c80b701c1 0x103206dc2310891 0x123a071c447010a 0x1482077c5ad07e2) (w 0xfc425441118abe 0x45621f801d093a 0x130208dc75d05a9 0x3ba08fc4b507e2)) (q (w 0x3be21f81bf0376 0x4de21f815f07d5 0x934016821b053d 0x44c2fd41398b6a) (w 0x34c2d28139003e 0x7409b83eb019a 0x1db408f401f887e 0x7c09081d30082))) (q (q (w 0x49c0774113822a 0x10fc1f581130b66 0x18f400fc01f0b6a 0x5600a84c081df) (w 0x1d62089c01f0a75 0x7c2f4411582aa 0x4de00f875e823f 0x7da09cc01f03e9)) (q (w 0x7c18f416f803e 0x5d600f827682e3 0x7c20cac01f05fd 0x7c23e4199803e) (w 0x6c600f86ac8357 0x121a0ddc01f0d55 0x7c19441bf803e 0x78e00f81e28393)))) (q (q (q (w 0x1bba0f2c01f04fd 0x7c0ae41f1803e 0xfe00f803e82bb 0x15c2051c01f0145) (w 0xc6c25d401f803e 0x254176811a83eb 0x46e0dc859f023a 0x149418881ab0969)) (q (w 0x25c02e85eb0082 0x15e02b805108fe 0x36208ec0970db9 0x25c06380b70246) (w 0x6e40d68011003a 0x47407f80c70d2a 0x10207fc0970a46 0x53a08ec5250762))) (q (q (w 0xb541e386a50b8e 0x10403c83b30a0e 0x25c009811d0b3a 0x12d400e84cb033e) (w 0x148c0db81ad0022 0x47607f804d00ae 0xdf408481150a4d 0x12d408e81370622)) (q (w 0x15c0db81ad0022 0x148c07f805d0b2e 0x3fe02e856880af 0x5d2015c15f0055) (w 0x7a42b7411d8bb2 0x7a62a880ee829f 0x3ba0fbc1a10331 0x53407c421b876a)))))))) (q (q (q (q (q (q (q (w 0x87e33c847081f3 0x3ba110c1e5092d 0x79426542278262 0x31c02685610842) (w 0x133407f84c509ae 0x104114845883cb 0x135c26481e5016e 0xba0f2c5650956)) (q (w 0x94c05780ab00c6 0x195c0a480290686 0x11d4393810b0476 0x1162014c56503ca) (w 0x16ac05c84c90bbe 0x5b430d84ab02da 0x3ec255823709ae 0x4c4020802905ce))) (q (q (w 0x14409487008053 0xa1c0ca402f8006 0x2ae05c85aa80c7 0x534005860b0b55) (w 0x3ec1da814f0272 0xdc0a68138815f 0x3e201bc14f015e 0x2e05c800b02fa)) (q (w 0x89a057c3ef01dd 0xb9a05cc1ed0712 0xdf405c40f98672 0x16ac04881a10896) (w 0x7b401b81a10882 0x10ea05cc5ab0122 0x53c04080910bda 0x2c063410b876a)))) (q (q (q (w 0xd040d080fb0216 0x7b40a78051006e 0xf6c01c80b88017 0xd2c0c680fb0296) (w 0x10ec028800b02da 0xd440d08243086e 0x7b404880990102 0x2e1da80a10aea)) (q (w 0x2c01b818908e5 0x7b404c808106a2 0x6c00a84b28017 0xde10d84a2802b) (w 0x5d201cc01f0839 0x115424e82db0e46 0x2e6184876e80a3 0x38a085c1550e8d))) (q (q (w 0x5e428a40e382ea 0x11b4059851e8263 0x53e14381708273 0xecc1f786a50399) (w 0x3ba0bcc49f092a 0x5e60bc82730c1e 0xe20f2c1610499 0xb6c38684970196)) (q (w 0xe6028849d093e 0x125c06382cf07bd 0x5c400f82870dd6 0x127416d80cb083a) (w 0x7e02880390dbe 0x14400f80c905e5 0x7e0bc821d042e 0x12ea01cc0450019))))) (q (q (q (q (w 0xf9c0ca404586fa 0x5e60de875080a3 0xa9c17b82750709 0x89e1be8468842f) (w 0x11a2114c37d0945 0x13da118c4bb0df6 0x1064213423b889e 0x91e1f38170848b)) (q (w 0xcac335817f03cd 0xbc20adc15b02aa 0x135a097c33f025e 0x12da0bfc17d0c42) (w 0x162c297401b8036 0xe44143814283cf 0x123c2918331065e 0x145c07b80f501e2))) (q (q (w 0x94e354840a849b 0x9660d182dd01d1 0xed41d881e7093d 0x17341bd81aa83cf) (w 0x3dc078824d0a66 0x18d2126c4b701ea 0xccc0c3819f0796 0x3d4078801b0e4a)) (q (w 0xcbc1a080fb01ee 0x127c0b6849f065a 0x12dc197832d0b16 0x79a00dc041049a) (w 0x6c020832f065a 0x177c06684648037 0x3dc07a848f0a2e 0x127c020816d01e2)))) (q (q (q (w 0x6e25b801b003a 0x3c60bf817d0955 0x3d628d837b0a31 0xac207bc15f0d31) (w 0x98c024417d80e6 0x5f6039817d013e 0x89416882cb0399 0x5fe06b82a30102)) (q (w 0xc0c02980630501 0xeec24e84a908e2 0x940e6817f0e1e 0x5f406b807305a2) (w 0x940628284804b 0x6c111402582fa 0x18e00d857280a7 0x42039c01b0acd))) (q (q (w 0x6c15f40118036 0x5fe00d86a482fb 0x1c320c3c01b05dd 0x6c2b441e78036) (w 0x64600d81908447 0x158a126c01b0599 0x6c006426b8036 0x9be00d84da801b)) (q (w 0x5da096c01b0259 0x6c0c041778036 0x90600d82408303 0x4ea0d9c01b0365) (w 0x6c07f413b8036 0xe600d803881ff 0x1e6a00dc01b02b5 0x5fc012c67b004a)))))) (q (q (q (q (q (w 0x9ba134c26902b7 0xae0af802b0646 0x13bc10182010cc1 0x14a100c4e109ba) (w 0x80e103822f04be 0x137a137c3a500a5 0x1aa04fc09f0132 0x54077406b81da)) (q (w 0x99e133850a84eb 0x57401f828b0489 0xb4302840a82bb 0x9de20386d4848b) (w 0x7da13fc56d02e9 0x15440d541f7802a 0x1542140c4bb0a7a 0x540f442898b3a))) (q (q (w 0xf9c2b6819483d3 0x16bc06780c90a4e 0xfd40ba428d810e 0x149c2a3801d0ada) (w 0x1dc05b80750b42 0x10214bc087051a 0x2c406881f5038e 0x128c14680b70976)) (q (w 0xf9c0f8428d852e 0xa5e286844b0196 0x2dc28d871b0b5d 0x10414b850d0f3a) (w 0x149a14bc527051a 0x10428682a70462 0x5fa14bc2970a36 0x78c16a80d90de6)))) (q (q (q (w 0x31c1118077016e 0x4c002852700ba 0xa5c00e8099051a 0xb6c1238526818f) (w 0x1e42bd82d5009a 0x264063828900ea 0x7742a44079852e 0x146c23480b3038e)) (q (w 0x1d2c2a440b38976 0x33426881a10447 0xa3422584bb0166 0x1e425180b38082) (w 0x31c00a803700f3 0x17e413f40378082 0x67c11140c78a4e 0x13440208799078a))) (q (q (w 0x2ce05984a3003a 0xf9c05981f10a19 0xa3422580cb0a4e 0x5403c80ef006e) (w 0x9fc0fd86fa806f 0x11a428d8527018e 0xde01b828d012e 0x128c059c23704e9)) (q (w 0xde25d8079006e 0x62a063c01507f5 0x540cc40ef802a 0x63600a818c8317) (w 0x18fa0ccc0150c81 0x541f641fb802a 0x83e100820e8447 0xf92100c2010801))))) (q (q (q (q (w 0x540744247802a 0x37e00a80de81d3 0x44a13fc0150b21 0x540574113802a) (w 0x96600a8258815f 0x22200ac0150435 0x3e41924089803a 0x1c61d6807081f3)) (q (w 0x1ba10dc01d07e9 0xeb412c406f803a 0xa60c2802884b3 0x9d2071c2c301c5) (w 0x4240f542898766 0xa361be854883d7 0x5c214bc1fd04e9 0x6c12241718dee))) (q (q (w 0x1ec13a42458696 0xaa62e88274853b 0x5240cd81190019 0x20c064844a8337) (w 0x7d40ea80e70402 0x7b424185310976 0x13402e84228107 0x11e41be840881cf)) (q (w 0xc8433a804083ab 0x7d6181821683db 0x3ec0c685890c01 0x6360b683b50242) (w 0x3940c682070689 0x11cc238804101c2 0x6340a085c4831b 0x12520a0c18501c2)))) (q (q (q (w 0x81c072814100aa 0x4dc23940e581c2 0x38438184d88283 0xee429c8494831b) (w 0xdfc13a8327076e 0x3840728327031a 0xea413a40e18026 0x13d41be851a81cb)) (q (w 0x15241be8502831b 0x7f41bf81e08403 0xa340bd41e182f6 0x11720bdc18d0606) (w 0x4ac2f54217844e 0x104430381d08257 0x6660ed819883a3 0x12fc3c481a50875))) (q (q (w 0x396072852a834b 0x47c25f82230981 0x52c08c812c8447 0x5340b741198292) (w 0xb5c12682d882df 0xa0c11280c0849b 0x1c2060c287062e 0x1b2c08740718746)) (q (w 0xa3600e86270ca6 0x132429084810a29 0xdfc13342b188c2 0xade3b5832a84cf) (w 0x7da15dc50f04e9 0xc2c25942bf83b6 0x7d428c42c5896a 0x76c06f41f586fe))))))) (q (q (q (q (q (q (w 0xb2612c851a81bf 0xc0c0ed809304fd 0xb2e2a984a084ff 0xb3625981a90601) (w 0x1282167c10504e9 0x17aa168c4a306f6 0xb3425a41198232 0x73e0dc81ce859b)) (q (w 0x466084812b0231 0x86a16cc4150a59 0x1d2a04ac0950416 0x2543c3421b834e) (w 0x44c25d40958a02 0x63413a4113895e 0xb6c01281a885c3 0xbbe01281de8353))) (q (q (w 0x12d2101c2b30405 0x58e0d4816301d2 0x9dc3ad805b0881 0x77a02dc19f034e) (w 0x25628082dd012a 0x1b5435180f30095 0x254074819f00b6 0x1dfc28084fd0212)) (q (w 0x25607880c680b7 0x12ea0d3c229092d 0x9dc3ad416382c6 0xeac16741a98212) (w 0x9de1d081e28453 0x7f40ed85ff0325 0x6bc13a42b380f6 0xc6c1bd85c0835f)))) (q (q (q (w 0xbce1bf845c859f 0x19f41b8817f0489 0xa240ef42f58b1a 0x12cc0a184c08513) (w 0x7fe0ff84ae85ef 0x3217dc1ad0629 0x9d2006c12302b2 0xba40be41238eee)) (q (w 0xbc402941598366 0x6ce17482f082fb 0x12a20dbc1b70d45 0x99215bc01f056e) (w 0xc419a802505ca 0x13dc1be852684cb 0x11602284ae85cb 0x187c2ca804f049d))) (q (q (w 0x81c039404f804a 0x118a039c20d0422 0x9a2108c52d02ce 0xdf4280424f8b1a) (w 0x8dc0f442698a8e 0x12e42ef846685d3 0xecc17742fd8a32 0x7fc17b42ef803e)) (q (w 0xed40fd84c083ff 0x8601a802083f7 0xd625481430935 0x50e21985df0849) (w 0xa4c2a485df0a35 0x106c0fc816d0286 0x15620a1c6a1032a 0x38a149c2db004a))))) (q (q (q (q (w 0x992071c1df0ec6 0x177c222426589d2 0xbde21a82df0a26 0x50e06680d30285) (w 0x5b428a85df0a59 0x3340a184b508c6 0xb7c0dd41438082 0x88e111804085ff)) (q (w 0x7740af81570b49 0x1e243c686db02da 0xc0606680d10286 0x130425f83a30349) (w 0x334180811c860f 0x2e417984668603 0xc1c18081fd0326 0x88c11b80cd01a2))) (q (q (w 0x17413642238082 0x1e8c146c28d05e7 0xc0616d80cd01a2 0xa32183c2fd0a85) (w 0x77a146c0cd01a2 0xc040b6828d05ee 0x334068814305b6 0x444228428d8446)) (q (w 0x334146811c8223 0xdfc1518312851b 0x9b417e80c50306 0x7f403d82c702da) (w 0xd54010810f002a 0x3340688143003a 0x8ea010c28d0446 0x8ea01fc03f02ba)))) (q (q (q (w 0xfc0ef40c584ce 0x34c068828d0042 0x472010c041019a 0xcd406680d10526) (w 0x8435080d101c6 0x50c010802b019a 0x114410c854e807f 0x34c06881c881c7)) (q (w 0x50c010802b007e 0xae0af85a48043 0x10425a8131038d 0x118c25a852d03ba) (w 0x382010c021019a 0x145201fc009001e 0x4da070c52b0422 0x8400e84910b06))) (q (q (w 0x1041778136821f 0x8400e8491021e 0xd8c3978392821f 0xac0af80f7050a) (w 0x74168858f05e6 0xae13880d1019a 0xac01282ff0399 0x34421c810f04e6)) (q (w 0x115424e849b060a 0x884010801d019a 0x115424e849b060a 0x84069841d019a) (w 0x940e6401d803a 0x6aa010c2db05be 0x7425584cf032e 0x2d407e80828057)))))) (q (q (q (q (q (w 0x75c0e884110312 0x1e42768017018e 0x1740b681a306f6 0x71a00bc23704ea) (w 0x16bc06480b1059e 0x3a40e685590122 0xbc00b853d04b2 0x8a413a811701ea)) (q (w 0x68c11b8185003a 0x6bc17480410056 0x90c1284017846e 0x59c22c80c9087a) (w 0x132402081850746 0x12ac26b84cb046e 0xd941c9402b803a 0x9c080863706b2))) (q (q (w 0x2042d780bd00b2 0x16940a480fb01de 0xfe40c5814d01e2 0x68c00b8237003a) (w 0x5e02e87030056 0xa5a013c2370539 0x9c20a8017046e 0x153a00bc02b002e)) (q (w 0x4e401940278e96 0x1e3c06784310a3e 0x9d41bf80c908da 0x153c0ed85410a56) (w 0x12fc11b80270bee 0x5e00e801709aa 0xae28f80a508d9 0x2ca019c1a10409)))) (q (q (q (w 0x24c2be4059820a 0xdec13f854280f3 0x32405d808c8103 0x13b43a581a10896) (w 0x3d40408549006e 0xbc0598117032e 0x1660c2801d00b2 0xa5412f813d072d)) (q (w 0xe94169408186e2 0x11140c383cd079e 0x5540354083842a 0x61c041817c80d7) (w 0xf7c14381b08107 0x122048c6e90b72 0x2442d7808d010e 0x21416240878192))) (q (q (w 0x6140e6843b0f46 0x1bec2374085896a 0x148415381110192 0x3241e8408d8a5a) (w 0x324382409188b2 0x24e26584630e96 0x5fc02486b500a5 0x29638181e70366)) (q (w 0x21a046c08d0981 0x214181818705e2 0x23438184b50966 0x21e0c280a5039a) (w 0x67c0d080830495 0x20e38184c90e96 0x16bc38080230295 0x71c0e580b10242))))) (q (q (q (q (w 0x1740c2809103b6 0x177c049816d0bbe 0x234043816d0106 0x20403580a5039a) (w 0x1640c2801d005e 0x7ea00bc041002e 0x5c25a84b300f6 0x177c064845c8047)) (q (w 0xbc15f8440805f 0xafc224402f82da 0xbc1bf82fd0192 0x9d415a82c703fa) (w 0x8dc00e802302da 0x12aa00bc041002e 0x180a011c01d02c6 0x1740f380ff0132))) (q (q (w 0x7c2017c23504ba 0x32421e85990182 0x132416e81bb054a 0x1740c284d50996) (w 0x1454164851e80b3 0x1bec12c846c810f 0x73404382a70462 0x4c42cd4087830a)) (q (w 0x232043c08708c6 0x21c06482430e96 0x8dc01181cd00b2 0x8e00e8185002e) (w 0x5c0118073005d 0xb8c15684588047 0x1314264868b037e 0x135426584d103e6)))) (q (q (q (w 0x8c09b8112805f 0x1d2c1004059846e 0xbc02c82690346 0x7411b80230226) (w 0xb9c03f86508047 0x692017c03b0252 0xee25a82370192 0xec07881ef08ad)) (q (w 0x12fc25584c10746 0x73201dc01d096a 0x61401484d700e2 0x164064824280b3) (w 0x135a02cc4d5030a 0x132c02c84590172 0xec00e801709aa 0x8d412e809e80b3))) (q (q (w 0x32420a81c901fe 0x38a038c0cb05b2 0x7340d181990192 0x5c04a818500e2) (w 0x1c602c803b003a 0x9e01380c90bed 0x188c1ef8203041d 0xa2c14885010702)) (q (w 0x10c40ca8287051e 0x1e3c3a585f7019e 0x14dc29580270a9e 0xec02c813700e2) (w 0xe0c00b8237066a 0x5bc05340238046 0x8e0118040804f 0xee08187530381))))))))) (q (q (q (q (q (q (q (w 0xf3c1e6834f04dd 0x61c01d8751037a 0x734153830d0876 0x12b425a84b302b6) (w 0xee00b8023030a 0x13e0ad8209009d 0x974025833d06d9 0x12e094860d04c6)) (q (w 0x834104803f06d9 0x2a422d82b0807f 0x33c141822500d2 0x16940b480650196) (w 0xdac38a805d0296 0x8c02781cd06ce 0x16600e8017030a 0x1940788157028d))) (q (q (w 0x188c11782a10196 0x5b400e863700ba 0xee00b80590076 0x132a02cc1ff0969) (w 0x2c2d54065826a 0x14c35a81d501f2 0x2e0bf82330266 0x27406482270ef9)) (q (w 0x63c00581cd0066 0x71c0e580b10242 0x169c0bd81db0bbe 0x47c0c682e50402) (w 0x61400e805902da 0xde401f80170046 0x7e425a400b8076 0xfe16d814e8077)))) (q (q (q (w 0x132a034c2eb0991 0x55c1b640718122 0xda419e814a80ff 0x177c03881db00fe) (w 0x234024803700d2 0x9940bb81cd0096 0xec0b6805d0c6e 0x8740118185003a)) (q (w 0x97c11c86f30426 0xb82005c0170016 0x7dc04e404b876a 0x5ec0ed8051019e) (w 0xa400a82e50402 0x274064821680a3 0x5410085df0066 0x1440e680650096))) (q (q (w 0x61400e805902da 0x2e005804b802e 0x61c19581c102f1 0x16341278241010a) (w 0x14600b80230016 0xe0420280dd0ce9 0x1440468083002a 0x9c41c18335003a)) (q (w 0x93c0e6858d0482 0x61400b800b0046 0xb0403080be802b 0x6c3358245005a) (w 0x16340ac817f00a6 0x874129402d8366 0x3c40e9834b005a 0xb600e8303048e))))) (q (q (q (q (w 0x13c41a88369031d 0xc0c12380f1005a 0x7425584c1096a 0x33c16d8244805b) (w 0x12cc01680850826 0x8c00584b50982 0xf62016c015002e 0x6c3a340518606)) (q (w 0x4bc209835d05b6 0x132c26b80290992 0xb54130809e80b3 0x6e00d80eb048a) (w 0xb6c0bf81e502e1 0x6e296858d0036 0x1860e681ed025d 0xb40c285210036))) (q (q (w 0x5c011800b002a 0xbd401f82448037 0x324222403f8196 0x176401f81cd0066) (w 0xce0c283d900a2 0xfe06782ed0489 0xfc22381a1004d 0xcc28a806103b6)) (q (w 0x7401680590036 0x8c0058017030a 0xa400b400b802a 0x177c0484015803a) (w 0x13240b68015039a 0x7425584cb09ae 0x54c2d24015830a 0x6e00581270076)))) (q (q (q (w 0x8c00b805d04c9 0x23438985a4804f 0x5400d8027039a 0x560058185024e) (w 0x8c00a83730215 0x12c00ac00b002e 0x30c05681c28037 0x594302840b02e6)) (q (w 0x6c1a582f90646 0x8c0c2801d002a 0x2c07680f3002e 0xc2403c400b8082) (w 0x8d401e804e802b 0x76c00a401780ba 0x6e0aa8376802b 0x12a424d83030145))) (q (q (w 0x124c24884a3093a 0x66a011c00b003a 0x41c36b873f024a 0x7406580b70092) (w 0x1af2013c5af00ba 0x9c07886e903c6 0x117c01180d70b5e 0x4ec3b94029803a)) (q (w 0xc00281070dae 0x9e05580268007 0x73425483bf0935 0x1274253801f004a) (w 0x35c08c40258016 0xa402e8025005b 0x3406c40298082 0x117c36c81b9035a)))))) (q (q (q (q (q (w 0x17401180d7004e 0x6a2006c029003a 0x524094812d035a 0x4242e281b70b7a) (w 0x8406484388047 0x9d400a81bb08aa 0xecc24d84a90606 0x124c24884a3093a)) (q (w 0x5c0ef800b003a 0x8a00ac00d0052 0x3402e8015000e 0xb2006c0410052) (w 0x76c2e5401580ba 0x2c00e84930922 0x35401c40178606 0x3418180170266))) (q (q (w 0x12440ed801f00ba 0x1274005801d0926 0x104254849b00d6 0x10200bc00d0016) (w 0x74249800d056e 0x7e00b800b0922 0x5c00f80250081 0x5fc35b8052802f)) (q (w 0x26c029401f8366 0x14a010c1b302fe 0xa641e583cf057a 0x100c1b5836100be) (w 0xc413581ad003e 0x19a003c081000e 0x36402181610536 0x2dc0ce80190c5e)))) (q (q (q (w 0x1b6402480750116 0x93411680530b5e 0x1b4381805d01ae 0x6606b85af005e) (w 0x384000802b0a9d 0x12420180b704ae 0x35c2d7802f00ba 0x1c0c0018017059a)) (q (w 0x17ba000c01701ae 0x8b403b821d0e62 0x93410f80190db2 0x2c00e800100da) (w 0x16bc017805d001a 0x1a000c01701ae 0x3402e8001036e 0x5a000c041002e))) (q (q (w 0x133a000c001002a 0x124c04480470356 0x2c00e84ab09a2 0x2c0d380ae8007) (w 0x1a2c02d40078002 0x1a7c16a803705b6 0x28429c81090416 0x400e82c304ee)) (q (w 0xc00382bb001b 0xdf4039805a802b 0x400e80150aa2 0x168a00ac0070006) (w 0x7a2002c005020e 0x9e41738409021a 0x143c00a8547006e 0xc0008007001a))))) (q (q (q (q (w 0xae40058034800f 0xf3a006c0010016 0x12e433385430ed6 0x54413a84fb0762) (w 0x1c0db80030002 0x140a00ac00d0142 0x1a2c0a684af08a6 0xb5409382db028a)) (q (w 0x1674095820b0322 0xc00080150212 0x340508007036e 0x5ec12a80e6802b) (w 0x542a8837d0046 0x1c00680010742 0x80426c80de800f 0x9d4022855106fa))) (q (q (w 0x400381df0766 0x8aa001c00d0006 0xe84050869f0212 0x414040078002) (w 0xb9c20440158006 0xdc00a8109021a 0x392001c00d0006 0x2c24e800700ae)) (q (w 0x400182e50512 0x2c16540038082 0x4540e2400d8002 0x740238492802b) (w 0x6dc00a40178016 0x562c581eb0212 0xc00582b70921 0xc1a58015002e)))) (q (q (q (w 0x6615982b4802b 0x176400c83ab04e9 0x66000801d0192 0x64c0fe821b01b5) (w 0x400e82b500f6 0x6600c83ab04ea 0x10e422a82e30cb9 0x42424e84a70936)) (q (w 0x13406780cb082e 0x7e00b80030016 0x126c254827b0919 0x8e0058491093a) (w 0x181412d82490479 0x6d4325835f0736 0x60415785b7069a 0x4ac2ce820b0022))) (q (q (w 0xb9c0d4806f012e 0x4340018001022a 0x5c00f80230212 0x5409140178032) (w 0xb5c1e3857e8033 0x6c0318581053e 0x82c0088613027e 0xbec05b807d0556)) (q (w 0x28400380ab0aee 0x6dc00a80010586 0x5c0018019000a 0x5415440198196) (w 0x171a00cc019002e 0x8fc03e8011078e 0x15dc17d80b70042 0x6dc05080070366))))))) (q (q (q (w 0x6400680050002 0xe00b8003002a 0x32400180c502e9 0x5400c831103c2) (w 0x48a001c0170002 0x1822006c015001a 0x7425781d90efa 0x46c15440118002)) (q (w 0x6600b800d039e 0x4400c837f060d 0x73c04785a102d6 0x4600b8003001a) (w 0x1c2bb807704f9 0x14000801d0142 0x1df434284f4800b 0x77c00084af0bb2))) (q (q (w 0x150a003c00d000a 0x9d4062837f03ea 0x140ef80070ba2 0x5c001800d0002) (w 0xc4415440078022 0xc0068001000a 0x540038011002e 0x502001c041002e)) (q (w 0x136427383b706fe 0x4c33c81df0002 0xc24a8009001e 0x81c02a40018016) (w 0xc24a8001041a 0x16 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h87 h95 h109 h111 h112 h117 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u87 Z2847 87) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u142 := (R Z3452 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400259 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1666 1) 34),Z3317,(R (R u1 Z18 1) u2 2)⟩,⟨Z512,(R (R Z2008 u111 111) u119 119),Z4006,Z512⟩,⟨(R u87 Z949 87),Z2331,Z4112,(R u87 Z949 87)⟩,⟨(R u82 Z1332 82),(R (R Z2829 u23 23) u53 53),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1742 98),Z3903,(R u65 Z127 65)⟩,⟨(R u79 Z557 79),(R Z2063 u112 112),Z4044,(R u79 Z557 79)⟩,⟨Z1023,Z2488,(R (R Z4132 u109 109) u126 126),Z1023⟩,⟨Z1400,Z2965,Z1400,Z1400⟩⟩,⟨⟨Z262,Z1796,Z3928,Z262⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2163 98),(R (R Z4064 u93 93) u126 126),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u87 Z1167 87),(R (R Z2642 u119 119) u123 123),Z4156,(R u87 Z1167 87)⟩,⟨Z1440,(R Z3093 u188 188),Z1440,Z1440⟩⟩,⟨⟨(R u80 Z394 80),Z1882,(R Z3951 u109 109),(R u80 Z394 80)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2233,(R Z4085 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u87 Z1218 87),(R u125 (R u117 Z2734 117) 125),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1538,(R u63 Z3242 63),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1692 65) 98),Z3613,(R u65 Z27 65)⟩,⟨Z541,Z2019,(R Z4012 u121 121),Z541⟩,⟨(R u87 Z961 87),Z2345,Z4117,(R u87 Z961 87)⟩,⟨(R Z1364 u155 155),Z2869,(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z139,Z1765,Z3911,Z139⟩,⟨(R u80 Z598 80),Z2077,(R Z4049 u126 126),(R u80 Z598 80)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R u34 (R u18 Z2557 18) 34),(R (R Z4138 u112 112) u121 121),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1421,(R u63 Z3019 63),Z1421,Z1421⟩⟩,⟨⟨Z307,(R u98 Z1827 98),Z3934,Z307⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z2195 u171 171),(R Z4069 u109 109),(R u80 (R u79 Z804 79) 80)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2652,(R Z4164 u126 126),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1446,(R (R Z3118 u123 123) u128 128),Z1446,Z1446⟩⟩,⟨⟨Z406,(R u98 Z1937 98),Z3957,Z406⟩,⟨(R u82 Z901 82),Z2257,Z4096,(R u82 Z901 82)⟩,⟨Z1234,(R u125 (R u117 Z2744 117) 125),Z1234,Z1234⟩,⟨(R u63 Z1560 63),(R u63 Z3246 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1730 98),Z3767,(R u65 Z31 65)⟩,⟨(R u79 Z545 79),Z2029,(R Z4034 u93 93),(R u79 Z545 79)⟩,⟨(R u82 Z997 82),(R u63 Z2394 63),Z4122,(R u82 Z997 82)⟩,⟨Z1370,(R (R Z2906 u119 119) u128 128),Z1370,Z1370⟩⟩,⟨⟨Z194,Z1779,Z3916,Z194⟩,⟨Z618,(R (R Z2116 u109 109) u121 121),(R Z4054 u93 93),Z618⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2586 82) 98),Z4145,(R u82 Z1108 82)⟩,⟨Z1426,(R u63 Z3029 63),Z1426,Z1426⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u98 Z1837 98),(R Z3939 u126 126),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u80 (R u79 Z809 79) 80),Z2211,Z4075,(R u80 (R u79 Z809 79) 80)⟩,⟨(R u87 Z1210 87),Z2682,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z1473 u61 61) u157 157),(R (R Z3198 u61 61) u190 190),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z446 65),Z1958,Z3984,(R u65 Z446 65)⟩,⟨(R u82 Z909 82),Z2269,(R Z4102 u126 126),(R u82 Z909 82)⟩,⟨(R Z1282 u93 93),(R u117 Z2782 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z1629 u16 16) u160 160),(R u63 Z3267 63),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1736 98),Z3895,(R u65 Z117 65)⟩,⟨(R u79 Z551 79),Z2043,Z4039,(R u79 Z551 79)⟩,⟨(R u82 Z1007 82),(R Z2456 u176 176),(R Z4127 u109 109),(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1791,Z3923,(R u65 Z237 65)⟩,⟨(R u79 Z646 79),(R u98 Z2152 98),(R Z4059 u93 93),(R u79 Z646 79)⟩,⟨(R u82 Z1120 82),Z2624,Z4150,(R u82 Z1120 82)⟩,⟨Z1430,(R u63 Z3036 63),Z1430,Z1430⟩⟩,⟨⟨(R u79 Z344 79),Z1854,Z3946,(R u79 Z344 79)⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z2222 u111 111) u123 123),Z4080,(R (R u80 Z829 80) u112 112)⟩,⟨(R u87 Z1214 87),Z2697,(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨Z1503,(R u63 Z3234 63),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z452 65),(R Z1983 u167 167),Z3994,(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2299 u61 61) u173 173),Z4107,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1322 82),(R Z2805 u126 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u80 Z1644 80),(R u63 Z3271 63),(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1668 1) 34),Z3318,(R u65 Z24 65)⟩,⟨Z515,(R (R Z2009 u111 111) u119 119),Z4009,Z515⟩,⟨(R u87 Z950 87),Z2332,(R Z4113 u126 126),(R u87 Z950 87)⟩,⟨Z1337,Z2859,Z1337,Z1337⟩⟩,⟨⟨(R u65 Z128 65),(R u98 (R Z1745 u66 66) 98),Z3906,(R u65 Z128 65)⟩,⟨Z558,Z2064,Z4046,Z558⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z2511 u53 53),(R Z4134 u112 112),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1401,Z2966,Z1401,Z1401⟩⟩,⟨⟨(R Z298 u66 66),(R u34 Z1800 34),Z3929,(R Z298 u66 66)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2170,Z4066,(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z2645 u119 119) u123 123),(R Z4157 u126 126),(R (R u87 Z1176 87) u95 95)⟩,⟨Z1441,(R Z3094 u188 188),Z1441,Z1441⟩⟩,⟨⟨(R u80 Z396 80),(R u117 Z1894 117),(R Z3952 u112 112),(R u80 Z396 80)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2242,(R Z4086 u112 112),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,(R u125 (R u117 Z2735 117) 125),Z1223,Z1223⟩,⟨Z1540,(R u63 Z3243 63),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1694 65) 98),Z3632,(R u65 Z28 65)⟩,⟨Z542,Z2020,Z4013,Z542⟩,⟨(R u87 Z962 87),(R u63 Z2385 63),Z4118,(R u87 Z962 87)⟩,⟨(R Z1366 u155 155),Z2875,(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R Z190 u66 66),Z1766,Z3912,(R Z190 u66 66)⟩,⟨(R u80 Z609 80),Z2094,(R Z4050 u93 93),(R u80 Z609 80)⟩,⟨(R u18 Z1082 18),(R u34 (R u18 Z2561 18) 34),(R Z4139 u112 112),(R u18 Z1082 18)⟩,⟨Z1423,(R u63 Z3023 63),Z1423,Z1423⟩⟩,⟨⟨(R u87 Z329 87),(R u98 Z1828 98),Z3936,(R u87 Z329 87)⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z2196 u171 171),(R Z4070 u112 112),(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2678,(R Z4165 u121 121),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R (R Z1469 u61 61) u157 157),(R (R Z3119 u123 123) u128 128),(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1942 98),(R Z3958 u121 121),(R u65 Z437 65)⟩,⟨(R u82 Z903 82),Z2258,(R Z4098 u121 121),(R u82 Z903 82)⟩,⟨Z1235,(R u125 (R u117 Z2746 117) 125),Z1235,Z1235⟩,⟨(R u63 Z1566 63),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1731 98),Z3820,(R u65 Z32 65)⟩,⟨Z546,Z2031,Z4035,Z546⟩,⟨(R u82 Z998 82),(R u63 Z2396 63),(R Z4123 u126 126),(R u82 Z998 82)⟩,⟨Z1375,(R (R Z2907 u119 119) u128 128),Z1375,Z1375⟩⟩,⟨⟨(R u1 Z200 1),Z1780,(R Z3917 u126 126),(R u1 Z200 1)⟩,⟨Z628,Z2117,(R (R Z4055 u93 93) u109 109),Z628⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2587 82) 98),Z4146,(R u82 Z1109 82)⟩,⟨Z1427,(R u63 Z3030 63),Z1427,Z1427⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1839 98),Z3942,(R u79 Z341 79)⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z2217 u111 111) u123 123),(R Z4076 u121 121),(R u80 (R u79 Z811 79) 80)⟩,⟨(R u87 Z1211 87),Z2690,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1500,(R (R Z3200 u61 61) u190 190),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z447 65),Z1959,(R Z3986 u93 93),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),(R Z2271 u112 112),Z4103,(R u82 Z910 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R u117 Z2783 117),(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩,⟨(R (R Z1630 u16 16) u160 160),(R u63 Z3268 63),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1737 98),Z3896,(R u65 Z118 65)⟩,⟨Z554,Z2047,(R Z4040 u109 109),Z554⟩,⟨(R u82 Z1009 82),(R (R Z2458 u16 16) u176 176),(R Z4129 u109 109),(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2911 u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),Z1792,(R Z3924 u93 93),(R u65 Z238 65)⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z2154 98),(R Z4061 u93 93),(R (R Z669 u93 93) u109 109)⟩,⟨(R u87 Z1156 87),Z2630,(R Z4152 u126 126),(R u87 Z1156 87)⟩,⟨Z1433,(R u63 Z3037 63),Z1433,Z1433⟩⟩,⟨⟨(R u87 Z345 87),Z1867,Z3948,(R u87 Z345 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z4082,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u87 Z1215 87),Z2699,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1504,(R u63 Z3235 63),Z1504,Z1504⟩⟩,⟨⟨Z455,Z1985,Z3996,Z455⟩,⟨Z917,(R (R Z2300 u61 61) u173 173),Z4108,Z917⟩,⟨(R u82 Z1323 82),(R u63 Z2811 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u80 Z1646 80),(R u63 Z3272 63),(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1669 1) 34),Z3488,(R u65 Z25 65)⟩,⟨Z522,(R (R Z2010 u111 111) u119 119),Z4010,Z522⟩,⟨Z952,Z2333,(R Z4114 u109 109),Z952⟩,⟨Z1341,Z2862,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z129 65),Z1746,(R Z3908 u109 109),(R u65 Z129 65)⟩,⟨Z565,Z2065,(R Z4047 u121 121),Z565⟩,⟨(R u87 Z1052 87),(R Z2538 u121 121),(R Z4135 u112 112),(R u87 Z1052 87)⟩,⟨Z1404,Z3007,Z1404,Z1404⟩⟩,⟨⟨(R Z299 u66 66),(R u34 Z1801 34),(R Z3930 u109 109),(R Z299 u66 66)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2191 u171 171),Z4067,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z4162 u121 121),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1443,(R Z3096 u188 188),Z1443,Z1443⟩⟩,⟨⟨(R u80 Z399 80),(R Z1900 u109 109),Z3954,(R u80 Z399 80)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2252,Z4090,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1224,(R u117 Z2736 117),Z1224,Z1224⟩,⟨(R (R Z1551 u93 93) u126 126),(R u63 Z3244 63),(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R u65 Z1695 65) 98),Z3633,(R u65 Z29 65)⟩,⟨(R u79 Z543 79),Z2021,Z4014,(R u79 Z543 79)⟩,⟨Z963,(R u63 Z2388 63),Z4120,Z963⟩,⟨(R Z1367 u155 155),Z2901,(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨(R Z191 u66 66),Z1777,Z3914,(R Z191 u66 66)⟩,⟨(R u80 Z610 80),(R (R Z2111 u109 109) u121 121),(R Z4052 u93 93),(R u80 Z610 80)⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2577 82) 98),(R (R Z4140 u112 112) u126 126),(R u82 Z1103 82)⟩,⟨Z1424,(R u63 Z3024 63),Z1424,Z1424⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u98 Z1829 98),(R Z3937 u121 121),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u80 (R u79 Z806 79) 80),Z2198,Z4072,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1182,Z2680,(R (R Z4166 u121 121) u126 126),Z1182⟩,⟨(R (R Z1470 u61 61) u157 157),(R (R Z3120 u123 123) u128 128),(R (R Z1470 u61 61) u157 157),(R (R Z1470 u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1943 98),Z3959,(R u65 Z440 65)⟩,⟨(R u82 Z906 82),Z2259,Z4100,(R u82 Z906 82)⟩,⟨Z1248,(R (R u117 Z2749 117) u119 119),Z1248,Z1248⟩,⟨Z1606,(R u63 Z3265 63),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1732 98),Z3866,(R (R u65 Z34 65) u66 66)⟩,⟨Z548,Z2040,Z4037,Z548⟩,⟨(R u82 Z999 82),(R u63 Z2399 63),(R (R Z4124 u109 109) u112 112),(R u82 Z999 82)⟩,⟨(R Z1388 u95 95),(R Z2908 u119 119),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1789,Z3918,(R u65 Z231 65)⟩,⟨Z638,(R u98 Z2145 98),(R (R Z4056 u93 93) u112 112),Z638⟩,⟨(R u82 Z1113 82),Z2594,(R Z4148 u121 121),(R u82 Z1113 82)⟩,⟨Z1428,(R u63 Z3031 63),Z1428,Z1428⟩⟩,⟨⟨(R u87 Z342 87),(R u98 Z1841 98),Z3944,(R u87 Z342 87)⟩,⟨(R u80 Z814 80),(R (R Z2219 u111 111) u123 123),Z4077,(R u80 Z814 80)⟩,⟨(R u87 Z1212 87),Z2691,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1501,(R (R Z3201 u61 61) u190 190),Z1501,Z1501⟩⟩,⟨⟨(R u65 Z449 65),Z1961,Z3988,(R u65 Z449 65)⟩,⟨(R u82 Z912 82),(R Z2275 u112 112),(R Z4104 u109 109),(R u82 Z912 82)⟩,⟨(R u82 Z1316 82),(R u117 Z2789 117),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1631 u16 16) u160 160),(R u63 Z3269 63),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),Z3901,(R u65 Z125 65)⟩,⟨(R u79 Z555 79),Z2053,(R Z4041 u112 112),(R u79 Z555 79)⟩,⟨(R u82 Z1010 82),(R (R Z2459 u16 16) u176 176),(R (R Z4130 u109 109) u121 121),(R u82 Z1010 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2934 u61 61) u185 185),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1794,Z3925,(R u65 Z239 65)⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z2157 98),(R (R Z4062 u93 93) u121 121),(R (R Z695 u16 16) u142 142)⟩,⟨(R u87 Z1158 87),Z2636,Z4154,(R u87 Z1158 87)⟩,⟨Z1436,Z3071,Z1436,Z1436⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z1875 u53 53),Z3949,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2229,(R Z4083 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u87 Z1216 87),(R u125 (R u117 Z2731 117) 125),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1510,(R u63 Z3236 63),Z1510,Z1510⟩⟩,⟨⟨Z486,Z1991,(R Z3998 u109 109),Z486⟩,⟨Z926,(R (R Z2302 u61 61) u173 173),Z4110,Z926⟩,⟨(R u82 Z1325 82),(R u63 Z2814 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u80 Z1649 80),(R u63 Z3273 63),(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1689 65) 98),Z3525,(R u65 Z26 65)⟩,⟨(R u79 Z539 79),Z2011,(R Z4011 u121 121),(R u79 Z539 79)⟩,⟨(R u87 Z960 87),Z2339,(R Z4115 u112 112),(R u87 Z960 87)⟩,⟨(R Z1363 u155 155),Z2863,(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z130 65),Z1763,(R Z3909 u112 112),(R u65 Z130 65)⟩,⟨(R u80 Z597 80),Z2076,Z4048,(R u80 Z597 80)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R u34 (R u18 Z2551 18) 34),(R Z4137 u112 112),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1413,(R (R Z3016 u121 121) u126 126),Z1413,Z1413⟩⟩,⟨⟨Z300,(R u98 Z1826 98),(R Z3931 u112 112),Z300⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2193 u171 171),Z4068,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2647,Z4163,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1445,Z3117,Z1445,Z1445⟩⟩,⟨⟨Z402,(R u98 Z1932 98),Z3955,Z402⟩,⟨(R u18 (R Z900 u2 2) 18),Z2253,Z4092,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1226,(R u125 (R u117 Z2743 117) 125),Z1226,Z1226⟩,⟨(R u63 Z1557 63),(R u63 Z3245 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R Z1729 u2 2) 34),Z3670,(R u65 Z30 65)⟩,⟨(R u79 Z544 79),Z2026,(R Z4016 u126 126),(R u79 Z544 79)⟩,⟨Z967,(R u63 Z2390 63),(R Z4121 u121 121),Z967⟩,⟨Z1369,Z2904,Z1369,Z1369⟩⟩,⟨⟨(R Z193 u66 66),Z1778,(R Z3915 u121 121),(R Z193 u66 66)⟩,⟨Z615,(R (R Z2115 u109 109) u121 121),(R Z4053 u93 93),Z615⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2583 82) 98),Z4142,(R u82 Z1107 82)⟩,⟨Z1425,(R u63 Z3025 63),Z1425,Z1425⟩⟩,⟨⟨(R u87 Z336 87),(R u98 Z1836 98),Z3938,(R u87 Z336 87)⟩,⟨(R u80 (R u79 Z808 79) 80),Z2205,Z4073,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1202,Z2681,(R Z4167 u126 126),Z1202⟩,⟨(R (R Z1471 u61 61) u157 157),(R (R Z3122 u123 123) u128 128),(R (R Z1471 u61 61) u157 157),(R (R Z1471 u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),(R Z3960 u126 126),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),Z2265,(R Z4101 u126 126),(R u82 Z907 82)⟩,⟨Z1264,Z2753,Z1264,Z1264⟩,⟨Z1607,(R u63 Z3266 63),Z1607,Z1607⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1735 98),Z3868,Z88⟩,⟨(R u79 Z550 79),Z2041,Z4038,(R u79 Z550 79)⟩,⟨(R u82 Z1000 82),Z2446,(R Z4126 u109 109),(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2909 u119 119) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),Z1790,Z3921,(R u65 Z232 65)⟩,⟨(R u79 Z645 79),(R u98 Z2151 98),(R Z4058 u93 93),(R u79 Z645 79)⟩,⟨(R u82 Z1115 82),(R Z2619 u179 179),Z4149,(R u82 Z1115 82)⟩,⟨Z1429,(R u63 Z3035 63),Z1429,Z1429⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1852,(R Z3945 u93 93),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u80 Z815 80),(R (R Z2221 u111 111) u123 123),(R Z4078 u126 126),(R u80 Z815 80)⟩,⟨(R u87 Z1213 87),Z2696,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1502,(R u63 Z3233 63),Z1502,Z1502⟩⟩,⟨⟨(R u65 Z450 65),(R Z1982 u167 167),Z3992,(R u65 Z450 65)⟩,⟨(R u82 Z914 82),(R (R Z2297 u61 61) u173 173),(R Z4105 u112 112),(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),Z2795,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1632 u16 16) u160 160),(R u63 Z3270 63),(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1740 98),(R Z3902 u93 93),(R u65 Z126 65)⟩,⟨(R u79 Z556 79),(R Z2059 u112 112),Z4043,(R u79 Z556 79)⟩,⟨(R u82 Z1011 82),(R (R Z2460 u16 16) u176 176),(R Z4131 u109 109),(R u82 Z1011 82)⟩,⟨Z1394,(R (R Z2938 u61 61) u185 185),Z1394,Z1394⟩⟩,⟨⟨Z244,Z1795,Z3927,Z244⟩,⟨Z722,(R u98 Z2160 98),(R Z4063 u93 93),Z722⟩,⟨(R u87 Z1161 87),(R (R Z2641 u119 119) u123 123),(R Z4155 u121 121),(R u87 Z1161 87)⟩,⟨Z1438,(R Z3092 u188 188),Z1438,Z1438⟩⟩,⟨⟨Z353,(R u117 Z1881 117),Z3950,Z353⟩,⟨(R u82 (R u65 Z859 65) 82),Z2230,(R Z4084 u109 109),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u87 Z1217 87),(R u117 Z2733 117),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1516,(R u63 Z3241 63),Z1516,Z1516⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2005 u111 111) u119 119),(R Z4000 u112 112),(R Z510 u66 66)⟩,⟨(R u87 Z948 87),Z2330,(R Z4111 u121 121),(R u87 Z948 87)⟩,⟨(R u82 Z1329 82),(R u63 Z2823 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 Z3274 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
