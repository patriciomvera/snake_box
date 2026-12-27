import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218677297294) (lf 14295916693) (lf 1711436585663037532)) (node (lf 1187857) (lf 11511308765289616048152) (lf 68725987057693) (lf 3359035)) (node (lf 120407060603019) (lf 127008023044231) (lf 128108608413863) (lf 3539313)) (node (lf 1035927981128999046) (lf 114363102478478) (lf 62129454063665) (lf 113261912113206))) (node (node (lf 40133852274697) (lf 63225475784723) (lf 118761685926086) (lf 2040049)) (node (lf 1220755) (lf 32439015923739) (lf 139103322218653) (lf 3440975)) (node (lf 121508719730843) (lf 14564270217) (lf 13282196226605859799080) (lf 3391869)) (node (lf 1400875) (lf 62128917192721) (lf 1666395641519816786) (lf 1687630))) (node (node (lf 13624369291) (lf 1089973376486105234) (lf 123709622509721) (lf 3547567)) (node (lf 1253511) (lf 33539064438813) (lf 53332555800657) (lf 3375457)) (node (lf 53328528744465) (lf 120410416439435) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 837765199746654346) (lf 8855378520966094717072) (lf 68727329415253) (lf 136353267253326))) (node (node (lf 96216999387275) (lf 9002857885867424759956) (lf 120410684874907) (lf 3457325)) (node (lf 14563942553) (lf 1745097) (lf 194621209362531) (lf 3342697)) (node (lf 56628540153895) (lf 13758980237) (lf 68726792233005) (lf 128653061865496)) (node (lf 15906349229) (lf 133605092909203) (lf 2039929) (lf 128657893703776)))) (node (node (node (lf 9799024774) (lf 62125695688721) (lf 16443482325) (lf 16980549869)) (node (lf 44533509398543) (lf 136901614297257) (lf 123709890977997) (lf 3350935)) (node (lf 12550627467) (lf 1646665) (lf 1044962122311188646) (lf 3473779)) (node (lf 3825606697) (lf 53331750412365) (lf 1657386792259289136) (lf 126456051843126))) (node (node (lf 2885804043) (lf 102816619602099) (lf 66526963769431) (lf 3162371)) (node (lf 1728659) (lf 11584834533905444192282) (lf 8265136760400524181660) (lf 3408215)) (node (lf 8117288054694580748428) (lf 58829174317131) (lf 136904835915977) (lf 3359103)) (node (lf 32438747488267) (lf 123709085573321) (lf 134706483716275) (lf 1884262))) (node (node (lf 112709673787531) (lf 7852204085) (lf 136903761928345) (lf 3244315)) (node (lf 1499283) (lf 103916399665309) (lf 12986944728738600517664) (lf 3490145)) (node (lf 15100813469) (lf 981897982156300426) (lf 129758144512202) (lf 131951059927056)) (node (lf 4094042157) (lf 63227623530515) (lf 13724918087124272185396) (lf 126458199326806))) (node (node (lf 113809185431687) (lf 1396149973103861810) (lf 120960977551514) (lf 3457327)) (node (lf 50029725442067) (lf 47834058006599) (lf 16242229475) (lf 3457387)) (node (lf 10847144912192706764806) (lf 15906611405) (lf 139104396091627) (lf 102265050841116)) (node (lf 34637770711055) (lf 1089990970819895442) (lf 1693419988130267192) (lf 131956831289446)))) (node (node (node (lf 13355786375) (lf 97318524493969) (lf 48934106587207) (lf 16980484285)) (node (lf 7674566190327676371080) (lf 1116994424628740264) (lf 121510733455517) (lf 3227973)) (node (lf 120409073868939) (lf 7047028745) (lf 66528037642343) (lf 3342709)) (node (lf 12416524455) (lf 44535523123217) (lf 16175145137) (lf 113262180548666))) (node (node (lf 9597722763) (lf 133603213615283) (lf 53332287332377) (lf 3285391)) (node (lf 15944596496403) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3539287)) (node (lf 1319067) (lf 12175328513094859710474) (lf 1117020816129196200) (lf 3473791)) (node (lf 96218878664843) (lf 123709085573265) (lf 134156727894194) (lf 2031736))) (node (node (lf 918828892453732493) (lf 12685058227) (lf 1794139) (lf 3293473)) (node (lf 1761415) (lf 139100906021021) (lf 15101305041) (lf 3309923)) (node (lf 1008894837687255184) (lf 6241755211) (lf 1941613) (lf 100065759117336)) (node (lf 11879686315) (lf 120410953392339) (lf 136905641320629) (lf 138552827412566))) (node (node (lf 11745222795) (lf 12416639143) (lf 53332555817045) (lf 3359031)) (node (lf 50031738707979) (lf 56630687883271) (lf 57731273482279) (lf 3309933)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 139104127639725) (lf 119857237147676)) (node (lf 11142112669538808283150) (lf 7852433491) (lf 16712114361) (lf 136355146301546)))) (node (node (node (lf 1368199) (lf 1080961228892078224) (lf 1540282755446358086) (lf 25636356158)) (node (lf 1204243) (lf 1531963) (lf 139103322218709) (lf 3162443)) (node (lf 51129505521691) (lf 13490512009) (lf 66528037642313) (lf 3449251)) (node (lf 11879653513) (lf 62128917192781) (lf 1990771) (lf 128655343566906))) (node (node (lf 10403045515) (lf 133602945163411) (lf 123709622509781) (lf 3416479)) (node (lf 810733705035423890) (lf 102816283967642) (lf 6376087639) (lf 3473755)) (node (lf 1318945) (lf 113813212455051) (lf 59930565173291) (lf 85771570872336)) (node (lf 102816082649227) (lf 132506252353737) (lf 133605831098546) (lf 123159127523406))) (node (node (lf 43433863536651) (lf 12416622741) (lf 12765570287955625000986) (lf 3260709)) (node (lf 1253401) (lf 4228341807) (lf 1013430876934635680) (lf 3457383)) (node (lf 1482925) (lf 7315628109) (lf 68726792478797) (lf 117657945423896)) (node (lf 12685025453) (lf 120410819158163) (lf 1135043461982863572) (lf 131956025983066))) (node (node (lf 13892706439) (lf 66524279136309) (lf 51133398294557) (lf 3506487)) (node (lf 14698127515) (lf 127008023060679) (lf 1612345848116068390) (lf 3441009)) (node (lf 127005338427527) (lf 114912858300615) (lf 1135039063399170220) (lf 136349911810076)) (node (lf 792729753094504590) (lf 7852433429) (lf 68727329366109) (lf 138554706460786))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 14832836821) (lf 1711436585663037500)) (node (lf 44531361898509) (lf 101717107974297) (lf 68725718556701) (lf 3391803)) (node (lf 120409073885339) (lf 963883583378350214) (lf 127008828350631) (lf 3359091)) (node (lf 1035927981531652230) (lf 114363102445710) (lf 1657386792527921232) (lf 117659958689846))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 1777753) (lf 2040033)) (node (lf 14161191059) (lf 11584834534455804051498) (lf 139103053717661) (lf 3457359)) (node (lf 121506840682637) (lf 15638012041) (lf 136905372803303) (lf 3416479)) (node (lf 32438747504683) (lf 123709085573325) (lf 1666395641519816754) (lf 1753174))) (node (node (lf 13624500363) (lf 3825639475) (lf 136903762043081) (lf 3383707)) (node (lf 1499289) (lf 68723570860077) (lf 53332555800609) (lf 3408225)) (node (lf 1297054836503805968) (lf 129206509461643) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 1053937981860438154) (lf 8855446076609772716176) (lf 68727329415221) (lf 138552290541646))) (node (node (lf 113809185431691) (lf 1499191) (lf 120960977617098) (lf 3359023)) (node (lf 7969822190145161560200) (lf 1745101) (lf 194621209395299) (lf 3359083)) (node (lf 30239724199943) (lf 14832771277) (lf 13429734148749316948012) (lf 131951596797976)) (node (lf 15906218125) (lf 133605361344659) (lf 66528306077785) (lf 131956428636256)))) (node (node (node (lf 4764852231) (lf 62125695639569) (lf 14832803989) (lf 16980549853)) (node (lf 44533509529617) (lf 136901614297241) (lf 139103322218715) (lf 3547567)) (node (lf 14698111115) (lf 5436416071) (lf 127558852591782) (lf 3506547)) (node (lf 7046832169) (lf 62127843434573) (lf 16175177937) (lf 131953610063926))) (node (node (lf 5033287691) (lf 100617462112403) (lf 53332287348761) (lf 3187075)) (node (lf 12013756563) (lf 103916399648939) (lf 9298167940976811344028) (lf 3424599)) (node (lf 8117414157133615939732) (lf 58829979623499) (lf 136904835915945) (lf 3383707)) (node (lf 58827831894059) (lf 132505178595529) (lf 134706483585203) (lf 1917034))) (node (node (lf 112710479093899) (lf 7852236853) (lf 8265118743802991411352) (lf 3178785)) (node (lf 1761427) (lf 139100906021045) (lf 12986944728738600452128) (lf 3514795)) (node (lf 10805780625) (lf 1053955576194228362) (lf 129758144512170) (lf 136349106503696)) (node (lf 7315267629) (lf 63228026216531) (lf 13724936101522781667380) (lf 128657222615126))) (node (node (lf 11745239183) (lf 1396149973103861798) (lf 990912328639266970) (lf 3506479)) (node (lf 32437539397643) (lf 56630687899719) (lf 16242262243) (lf 3506539)) (node (lf 100617059377319) (lf 14832738445) (lf 132507057873101) (lf 1277980)) (node (lf 11142112670088899674150) (lf 1089990970954113170) (lf 1693419988130136120) (lf 136354877866086)))) (node (node (node (lf 1171591) (lf 132503030849705) (lf 12617996333166656897094) (lf 139104664395965)) (node (lf 7674638247921714299016) (lf 1116994424628740248) (lf 139103053766861) (lf 3260741)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 62129454243913) (lf 3252619)) (node (lf 11342766217) (lf 62128917192783) (lf 132506789224625) (lf 119859250413626))) (node (node (lf 10403029131) (lf 133602810945683) (lf 66526963769417) (lf 3293443)) (node (lf 46731190542357) (lf 103366643826858) (lf 6510338139) (lf 3359067)) (node (lf 1319055) (lf 12175328519691929477130) (lf 1117024664621220008) (lf 3506559)) (node (lf 129204361732267) (lf 132505178595473) (lf 134156727763122) (lf 2064508))) (node (node (lf 1171471) (lf 12148170901) (lf 51133398278171) (lf 3178789)) (node (lf 1761463) (lf 1135011022429913260) (lf 123709890896033) (lf 3342691)) (node (lf 160532187676712) (lf 7315497035) (lf 68727060930667) (lf 102264782405656)) (node (lf 12684992683) (lf 133605092925651) (lf 139104664576213) (lf 123159932829786))) (node (node (lf 13892706443) (lf 12282388647) (lf 53332555817037) (lf 3408183)) (node (lf 10404224881745549475850) (lf 118211393167559) (lf 57731273252903) (lf 3342701)) (node (lf 127004935774343) (lf 12322848423588720623630) (lf 130307900154029) (lf 123155772080156)) (node (lf 97318524510375) (lf 6241853525) (lf 16712016089) (lf 138554169589866)))) (node (node (node (lf 1630343) (lf 1466419) (lf 14564384979) (lf 2072825)) (node (lf 3422773267) (lf 33539064487979) (lf 123709890928797) (lf 3244363)) (node (lf 51131384569883) (lf 14564335817) (lf 66528037642281) (lf 3187075)) (node (lf 15637815465) (lf 53331750395921) (lf 64329148555347) (lf 131953878499386))) (node (node (lf 11476787339) (lf 133603213598867) (lf 136903762043093) (lf 3449251)) (node (lf 954862087250813074) (lf 1548349) (lf 6376087631) (lf 3490139)) (node (lf 18143888220177) (lf 129207314784459) (lf 59930564976683) (lf 100065222246416)) (node (lf 129205167055019) (lf 123709085524113) (lf 2007157) (lf 126457662455886))) (node (node (lf 43433863536647) (lf 16443187381) (lf 12765570287955624935450) (lf 3309861)) (node (lf 48932092911641) (lf 4228309039) (lf 1859683) (lf 3506535)) (node (lf 12081004712) (lf 14027432139) (lf 68726792478765) (lf 119856968712216)) (node (lf 11879686285) (lf 133604958691475) (lf 1117027414004367540) (lf 136354072559706))) (node (node (lf 113811198697607) (lf 31339772715033) (lf 68725718605853) (lf 3522871)) (node (lf 102814874558611) (lf 127008023109831) (lf 1612345298024710182) (lf 3457393)) (node (lf 127005875298439) (lf 113813078204559) (lf 1974385) (lf 138548935098396)) (node (lf 96768768688294) (lf 14564368595) (lf 68727329366077) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 62125695688749) (lf 16443449557) (lf 1711436585662906428)) (node (lf 26940249612303) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 12550627475) (lf 1035941177416278150) (lf 127558852821190) (lf 3391859)) (node (lf 1384489) (lf 113813011087502) (lf 1657386792527921200) (lf 119858981978166))) (node (node (lf 1138699) (lf 63225878470707) (lf 53332287348821) (lf 1974497)) (node (lf 1269907) (lf 11584834534455804051482) (lf 139103053652125) (lf 3490127)) (node (lf 121508719763613) (lf 8560262142083443769480) (lf 132506789404873) (lf 3441021)) (node (lf 58827026571307) (lf 132505178595533) (lf 1666395641519685682) (lf 1785946))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 136903762043033) (lf 3211535)) (node (lf 1761433) (lf 68723570860061) (lf 53332555735073) (lf 3440993)) (node (lf 10805813401) (lf 129207314768011) (lf 130307900137643) (lf 123154966773776)) (node (lf 1053944578930204810) (lf 1728595) (lf 68727597867093) (lf 119861129461846))) (node (node (lf 9731956871) (lf 31339772796967) (lf 990912328639266970) (lf 3408175)) (node (lf 1269787) (lf 14228750536) (lf 133606435250403) (lf 3391851)) (node (lf 56628540203047) (lf 15906513101) (lf 13429788191944845393964) (lf 136349643374616)) (node (lf 1433647) (lf 981902380739747986) (lf 66528306077753) (lf 136354475212896)))) (node (node (node (lf 4765048839) (lf 97318524526737) (lf 9003002018649834406036) (lf 16980549821)) (node (lf 97317584773261) (lf 136901614280857) (lf 123709890977949) (lf 3178821)) (node (lf 14698373275) (lf 7047028807) (lf 127008761233574) (lf 3277173)) (node (lf 7046897705) (lf 44535523155985) (lf 16175177905) (lf 136351656640566))) (node (node (lf 2885902347) (lf 133602945179827) (lf 66526426882073) (lf 3195139)) (node (lf 14161240211) (lf 103916399583387) (lf 9298167940976811278492) (lf 3473751)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 128108608430249) (lf 3408255)) (node (lf 58827026554891) (lf 114912858284177) (lf 133605898215603) (lf 1966192))) (node (node (lf 918828891648401546) (lf 7852171285) (lf 9150562459341049888920) (lf 3211553)) (node (lf 14429905043) (lf 103916399599773) (lf 12986944728738332016672) (lf 3162467)) (node (lf 15100813465) (lf 1053962173263995018) (lf 129758144315562) (lf 138548129792016)) (node (lf 7315365933) (lf 50033618214931) (lf 139104933028083) (lf 131955757547606))) (node (node (lf 13892722831) (lf 1396149973036711974) (lf 120410617757850) (lf 3522863)) (node (lf 50031738724379) (lf 56630687948871) (lf 1892455) (lf 3178861)) (node (lf 96218610196615) (lf 1695823) (lf 132507057873069) (lf 113260167282716)) (node (lf 11142112670088899674126) (lf 1744981) (lf 1693419987324829752) (lf 138553901154406)))) (node (node (node (lf 11208351879) (lf 132503030849681) (lf 1540282755513507922) (lf 1139544861982818492)) (node (lf 7674638256168252850316) (lf 1116994424628641944) (lf 121510733389981) (lf 3293509)) (node (lf 1286173) (lf 14564270279) (lf 66527500755017) (lf 3375481)) (node (lf 15637749927) (lf 53331750412305) (lf 16174948529) (lf 123157785346106))) (node (node (lf 11476770955) (lf 102816619585683) (lf 53332287234073) (lf 3326211)) (node (lf 86321931657363) (lf 103366643826842) (lf 6510338135) (lf 3391835)) (node (lf 1269903) (lf 120410416455883) (lf 1925227) (lf 3539327)) (node (lf 102815948431499) (lf 123709085556881) (lf 1099011914909499570) (lf 117661569302606))) (node (node (lf 43431850270727) (lf 16443154611) (lf 51133398212635) (lf 3195173)) (node (lf 14429905031) (lf 1135011022027194524) (lf 15101304993) (lf 3359079)) (node (lf 1417385) (lf 6241787981) (lf 62129722712141) (lf 1245208)) (node (lf 11611234445) (lf 118211795902611) (lf 139104664576181) (lf 126458467762266))) (node (node (lf 113811198697611) (lf 101167352135846) (lf 68725987057755) (lf 3424567)) (node (lf 10537361547) (lf 127007486189767) (lf 1612345848116297798) (lf 3285391)) (node (lf 100617059360903) (lf 12322848423588720590862) (lf 1080994218401956012) (lf 128653330300956)) (node (lf 97318524510351) (lf 7852466261) (lf 1121530463204868280) (lf 136355548954736)))) (node (node (node (lf 13356032135) (lf 32439284441139) (lf 14564384967) (lf 2072817)) (node (lf 5570256915) (lf 33539064487963) (lf 139103322218701) (lf 3359055)) (node (lf 51131384602653) (lf 15638077641) (lf 13282160193960348811304) (lf 3219847)) (node (lf 15637881001) (lf 62128917192777) (lf 64329148424243) (lf 136351925076026))) (node (node (lf 13624270987) (lf 837769598330101906) (lf 123709622509769) (lf 3482023)) (node (lf 1253523) (lf 33539064504349) (lf 6376054863) (lf 3244381)) (node (lf 53328528777241) (lf 120410282221707) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 129204361715851) (lf 132505178546321) (lf 68727597867123) (lf 128656685744206))) (node (node (lf 9961593089371192508422) (lf 12685058197) (lf 12765570287405265141786) (lf 3326245)) (node (lf 10330573028833030774804) (lf 178126521466952) (lf 63229100089443) (lf 3211625)) (node (lf 1368103) (lf 14832738507) (lf 68727060930637) (lf 123155503644696)) (node (lf 15906250925) (lf 133605361377491) (lf 1135041812513849524) (lf 138553095848026))) (node (node (lf 13892968591) (lf 66524279136297) (lf 68725987057749) (lf 3211577)) (node (lf 120407060603027) (lf 118211393151111) (lf 128108608643271) (lf 3482023)) (node (lf 819750800968704134) (lf 114363102478534) (lf 62129722695761) (lf 1425454)) (node (lf 96768768688270) (lf 14832804051) (lf 68727329235005) (lf 96768768688270))))) (node (node (node (node (lf 1204363) (lf 62125695688745) (lf 14564368533) (lf 1711436585126035516)) (node (lf 44532435656719) (lf 101717107875993) (lf 123709890978005) (lf 3522875)) (node (lf 14698111123) (lf 1035945575462789254) (lf 127558852821158) (lf 3424627)) (node (lf 3825541159) (lf 1712209) (lf 1657386792527724592) (lf 123157516910646))) (node (node (lf 1812062219) (lf 11289920815357093109778) (lf 53332287348809) (lf 138555110064352)) (node (lf 1466515) (lf 11584834534455803985946) (lf 9298167940976811344076) (lf 3359063)) (node (lf 6936696433977169445004) (lf 1663051) (lf 132506789404841) (lf 3506557)) (node (lf 58827831877675) (lf 114912858316945) (lf 1666395090623021106) (lf 1835104))) (node (node (lf 86321394720907) (lf 4094107701) (lf 136903762026649) (lf 3522841)) (node (lf 14429905049) (lf 68723570810909) (lf 12986944728738600517712) (lf 3473761)) (node (lf 10805813393) (lf 1053962173398221003) (lf 129207851638955) (lf 126453501706256)) (node (lf 4094009387) (lf 50033618231379) (lf 68727597867061) (lf 123159664394326))) (node (node (lf 96216999387271) (lf 11437260579666835947558) (lf 120960977617050) (lf 3440943)) (node (lf 32437539397651) (lf 1630279) (lf 15705358563) (lf 3441003)) (node (lf 56628540137479) (lf 14027432077) (lf 13429788193594314162220) (lf 138548666662936)) (node (lf 26941189316623) (lf 1089988771796639890) (lf 1693419988130267224) (lf 138553498501216)))) (node (node (node (lf 11208302727) (lf 132503030849709) (lf 1761367) (lf 16980484317)) (node (lf 114910844690577) (lf 136901614182553) (lf 139103053766869) (lf 3195205)) (node (lf 120409073868947) (lf 7047094345) (lf 1908841) (lf 3309941)) (node (lf 11879653543) (lf 53331750412361) (lf 16175145169) (lf 1523770))) (node (node (lf 5033385995) (lf 102816485367955) (lf 66526963769429) (lf 3227907)) (node (lf 14161436819) (lf 102816351084699) (lf 9298154428528259072156) (lf 3490135)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 132506789159081) (lf 3441023)) (node (lf 102816082665643) (lf 132506252353743) (lf 134156727894226) (lf 1982578))) (node (node (lf 918828892453707914) (lf 12416622771) (lf 9150593986187708924056) (lf 3244321)) (node (lf 1499271) (lf 139100906021037) (lf 15101305049) (lf 3260771)) (node (lf 15100813457) (lf 5436448843) (lf 129207784521898) (lf 85772107743256)) (node (lf 90673421238059478307651596) (lf 63227757748243) (lf 136905641320661) (lf 136353804124246))) (node (node (lf 113811198713999) (lf 12416639155) (lf 1810525) (lf 3277107)) (node (lf 50031738707987) (lf 56630151012359) (lf 57731273482311) (lf 3244397)) (node (lf 127005338443943) (lf 43435743043599) (lf 139104127639757) (lf 117658213859356)) (node (lf 11142112670088899641358) (lf 6241820755) (lf 16712114393) (lf 131957099724906)))) (node (node (node (lf 13355835527) (lf 132503030800529) (lf 1540282755513507910) (lf 778303)) (node (lf 7674638256168252850312) (lf 1116994424494424216) (lf 139103053766813) (lf 3342661)) (node (lf 33537319477275) (lf 15638012103) (lf 66527500754985) (lf 3424633)) (node (lf 12416589993) (lf 62127843434513) (lf 1085497268139327664) (lf 126456320278586))) (node (node (lf 13624254603) (lf 133603213631667) (lf 66526963769369) (lf 3350935)) (node (lf 117108525703317) (lf 103366643761306) (lf 6510338127) (lf 3440987)) (node (lf 10738679950) (lf 129206509478091) (lf 59930565173323) (lf 83572547584016)) (node (lf 129205167038635) (lf 132505178579089) (lf 1099011914909499570) (lf 119860592590926))) (node (node (lf 43433863553039) (lf 12685090997) (lf 12765570287955625001034) (lf 3227941)) (node (lf 963870386017157254) (lf 4228341815) (lf 15101206689) (lf 3424615)) (node (lf 1482921) (lf 7315529805) (lf 62129722712109) (lf 113259898847256)) (node (lf 15906218155) (lf 133605361361107) (lf 134706483601589) (lf 128657491050586))) (node (node (lf 11745222791) (lf 1515577) (lf 53332555816989) (lf 3473719)) (node (lf 12550643867) (lf 113812943986823) (lf 1612345848116297766) (lf 3375473)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 1135037413930401964) (lf 131951865233436)) (node (lf 96218744414351) (lf 7852499029) (lf 2072701) (lf 138554572243056)))) (node (node (node (lf 13745036271623) (lf 63225878454323) (lf 14430134471) (lf 2072801)) (node (lf 5570453523) (lf 33539064422427) (lf 123709890863261) (lf 3408207)) (node (lf 121506840682651) (lf 15638143177) (lf 13282196222757367775272) (lf 3375485)) (node (lf 15637749897) (lf 53331750363153) (lf 63228563054643) (lf 138550948364346))) (node (node (lf 11476885643) (lf 1089971177462849682) (lf 136904298930391) (lf 3514795)) (node (lf 12282175635) (lf 68723570860085) (lf 1843297) (lf 3318163)) (node (lf 53328528777233) (lf 129207314800843) (lf 1630362445917470762) (lf 1179664)) (node (lf 129205167022219) (lf 132506252353681) (lf 66528306159701) (lf 131955220676686))) (node (node (lf 9731956875) (lf 16443220149) (lf 121510733439179) (lf 3211559)) (node (lf 10330573028833030774792) (lf 1679561) (lf 194620672491619) (lf 3309929)) (node (lf 30239724216359) (lf 15906480331) (lf 68727060930605) (lf 126454038577176)) (node (lf 12684992653) (lf 120410953375891) (lf 1135043461982617780) (lf 126458870415456))) (node (node (lf 7600842263877932630150) (lf 66524279136281) (lf 68725987057741) (lf 3277113)) (node (lf 102814874558603) (lf 127007486173319) (lf 128108608643239) (lf 3506545)) (node (lf 1035923583082487942) (lf 936862535504150670) (lf 62129722695729) (lf 1490998)) (node (lf 96768768655502) (lf 16443416787) (lf 68726792364093) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff639f82090ef9 0x1ffe1c984b706e1 0xe02400c31b05c9 0x1082401c3850626) (w 0x1cac36a480585ce 0x202638c8666900f 0x1d8a405c4370ebd 0x20363fa87e3086e)) (q (w 0xe02407c0a50569 0x1f7a408c06f074e 0x1c5a405c7eb1016 0x1c6437c48138e32) (w 0x205e2c488158e2e 0x34440cc0cb0011 0x207627285049037 0x1b1240fc72b0cc5))) (q (q (w 0x208e38b88218e32 0x1862412c5110bcd 0x20a631f88278e66 0x20ae32187290c31) (w 0x1cac38a482d8e2a 0x20c639586c0905f 0x1864360872b0e51 0x1a0241ac4cd1067)) (q (w 0x1afc32d46818e56 0x20de16e81530d2a 0x1b6241cc82d0bd5 0x20f627d883b8c7a) (w 0x209241fc1050011 0x1c542f44841905a 0x20bc33848438c86 0x211619f8462905f)))) (q (q (q (w 0x113a423c1950a65 0xf74231444f818a 0x212e00983829093 0x2136009803d0011) (w 0x213e1c1835b1001 0x1ca4428c72b0ded 0x144430c858910a7 0xe9c1d682e490ab)) (q (w 0x2166083846690af 0x216e1a0810b08d1 0x159434887130ddd 0x6ec100456585ba) (w 0x217e0b281ea90bb 0x1bda40bc8171049 0x8dc159481f903e 0x1f6423b877690c3))) (q (q (w 0x1864320873490c7 0x219e052813690cb 0x1332434c0c10ea9 0x1df2435c3a10282) (w 0x3143aa486d85b2 0x21c621b87a310df 0x213c1c248738852 0x142c0ce8274909f)) (q (w 0x6ac0f6487582e2 0x21e60bc850a90ef 0x14c243dc23b0011 0x177a280c3170a02) (w 0xafc301425b84b6 0x146c2c2487d8b8e 0x3c011451b840e 0x1b5642886d4801f))))) (q (q (q (q (w 0x1eca428c24f0479 0x21fe3d287a70916 0x148c440c1770a0d 0x1eb43be877f0f52) (w 0xb443c748838f62 0x1c8c36148858f66 0xb4415a48878e42 0x222e03e81369113)) (q (w 0x1c7a446c0710011 0x1b2c364488f8c86 0x1a8e37e86a29123 0x19ac352c6cb0d49) (w 0x224e31d86748cd7 0x1b0444ac72b0d65 0x18fe31f8684912f 0x1aea342c7230d05))) (q (q (w 0x3fc004463f8c7e 0x225438f489981f6 0x227607a80089137 0xdf244fc3a905c9) (w 0x122444f48a185f6 0x1cbe3978618913f 0xb92432c8650cf5 0x1e82451c49d0932)) (q (w 0x18f433448a58682 0x22a60398008914f 0x22ae3d384b50f45 0x1e84456c3a305c9) (w 0x22c60858008915f 0x12f43e288b3820e 0x1cac33847c58976 0x22de38c86aa916b)))) (q (q (q (w 0x1c5445cc72b0d4d 0x162432087009177 0x19a437e87308e03 0x190433646698c32) (w 0x1a8645b86a0917b 0x1e32249c49305c9 0x22fe3c387830852 0x1c82460c8b90d81)) (q (w 0x42c3d248c38e46 0xf1405684590012 0x19f438e8654918b 0x121c172467d82a6) (w 0x23260398136918f 0x1f40fe48cb8212 0x233e0848008919b 0x196411386310cdd))) (q (q (w 0x18c634682dc844f 0x18de0a986370cb9 0x11a232ec6a7082d 0x1c409b466f8682) (w 0x424468c77d0d4f 0x1e3c3bf800905b6 0x2f400448d3817a 0xad401f82b291ab)) (q (w 0x23660dc800891af 0x1e8246dc109107d 0xb6c3be48dd9152 0x1e843bf807d11bf) (w 0x238e0dd854c91c3 0x9b415286850ce5 0x239e01f800891cb 0x223609b80cb1119)))))) (q (q (q (q (q (w 0x22474c4e50a95 0x1cac34e48eb820e 0x1ad2476c6c10d3b 0x23be35486b58e46) (w 0x13942dc48f188b2 0x5bc293850a91e7 0x23de41d86ac91eb 0x19d247cc41709f2)) (q (w 0x9ac0f788099012 0x23f61a0846291f7 0x80247fc1770a15 0xc1c021890182ee) (w 0x240e03a83830702 0x1eb2482c1b90401 0x188c31287b10a22 0x1e941e587ae920f))) (q (q (w 0x242e28884f89213 0x1e8c08384b90f49 0x1f823e2c7c511ba 0x6e40fe490d89ba) (w 0x1cce3658732921f 0x1f4a37dc63d0df5 0x24463b987e708f6 0x244e0e981e10a99)) (q (w 0xf0a48ac3650af1 0x1b8a48bc2e105c6 0x246e38a89198e56 0x160c40ac8150bd9) (w 0x247e17f8382923b 0x248616281ab054d 0xa4e14a81570525 0xd3214ac7190e0d)))) (q (q (q (w 0x564148470786b6 0xd741a5492382aa 0x22492c46708da 0x5943ea492780f2) (w 0x246438f47858f0a 0x19ca495c53d1253 0x1c0a496c7050e46 0xb142d18605111e)) (q (w 0x1c542f64703844a 0x181431d8724911f 0x144448e47258e2e 0x95c15a491d8aa6) (w 0x2024133492f849e 0x185c11281ab03e2 0xae40e981c29013 0x1c6c3144931856a))) (q (q (w 0x54c00086531267 0x6960d281ad126b 0x1c120d6c4370bd5 0x24b413447058e46) (w 0x7c2496c6170b46 0x18a400049378356 0xc4c18346298c56 0x24e606480088c57)) (q (w 0x1b8c2a0493b819e 0x6c1c146e38c86 0x24fe2de85a4927b 0x20be135882f0bd9) (w 0x18ae1c2862b0701 0x19924a0c1d10389 0x43423349438e46 0x251e1d582e4928b))))) (q (q (q (q (w 0x1812320c6410d0d 0x9fc0d646878b7a 0x25260b284fa835b 0x153a340c6810e3d) (w 0xe124a5c03f0082 0xf42a7494d867e 0x1444447494f8076 0xe841048588911f)) (q (w 0x254e28885ec92a3 0x70240ac8150b11 0x123c2494955856a 0x11b2249c463091f) (w 0x59440449579166 0x256608784669013 0x7f24adc6fd0dd1 0x7f24aec1d303b2))) (q (q (w 0x25860c0895f831e 0x1b924b1c1ab0a81 0xeac1c149658e46 0x25a606088d492cf) (w 0xa8a4b5c4dd0a85 0x207c0f6496d8c82 0x7b44a186e4903f 0x249a4a1c6170a86)) (q (w 0x1c6c34c492780e6 0x227e243889e8d33 0x9aa4b7c07d0ef9 0x154c303497182ba) (w 0x11a405688b092e7 0x25542a7497588c6 0x55c05784e905aa 0x5fc23683e302aa)))) (q (q (q (w 0x1f403987c511ba 0xb941d482f50702 0x123424384890916 0xcfc455801d12ea) (w 0x12e43d284bd0f42 0x231c4ba49558f46 0xdf403c83a90746 0x22ac19f8955070a)) (q (w 0x12e43d284bd0f42 0x2a423648c78f46 0xea41bf87c511ba 0x25d4243848905ca) (w 0x1e9425e87a11156 0x1f1600c87a30972 0x23724aac5df0b61 0x122417288030152))) (q (q (w 0x22cc234846d090e 0x1e8445587c5003a 0x1e8c25c87a5097a 0x136c28287a88f8b) (w 0x161429e850f120e 0x190c31c86f70dca 0x1ff40f786630cca 0x1f4036896f06f6)) (q (w 0x12f43d0861700a6 0x1eb42a983270f46 0x22ac30f87b30c4a 0x198e05488588c73) (w 0x22cc004813709aa 0x22ac0ae86390032 0x1f141a088c70f56 0x12e43d284bd0f42))))))) (q (q (q (q (q (q (w 0x9fc3d846e58f46 0x231e06986e48f8b 0x161a4bbc3dd08d9 0x1c6436b49798aa6) (w 0x1c6617d83848daf 0x22be3d083a9115d 0x1daa4bdc48905c9 0xfc09b497d858a)) (q (w 0x135c4c0c1fd12ff 0xbec0c18181031e 0x32c40d88dd0842 0x231c1b688af0872) (w 0x255a4c1c0190dca 0x12cc4abc7a50032 0xe024c1c9830f4e 0x261e0c1898580fa))) (q (q (w 0x1b944c188a1118e 0x5400e837e9313 0x260e4c189891317 0x255a4c4c4dd1079) (w 0x255e4c187a10976 0x23763d0807911b9 0x23744c1c41f0709 0x1e9425d87a1131b)) (q (w 0x255c37283d107aa 0x22844c5898687ab 0x231c37287a1115e 0x1354446498787aa) (w 0x15c47d488d9166 0x1eb439f827f0ffa 0xee41dd87550f62 0x177419280c50bea)))) (q (q (q (w 0x55c0c881950326 0x1df40c1817d05f2 0x122c172843d111a 0x57430b89750912) (w 0xf741ea88c70efe 0x255c4c384bb0f4a 0x2632192c0190dca 0x12dc3d287a107be)) (q (w 0x255c19287a70966 0x10c40d43258dca 0x63c19286e503fa 0x1b9417d81830302) (w 0x60a1dcc01d118e 0x121c233418392c2 0xcf40c182f905ca 0x22cc20f881b0086))) (q (q (w 0x12dc25d87a70f4a 0x231c37283b90f42 0x119a1dcc01d064a 0xf440d43d586ba) (w 0xee619286e50772 0x1b92244c0cb0dc9 0x1224004488d9036 0x210a244c325007a)) (q (w 0x9ac3d986710b7a 0x14a43d8827f0c3e 0x185c0c185050a1e 0x3143aa877f02ba) (w 0x10841ee84eb0f5e 0xee446384890086 0x1b9425b87a7087a 0xc9425d87a5068a))))) (q (q (q (q (w 0x12cc3d34843911a 0xe0c1a083a90f4a 0xee419288430f42 0x1e92421c88d0912) (w 0x23ee25984b7114a 0x14ca4abc1590431 0x13ac28281950c46 0x10e40c1842107a6)) (q (w 0xe0c1a188af075e 0xee446386e506da 0x1e9c42180430912 0x60e192888d11f6) (w 0xb941e884390841 0x1b9425d87a5067a 0x23ec3d388430772 0x1e82192c325111a))) (q (q (w 0x16120c1c3250306 0xc960f584f70a72 0x1df20c1c0190305 0x10f417243b98402) (w 0x55414b43d18872 0x14e60d5878e8913 0xe1445783d911b9 0xb92372c7a106fa)) (q (w 0xec004484387fa 0x231e243897a911b 0x16f44b0c6230f61 0x261e15a878e92f7) (w 0x260a4c5c42d0bd5 0x1e8440d88fb00e6 0x42c23687a7096e 0x23ee3d3881b11f6)))) (q (q (q (w 0x260e3c7821b0571 0x1eaa381c703125a 0x153c4c6c7a909ba 0x16f438184db0a1a) (w 0xec31187b104fe 0x4da381c7af0306 0xf74381898f89aa 0x21fc237841f08be)) (q (w 0x12343b584bf08a2 0x42c069877f11f6 0x1c0e06287551036 0x42c236803d131d) (w 0x1c0e47d881b0e06 0x118c23380411035 0x119a4c8c70307ba 0x10423149938e06))) (q (q (w 0x264e381881b1326 0x260a4cac4d7026d 0x15c26e892d1012 0x1df43d4827f0b7a) (w 0x80428687b10f66 0x53c39f86230c3e 0x3143bf8755026e 0x1e843d584eb01a6)) (q (w 0xd04021803d068a 0x23ec0c1810b08d2 0x107c4c887af0e06 0x1bda381c81b1326) (w 0x16141358809916a 0x1ff42a9890702ca 0x8043d587a90efa 0x10c1a182fb04fe)))))) (q (q (q (q (q (w 0xe0c3d887ad0f66 0x188c312861f0702 0x60c30b84d9029e 0x206c25987a70f42) (w 0x1dfc06584bb11ba 0x22d6062875501a6 0x23ee4c780410701 0x1bdc33386d90649)) (q (w 0x19dc321863b0c7a 0x144413586710cea 0xc960b2861704fe 0x1e9c3d088fb1169) (w 0x12ec46e881b0966 0x18f638187a50196 0x10741e8833906fd 0x12cc3d387a10c7a))) (q (q (w 0x32c25d88dd1036 0x265231ec7030f4a 0x237440d83850082 0x12ec3d0863d0196) (w 0x1c0c3d284b30f4e 0x162436a84f88ccf 0x19d631187a68ce3 0x82419246778966)) (q (w 0x1c5c2dd85e8864b 0x52405c863b081a 0x4dc0ab86f909a6 0x80c01f82190b12) (w 0x1df40ff82010362 0x1ec413f8511064a 0x1d5446e81830cee 0xec439f88af070e)))) (q (q (q (w 0x12ec3d083af0f5a 0x80205cc4b30f4e 0x241c3384325837a 0xc943be87fd02ca) (w 0xbec3d480b90f56 0x1eb433382e7083e 0x22bc1d883af0872 0x23743bf863d070e)) (q (w 0x34c40d80cb018a 0x12ec25987a10f4e 0x2e60c187030f4a 0x14f4206c91b0bd9) (w 0x143428584db0a1e 0x9fc2a9891d0f52 0x187c3d887b3085a 0xe1c1d787ad0c46))) (q (q (w 0xc9c45581830706 0x25a43aa833f0f56 0x1e841a0893b0efe 0x22cc00d8135097a) (w 0x2e43d184b90f4a 0x18f649586068c77 0x692333c95b0a81 0x136c31e8943058e)) (q (w 0x1ff404c87a90a1a 0x57c0b181650aa6 0x1f44b7806d109a 0x18e43d6805306f6) (w 0x12343b58625131e 0x18ec233846f10fe 0xc9c25a88ab0306 0x24ec3bf833f0f56))))) (q (q (q (q (w 0x1e9425e87a10682 0x26605c87a30972 0x18ec45589950705 0x2a406b801b11ba) (w 0xd0449d89690132 0x12e43d284bd0f42 0x1eca04cc0b90f46 0x6c37241838c3e)) (q (w 0x2643d2897508c6 0x22ac3d184bd0972 0x6c1bf41a58172 0x263a163c8b3026a) (w 0xb1c23680a911ba 0x22ac0d28487115e 0x12e43d284bd0f42 0x26604c80b90f46))) (q (q (w 0x161a05cc3a91159 0x1f41c241a5903e 0x18e6380866c858f 0x18ee321871f0c0d) (w 0xb7400089330d19 0x2c4010801f0c7b 0x4ec06e80df0166 0x8612f85de803f)) (q (w 0x17c09b40b18c26 0x190e11b82b88167 0x19b602f814f026d 0x19c6309825f05a9) (w 0x12b233bc3150605 0x1332255c4ab05c6 0x1b2c37f44ad8742 0x1b6620485ae8dab)))) (q (q (q (w 0x54a372c3d708ce 0xf542364227844e 0x1be611b85b887ab 0x132237fc5bd1071) (w 0x1ad439647019066 0x1c5e30c84570e07 0x142a40fc4b308ea 0x16ba426c31d0626)) (q (w 0x1041a548ab89ca 0x176a456c46708c6 0xad22d5c2550b56 0xa842d345db821a) (w 0x18ec35942a18a86 0x151c15c463b88ae 0x131a359c10d08da 0x22d61c9837311da))) (q (q (w 0x8a47dc5530a79 0x1332008c0110632 0x18f218cc4171182 0x1ae21e3c3cd078e) (w 0x150c22b86e90dfa 0x6c40ad43cd865a 0x97c15946e98012 0x51c433491b84aa)) (q (w 0x24ae23a845a923b 0xb52496c95f0401 0xe41c049338c3e 0x1cb430c49438082) (w 0x20a641486ba92bf 0xcdc2b7c56f0a91 0x1b5636a86c892eb 0x160a4c1c2370b61)))))))) (q (q (q (q (q (q (q (w 0x4da4c8c513073a 0x2194134499381f2 0x18624cac21b10cb 0x208426447318e62) (w 0x6fc32146ab8d56 0x5c429385069043 0x26661c784cc932f 0x1cce30c87330d5d)) (q (w 0x7024cdc4810e01 0x1cac32e499d83ae 0x1cae391895e8cbb 0x2686300899f8e42) (w 0x1cb24d1c4750e01 0xb72390c7210e46 0x20c426346978d2e 0x1b2c35747238e52))) (q (q (w 0x186439086068d5f 0x1ca60df887a8e43 0x1cb611e80070381 0x1cd2418c14d01ad) (w 0x269630c82a90c82 0x4da4d3c3430011 0x1a2c33d49a98272 0x26ae01e81368cf7)) (q (w 0x10824d6c27f10c9 0x5c1be49af8036 0x1c9c30349b18702 0xa92364c6c90d96) (w 0xc142104727858a 0x26c41834305935e 0x640bf49b386fa 0x225c265417f84ea)))) (q (q (q (w 0x26de12485ca936b 0x1a32429c8530c31 0x1a3616e86cd0e36 0x10524dcc51109e9) (w 0x141a362c6c5116e 0x8b42d849bb82e2 0x1a4416e49bd8ba2 0x141c00e83028d23)) (q (w 0x14324e0c505137f 0x211c28649c385fe 0x1cac34148478a0a 0xad2395c2a70d07) (w 0x197436049c584be 0xbb44e3c4b5098e 0x1a5416e49c98726 0x16e412a85de8d2b))) (q (q (w 0x72c2b249cb8b5e 0x208e41185e68acb 0x132a391c7230c31 0x1aea4e6c37311da) (w 0x44423646bb8d96 0x1a0e34182a48d97 0xd224e7c4390609 0x27462a585490086)) (q (w 0x11624e9c8330995 0x1c0c22c49d581ca 0x29c00447038c32 0x276617d842093af) (w 0x3a4edc1090571 0x1024058400f8326 0x64e03883248163 0x2392192c4b31255))))) (q (q (q (q (w 0x12d418c440985ae 0x239625989a28633 0x2462c0991189 0x18d400046338c66) (w 0x18b631680008c6b 0x54a000c62f0001 0x19540a9462f8ca6 0x195632b81528ca7)) (q (w 0x54a32bc65902a5 0x19840e741538cb6 0x196634782dc839f 0x186216ec69305b9) (w 0x1bf40e746198e6a 0x191e3458646839f 0x18b232dc71b0d99 0x1c74329462d8e3a))) (q (q (w 0x196638e86588ca7 0x1952000c7130001 0x1c4c34846558e26 0x1a2e37a86ce8cc3) (w 0xb7232bc6f50cad 0x1afc32842dd8dea 0x18ce35f86328ca3 0x18d2347c6bf0d29)) (q (w 0x65428046358d12 0x16ae1ff85aa8a03 0x22d2344c2d91241 0xc4814691896e) (w 0x1a5607288c48d27 0x1c9a35fc01d0011 0x9bc42846cd81da 0xf9405785b08d9f)))) (q (q (q (w 0x145428b88368deb 0x1bf600980d68a2b 0x24c2389c1d305a9 0x161a38dc007015a) (w 0x22ec20a471d90a6 0xcd44d947278bd6 0x1b661fe86d88e6b 0xffe2d883ff0b71)) (q (w 0xdf4428c03d0699 0x3dc15a48b58706 0x181c44d845a918b 0x240e162847b01da) (w 0xf92490c8530b05 0x136c2dc492b8152 0x28412e80ba9347 0x70a4d9c129025a))) (q (q (w 0xec0e149dd91ae 0x27861e285b293bf 0x116a390c5530e41 0x154c38e49e39052) (w 0x3941e284668e3b 0x279e44d845893cb 0x27a622c88ef0829 0x18ea4f5c99f0c09)) (q (w 0x18124f6c553065a 0x279e16280ed13ce 0x1814366859d08b1 0x27c60eb857893df) (w 0x27d62a489f38a9e 0x1c9a4fbc0150011 0x1c942f5472784fe 0x1b7e34786de8e4b)))))) (q (q (q (q (q (w 0x1bc24fcc7050b41 0x7360e685630d1e 0x222b1c10d08d1 0x26c400446f1814a) (w 0x279a4fdc4611286 0x157441b49e788f6 0xcfc4fa49fd8abe 0x11ec07689ee93eb)) (q (w 0x1c5e196871693df 0x14724ffc3930e45 0x12941724a01831a 0xf1422b4a038946) (w 0x1bce31b86f2940b 0x1082503c5530c01 0x1ffc22b82e7078a 0x108405483e89413))) (q (q (w 0x282e17c850487d3 0x1522506c4e51395 0x26dc2f64a0f89ca 0x174c1e985ae936f) (w 0x26de4db85e69423 0xdc2509c5d50b61 0x17aa50ac35506a2 0x22500c5e71402)) (q (w 0x1af42424a178152 0x1b4426f44858cc2 0x15ac19d85488d7b 0xdc401583329433) (w 0xf7c0044a1b86ea 0x16241ac8564943b 0x10821acc5110b06 0x221c264456585f2)))) (q (q (q (w 0x281a510c605143f 0xd142344a078b7a 0x22512c1111447 0xc5c2834a278026) (w 0x184c15a43178a1a 0x1b142644a298b66 0x283c1ae89d08d8b 0x94411f4a2b89ca)) (q (w 0xae4517c2b7145b 0x28ce10d82689463 0x6fc51ac0ff056d 0x11a405683e6946f) (w 0x28161938a049473 0x104a51dc2ed0825 0x2bc38d4a3d878a 0x28fe2ae85828e37))) (q (q (w 0xbe41f4438b8716 0xd2c2344a4185c2 0x291611b82749487 0x124624a849105c9) (w 0x15242a7836913e1 0x286c34c8630892b 0x147e36f851e93e3 0x120416286c90995)) (q (w 0x141400e817c8d93 0x15ac2a446df8a0e 0x110c21d82e49437 0x15cc01f81c0948f) (w 0x14122b9c5490a9e 0x14a45054a498a52 0x11f421284c69417 0x112422382e49497))))) (q (q (q (q (w 0x100c1b18800888f 0x200651c84628893 0x119a51cc28f02b5 0xcec2b74a4d81fa) (w 0xadc055823e8adf 0xa542d04a4f8566 0xa240ad4a518e5e 0x132444b845a94a7)) (q (w 0x1ccc1e58a3a94ab 0x11e623c863c8e67 0x282231ec3e30b71 0x118a504c69d112a) (w 0x1baa51dc36906be 0xd8c17246eb9122 0x296611b82b494af 0x296e2e882310b65))) (q (q (w 0x5fa37ac6f50b5d 0x13945054a5d846e 0x27be16289ee9417 0x297e0368147026d) (w 0x2112530c2fb0a09 0xcdc1724a6387f6 0xb9c26e84f494cb 0xbf617e884a94cf)) (q (w 0xcc631886990661 0x161a34cc42b0829 0x1244234484b8daa 0xb8417983e894d3) (w 0x29ae01d838087d3 0x298a536c3430a9e 0xbd41be4a638806 0x286e19b8a1a94df)))) (q (q (q (w 0x211423480ad13f5 0xb8425449fb867e 0x145c0b084f694e3 0x145e00a817c82c3) (w 0x29ce347870f0b91 0x29ca53ac50f0a15 0xe02125c24b07ea 0x173c2d74a778686)) (q (w 0x181c125860094f3 0xf8c087846c8497 0x29f619b837c94f7 0xe0a1d2c3a5128d) (w 0x214617d88a110a2 0x251e1c28041026d 0x210a53fc23b0571 0xb9c20b484386ba))) (q (q (w 0x20b641685ec9503 0x1332541c68f0e1d 0xbfc1c24a858852 0x5ec17f850a950f) (w 0x2a2e05489d89513 0x2a36282831f108d 0x1c2a411c8230999 0x1b41c1470b8d5e)) (q (w 0x2922548c2e7151f 0xd941724a9385ea 0x12b436a8588952b 0xf2c20a4a978742) (w 0x2a6e1e584129533 0xad254ec5110b11 0xf2c3934a9f90f6 0x20ac44747278b7a))))))) (q (q (q (q (q (q (w 0x115c4778418911f 0x2a8631f82a691df 0x12b24fcc9f90d51 0x2882425c3a11096) (w 0x144440b4aa38902 0x1c962de8724902f 0x171e2e385c513f9 0x11621b0c3610099)) (q (w 0x139442349fd81da 0x177c0ac8578954b 0x6450b46098c12 0x7fc0bc84e6954f) (w 0x227409b4aa98376 0x15342c681fc913b 0x2ab60de854c9557 0x1d42557c1b9056d))) (q (q (w 0x6ec15c4ab1818a 0x2ad621b88e49567 0x1e3445f84371561 0x13942a748bf897e) (w 0xe141d3834c9563 0x2ae61628606956f 0x1c0255dc1bf0571 0x1d41c04abd886e)) (q (w 0xb34164815a957f 0x127c24d82e49583 0x204619b88109587 0xae2562c10d08d9) (w 0x2b2615b8ac784a2 0x2b2e20283fb0b5d 0x2b2a566c1bb056d 0x83c0fe4acf89ca)))) (q (q (q (w 0x2b4e03a838495a3 0x2b5649681810401 0x23c654d83cb11e1 0x80256bc01d0401) (w 0x118a56cc1ff1282 0x141a56dc469015a 0x52409b4add82de 0x1f41c14adf81ee)) (q (w 0x24ae1fd892a95c3 0x225e264889708ad 0x153c2a5835f0691 0x26de54189b695c7) (w 0x42541c23b0569 0x2b9604880950332 0x27ce50784e513e5 0x2b9e11885d10b61))) (q (q (w 0xaca574c16f03f5 0x132575c2b70156 0x136094812b03be 0xb92344c0ed0d11) (w 0xeac1be4aed85ea 0x2bc6553842095df 0x1434287815d105d 0x29c513482f8a0a)) (q (w 0x2bd645e81ec95e7 0xb5231cc63903dd 0x2be60ec8af784a2 0x2bee10082730571) (w 0x11b423483fd14ad 0x95411e43138626 0xe0a52bc5b90b5e 0x2b62383c2c70e0e))))) (q (q (q (q (w 0x54257ec201007e 0x156c3014aff8126 0x2c0e1ee85b89603 0xf742d782550b71) (w 0x71e0e38934960b 0xf74582823d0b71 0x2c260dc8a30960f 0x2b52028c12300a1)) (q (w 0xe0c1c082fb0086 0x251e03989469617 0x1414286819502f9 0x2c3e26d8542961b) (w 0x15e2588c3690961 0x26742a44b1386d2 0x20643ac499d8a9e 0x2c5e17d850c962b))) (q (q (w 0xc4e1c283130701 0x150a58cc10b026d 0xbec5864b1b92b6 0x2c7e11285a4963b) (w 0x2c8619385510a99 0xf0a591c3410011 0x1c142d24b2586c6 0x2c9e45e81ea8b4b)) (q (w 0x112594c22504cd 0x78c0224b2b8246 0x7842bc41e383ae 0x5400b850c965b) (w 0x2cc600d850c965f 0x1b2c1f383fd08d1 0xc00380d69667 0x9d406789d6966b)))) (q (q (q (w 0x2ce61fe83e6966f 0x16ca59dc1650fbd 0xbdc4b34b3d8152 0xeae1d5830692cf) (w 0xb5c10e82bf0545 0x2cfe0608008843b 0x5a25a0c079123d 0x4da0b4c62d0cbe)) (q (w 0xd7c2a7465f81ea 0xbb41ba4b438a96 0x2d1e1cb8588968b 0x1dfa334c66903e1) (w 0x23943d248df91be 0x2cee59d87869693 0x152a5a5c4810991 0xe4c3d0456d8ada))) (q (q (w 0x43415b4b4d8b06 0x152c59682b6969f 0xc742fa4b2d9686 0x25b430c431b8636) (w 0x13e40f4882a92db 0xbb434e880706ea 0x11dc4da845a96a3 0x43415c49b58c2e)) (q (w 0x7ec01c89f696a7 0x42415b49f783fa 0xadc57589f696ab 0x2d6632d84e296af) (w 0x96a5adc1af02b5 0x2212dc5b107fe 0x3044694b5d80ee 0x248c16b82d5028a)))))) (q (q (q (q (q (w 0x95c2fb80c30efe 0x7f403888d491a7 0x56c0e981d90182 0x234c145828f11be) (w 0x42459f428b84ae 0xb5c3c78aeb056e 0x6e44b4428f8efe 0x1e3c46f828b051e)) (q (w 0x26d2145c77f05ae 0x2d72147c32d072a 0x6c45ae48d380e2 0x248e10781fb03fe) (w 0x261a145c0c30515 0xa4416b824f04ae 0xcb44e649878efe 0x1e3a4dac617072a))) (q (q (w 0xc5c18149cd90da 0x2d7e46988de95d7 0x13942864b61817a 0x1ea417687a296c7) (w 0x2d9e272850696cb 0x7ea5b4c2570565 0x2dae0ad81970322 0x1eba5b6c2e70a19)) (q (w 0x2dc61e28b6f8b72 0x2d6a5b9c0c111b5 0x2dd610081ff032e 0x261a5bbc2cf149d) (w 0x261e0ab828d16e6 0x2dd40c8861b0521 0xa461fe83e48323 0x237c5b089870321)))) (q (q (q (w 0x30c3bf82d70f1e 0x1dfa0c8c28b0f66 0x6cc56c428b8186 0x15c42a549878402) (w 0xada5bcc1b316e7 0x2da25bdc1af12ba 0xe843df424f849e 0x11dc3bd4b69872a)) (q (w 0xa3c3c9477b88ea 0x1e643c8873d0ed2 0x394084810b051f 0x414083828e96fb) (w 0xa3e5be800901ca 0x240a5bec8db0f29 0x10dc3ad4903865a 0xb5c3bf4b7f8fb6))) (q (q (w 0x1da25c1c78f1703 0xdca5c2c79508ee 0x1b4c2704b878d3a 0xdc25c5c6371713) (w 0x34446d4b8d865a 0x206a5c8c137171f 0x11d44da4b938372 0x2e425cac7a50f66)) (q (w 0x1f725c8c0cb11a6 0x1dc63bd87710902 0x42409b803b056d 0x10b430b8726972f) (w 0x27a630b89e88e4f 0x2bce09b8af30569 0x1c92355c6ab1531 0x1b12392c27f085a))))) (q (q (q (q (w 0x2e5c5794b998c2e 0x2e5e01e897695e7 0x2f40048109026d 0x4fc4da4b6196c2) (w 0x21a45b08754936b 0x2d86469813690d3 0x2e7607b8b9b91be 0x2582571c1bb15c5)) (q (w 0x2dc25cfc869085a 0x27a630b89e91532 0x27a42158b9f0f4d 0x256c45b854309b6) (w 0x185c22d86b90d6e 0xabc0d080e510d2 0x1ade19688df0402 0x1ecc4f4c61f0f4d))) (q (q (w 0x1adc23d847716e3 0x6c00c87070f42 0x4343d285350212 0x1ade46f8b910f46) (w 0x1eac5c8c01910b9 0x234c3b580090d6e 0x2e6c0848b9d11be 0x2e6e0dd854e8d6f)) (q (w 0x1e925cec5bb13c1 0x41409b4b9f88ea 0x5045ca4ba18d6e 0x188c2264b958f4e) (w 0xb8c1b384d9089b 0x4a402687a705be 0x2e7e003846f173e 0x136416f82e30899)))) (q (q (q (w 0x16cc3d7444d809a 0x2c43d187251747 0xaec3bf86230f62 0x113606c844d0e4b) (w 0x1c9409483670099 0x24945cf8b95089a 0x6ec3d580a90142 0x21a406c82b50572)) (q (w 0x1adc0658105000e 0x1cfc470807d00a6 0x17dc46f8ba100d6 0xd9c44487b286cf) (w 0x1e9a1b3c6b7020a 0x1dac23b844d9266 0x21a605489248e4b 0x26d42264889800e))) (q (q (w 0x1eac44487a50e4a 0xae416782cb0376 0x14c35b8105056a 0x1ac39f88e100fa) (w 0xd9c3b588df1742 0xb7c17084ae889b 0x166c2db87ae8e4b 0x150c30285b789b6)) (q (w 0x1ad44b288c308ae 0x18943d64b958c2e 0x2e5434f8373072e 0xcb423d89b50f4e) (w 0xb543d2825f0152 0x6ec0d787ab1112 0xad415c82bb0342 0x14c35b81050c2e))))))))) (q (q (q (q (q (q (q (q (w 0x1ac39f88e100fa 0xd9c3b588df1742 0x1adc053844d0f66 0x11363b8891086cf) (w 0x2cbc34fc17903fd 0x238603381f88d6f 0xb920b6c21102da 0x7fa488c3b50776)) (q (w 0x15b24dac0130032 0x4042344b958366 0x10c2a44b9f868a 0xe4c2654ba18a96) (w 0x7fc01d81c4974b 0x2ea62888584974f 0x1a8620986a106e1 0xb925d5c32d08b5))) (q (q (w 0x40c2334bad877a 0x24862a989208207 0x20725d7c1ab0a7d 0x141a18ac31f062a) (w 0x14cc36f431f8a56 0x2ece0aa81b31763 0x5bc283819b03fd 0xc0c00283e4976b)) (q (w 0x2ee633581ee976f 0x2eee2b5852505c9 0x13a5dec33f0701 0x20f43984bbf806a) (w 0xf2c477483d89ba 0xb6407689e29783 0x1e34216875085b3 0x278e18e85328ea3)))) (q (q (q (w 0x2f0e214842d0eb9 0x2f0c3b2842b0fc9 0x1f1c21b87589787 0x2f161f285b88eb3) (w 0xf0617082e30781 0x1f3a5e3c2c70f41 0x1ed23accbc30eb2 0x1d823dac7570856)) (q (w 0x7ea3b0c7e10856 0x29c12047cf8076 0x34c3d1424184ea 0x1d543d3842b1793) (w 0x1ec42168bc89797 0x2e045e586230eaa 0x2c2a145c2d70516 0x1f3c0ff42d780ea))) (q (q (w 0x2a6438585a68f9f 0x6540ff470b8796 0xd344014b0b8336 0x1c44874bcb85be) (w 0x2f3611782b4921f 0x10625e7c2ed0631 0x13741e584fb11ee 0x6e44eb48f78c2e)) (q (w 0x11325e8c2b5056e 0x147a5e9c46f08ce 0xb8c22542e985d2 0x106c495444b85be) (w 0xd8601b83608a3f 0x292a495c4b91531 0x12ec3994a4b896a 0xb5e00182d68e67))))) (q (q (q (q (w 0xba2444c1071111 0x12ec1e642e985da 0x1cd616f8734879b 0x1a82477c4b911dd) (w 0x12d434c46a1897a 0x2a6625c8a9a8d33 0x2e921f4c44307d1 0x1c5844443896e)) (q (w 0x27fe25b89fe9537 0x23c238bc4bb0e2d 0x1f438348f18972 0x2e9625c8bc09613) (w 0xdd25a8c4bd16a1 0x12d4176839500ae 0x25561ff89549783 0x26fa5eac46f08cd))) (q (q (w 0x13da4dfc81d09ca 0xe543a64bd789ba 0xe543b64bd98f86 0x75c0e24bdb8e72) (w 0x7f42a2804317bb 0x2f725efc07d130a 0x3a5eec1fb0f9e 0x24c04a82df0296)) (q (w 0x75c0e280350aee 0x3e5ee806b03fa 0x2f763d083950e7d 0x3e1c38bdf001e) (w 0xb7c0ea8147177d 0x14c419180970126 0xe5439f806b03fa 0x5ac2808ae10f42)))) (q (q (q (w 0x2f72049c38702ee 0x24c0ff807d00d6 0x18843d3800f0b2e 0xe1c5c0861d0c4a) (w 0x22007c299139a 0x7fc0fe8175037a 0x25e064809391a6 0x2e0414c89cd001e)) (q (w 0x7560648b80801f 0x1894280c3190f4d 0xa2c17681370272 0x1e8c0bb87a9001e) (w 0x5d4004803f01a6 0x234c5c081fd03fe 0x3e14c89cd03aa 0xeae4c283ab058d))) (q (q (w 0x34c1d5800f0f41 0x5dc0ba80090086 0x75446981ff03fa 0x3e5c08299139a) (w 0x7563e182ed0fd9 0x25ca298c6171545 0x16e2551c6c31186 0x3244694bbf815a)) (q (w 0x139a5efc1ff17bb 0x2f7c0bb85b1012e 0x2f860d88008812f 0x1ba611682390dd1) (w 0x17440ad80c917c1 0x5d40fe86e9012e 0x27345ee8bdf02d6 0x2e0204bcb810532)))))) (q (q (q (q (q (w 0x2f8614c89cd17ba 0x2f8e3d985530a7d 0xc64004813912fd 0x1e8c5c0828b0192) (w 0x1ab44c487aa92ff 0xbb406484170126 0x25c3d7828b0c2e 0x7fc0bb87a902ba)) (q (w 0xa644e68b8117c2 0xc1a049cb811792 0x262658480979796 0x34c00480430c55) (w 0x7f404987a10192 0x2f840ff817502ee 0x24e14c89cd1702 0x41c5f0c0cf0011))) (q (q (w 0x4f43b54be58216 0x2fa601f89f697cf 0x2f1a47cc61711f1 0x144447c82e705da) (w 0x5740bb80430f52 0x234c00481ff03fa 0x33c06980c90f46 0xa644e68b810516)) (q (w 0x24c00787ad0f62 0x141c18b8532801f 0x143c17388fe8127 0x2fae1c98bce978f) (w 0xc1a4c0c0711301 0x10c1c2880301a6 0x2fbe2d684e897db 0x152c2a480430381)))) (q (q (q (w 0xbae17583c697e3 0xf1e09b804117c1 0x2fce59b81750011 0x1e94076847714a9) (w 0x51c3b58bf30682 0x185c06483c70272 0x1e840358b810516 0x80252ac32710da)) (q (w 0x26140218bf584e2 0x2fe60678b8097ef 0x2fde5fb8bfb9272 0x2e025fdcbfb1701) (w 0x2954436806b17ee 0x21b439f87a1130a 0x29561c383a10726 0x1c925fbc0c917e5))) (q (q (w 0x8c19084d90c3e 0xe5c39f82110122 0xcc06189850f42 0x4dc020810b01ea) (w 0x2ff60388003070e 0x1ea40ae890711f1 0x34c48082010f46 0x2b844c282e70086)) (q (w 0x53c39f83970f42 0x2e0414587a717fa 0x1c452a8387001e 0x1ee247ccbfb10da) (w 0x24f252ac745072e 0xb143434bfd80f6 0x152c5a1857897ff 0x80c14588169803))))) (q (q (q (q (w 0x205240bc8f9001e 0x23e400782030516 0x21b44698bf4902b 0x2e04142815b03a2) (w 0x14325fac00f032e 0x3245fa4aeb95d6 0x18aa5facb810f62 0x2452601c0030686)) (q (w 0x15344c281dd0c36 0x1f40018bed0686 0x4bc30587b2980b 0x212c05d831b0aa6) (w 0x1e9c0a889170786 0x15ec101828b0c2e 0x30c09c893b000e 0x3c047873f1702))) (q (q (w 0x8640ac81d909ae 0xdc2bd800f011e 0x2e0449d83390082 0xb9c18c86748637) (w 0xce409c831b116a 0x34c3d1862b078e 0x2fb44968c050f56 0x1f449d8003000e)) (q (w 0x3c5c0828b0f42 0xc6e47c857b10da 0x27221e3c0d31701 0x186c3d387b308ea) (w 0x2cda4e4c28b0c46 0x1e8a602c1f3037a 0x13b418d83c71392 0x2a0447f431b8f4a)))) (q (q (q (w 0x1ba4373819b116e 0x2bac26d84eb0a86 0xa2c30b836d065a 0x21b45c08177001e) (w 0xf1e0d087ab0f46 0xe14173897f0ce9 0x240402183c70f42 0x33c06980710326)) (q (w 0x1ea40bb8275166e 0x21b45c087a50636 0xd04189431b91f2 0x1f449d810b078f) (w 0x16b423646e78f42 0x2f3c33a49c989d6 0x4e44e48aeb0f52 0xc06981370f46))) (q (q (w 0x2504021803f04ea 0xa2c14c81f503e6 0xc6c373836d11f2 0x7d65c0800f10da) (w 0x161c1b8853709f5 0x1ab437d86a31076 0x1c4100815d082e 0x3c101828b0c2e)) (q (w 0x1ea417688f910da 0x1e8c37381f51202 0xc6c5fb807101a6 0x7d63d5886d1702) (w 0x76c046836b00a1 0xd14602804508d2 0x1c4085813703ea 0x2e043d8831b17ee))))))) (q (q (q (q (q (q (w 0x1465fa886d001e 0x2363e9892b0f8d 0x1daa0edc32d08b9 0xc6409c813d024e) (w 0x19b447f87a705ce 0x86401f80350f52 0x964100850f0a22 0x9c440a815904ae)) (q (w 0xa2c13b8197052e 0x178447c857b001e 0x234c061875500a2 0x324067800910da) (w 0x7d65c080d30f46 0x96637484eb0125 0x1b044bc886b16e1 0x105c35688b90df6))) (q (q (w 0x66c39f88ff05ce 0xa2c30b82590422 0x23e42bd800f0406 0x34c3d180c30eaa) (w 0x178410081f504ea 0x64c3d588d300a2 0x2e0406480cf0012 0x197437b41f590da)) (q (w 0x14443d0858905da 0x8040fa87a917da 0x3c101828b0c2e 0x21b4469805111f2) (w 0x1e8c06480cf0012 0x16da0facb8101a6 0x201c20a84f7078a 0x16ec2c486f71172)))) (q (q (q (w 0x9cc3d488170a22 0x1e8c0fa815d02ee 0x3c101828b0c2e 0x34c02888f910da) (w 0x164c4c240519702 0x1e9a0fac50715d6 0xe1c1d782e712fe 0xc3d68985070a)) (q (w 0x1c410080d30086 0x2e040bb805117f6 0x4e45cc425990da 0x264c1e2846f0f4e) (w 0x1dac23684690c4a 0xd4c196801f0f4a 0x191c4ad85430a7e 0xb9c20b86b10d5a))) (q (q (w 0x85439f828b0c2e 0x3c43680510f5a 0x1e845c080d30f46 0x9c61968542803f) (w 0x9400f859111fd 0x136c0d081930f56 0x1d5413b804303ea 0xfc06982590322)) (q (w 0x2fec00180710402 0x21b402887ad02ee 0x8b413a8b81001e 0x10c06981f509d6) (w 0xc03881930402 0x83c109815b17f6 0x3c5c081770f5a 0x2f3a00fc05110da))))) (q (q (q (q (w 0x1e9c09c8191872a 0x1cfc1458625026e 0x21b402887ad042a 0x2e0406987a3001e) (w 0xeac12cc7a103eb 0x2e04069801f0f52 0xa5e43680510f5a 0x7c3d4834304b1)) (q (w 0x7c0fa87a884b3 0xe1c1d7850083eb 0xc6e02887ad0516 0xc6c34982e11789) (w 0x21b45c088f70f5e 0x16d218dc7a50f46 0x24ac1e287af0bae 0x133436088b9082a))) (q (q (w 0xe1c1d783a50f4e 0x4e418d82e715c2 0x1e841a081370f4a 0x8040ae827303ea) (w 0x96402187ab09ce 0x1e8c14b80c91276 0x2e04145861701a6 0x83c0ad801f0f52)) (q (w 0x21b402887ad0426 0x10449d41f5801e 0x7d44368b81058e 0xde406983aa84b3) (w 0x1443d6801f1702 0x24ea12cc25910da 0x2e043d082591286 0x18743d9425983ea)))) (q (q (q (w 0x1eb414588f108f6 0x16ec2da429780a2 0xb1423d86050d2a 0x13ec26d8a130f66) (w 0x1ebc41d86b51186 0x1ab4354815d04e6 0x8043d2876b052e 0x42c07a82ed082e)) (q (w 0x34c49d87a3007e 0x185c0fa80e504b2 0x7c3d48b810516 0x1eb4109820f02b6) (w 0x2f74007886d00a2 0x1eca007c86d1702 0x2fe4007401f88ea 0x14611b825a801f))) (q (q (w 0x56a0fac49f07a1 0x11ec3ed42598452 0x1d443c1425b8ef2 0xa5e28885e88517) (w 0x2d5a18dc07b150d 0xf742d743ab8376 0x16de55184428b6b 0x7f230bc3450d95)) (q (w 0xe5c4bc465d842a 0x1a56216892a8d27 0x1b9e60081dd0a95 0x9d23a8c32708d9) (w 0xf145ea478382ee 0x20560b88aea900f 0x181240bc99f0d0d 0x1aec38f8459173a)))))) (q (q (q (q (q (w 0x1a1a435c8271056 0x27da436c4c9110e 0x8941344887821e 0x23de1278b6a91e3) (w 0xad247cc28514a5 0x27144c149418596 0xfc021897692ff 0x27265458008938b)) (q (w 0x294e20780d11629 0x1e063dd81650f01 0x1d4a115c22b04e9 0x1eee04c8795157a) (w 0x2a0609f813d0e6d 0x131a543c00f1651 0x19ac1b94a8b886e 0xc9c2a0466b83da))) (q (q (w 0x2af659386189547 0x71a58ac00f0e61 0xa60f781eb0052 0xae20e3c00f0d05) (w 0x4440df854f17de 0x1dc10046838d96 0x2ca61188a12964f 0x260a5abc1b716e5)) (q (w 0x4da5b5c0510be2 0x16343734b718026 0x88c136458d8a96 0x2cf64eb8b3c96e7) (w 0x1eb258fc3cb163d 0x154c5d74b818ffa 0xa361468a38973b 0x197251cc2370b65)))) (q (q (q (w 0x5642444bc580d6 0x2f3e1cb871c8913 0x1a3a550caa108b5 0x3dc5794bd588fa) (w 0x28fa5f7c13917db 0x8440ad4a3f8732 0x11f434b4bf5841a 0xd142a7447d88fe)) (q (w 0x2a9c0df891a97ef 0x8dc37c8a4512aa 0x2662028c0511306 0x11fc5ea491b8866) (w 0x2f562cc82409333 0x2b725fcc1791385 0x3ec5e64bfb8a4e 0x141c5858092979b))) (q (q (w 0x9f413c8636980b 0x297a604c55f180f 0x5c4eb4c0b81ee 0x67458587cf04ea) (w 0x5dc28680930336 0x3ec0044c0d9102 0x3dc0a48af2981f 0x304e07d82b49823)) (q (w 0x4da034c069123d 0x6f40fe4c1580d6 0x14fa60cc94f182f 0x11d42654c1b92b6) (w 0x307e03a81fc983b 0x1a0a610c33f15b5 0x3d40594683868a 0x30961a08aa69847))))) (q (q (q (q (w 0xe024d8c33f1361 0x3c4154c278682 0xc7e0b7831e9853 0x30ae2a98c1b1629) (w 0x84c616c20f02b5 0x30c600e8384985f 0x30ce2dc83ff07c9 0x30d6303853b08b5)) (q (w 0x307239ac3a30e69 0x11dc4fe4c1d8742 0x30e611281c6986f 0xe0261dc2c10c5d) (w 0x274a592c803164a 0x148261ec00f08ee 0x148627b84fb061a 0x30fe13e815f04cd))) (q (q (w 0x13da620c5530b09 0x6ac4b64c4389c6 0x196c26f496d801e 0x155c5d74c458c5e) (w 0x311e2728aea8aaf 0x153c4a7803f0625 0x7440ee854c9893 0xede1db8bac9897)) (q (w 0x275a5d6c1ab0545 0x5dc13a87cf136a 0x313e26e85a6989b 0x284a628c19d1375) (w 0x31562728c53845a 0xdfa379c6f30acd 0x25942a14c57864e 0x9d262cc4dd12be)))) (q (q (q (w 0x258a12bc25104ae 0x5ac1204963865a 0x2d265a487b298b7 0x1f6a62ec4290f61) (w 0x28d262fc7fb08ea 0xbc1984a358372 0x3186173850a8663 0x132c21483950f81)) (q (w 0x1c4c15c4c638992 0x1ec0ff4713856a 0x319e0ff877c98cb 0x80c029815d03ce) (w 0x1a7e03d869e83cf 0x1812634c0751259 0xbb44a44c6b88ea 0xadc57b82b898db))) (q (q (w 0x10a43a54af78376 0x318e63184c918df 0x31c63bc8bdb1509 0x12043fd8bd91509) (w 0x1d22542cc6318e2 0x1d065b487410726 0x1eda3a4c52b0a15 0x133423a8b69872a)) (q (w 0x2c2c0ad4c638992 0x27ae23a89ea98e3 0x31ce0d7820d03f9 0x15b23e2c7c50ea9) (w 0x5ac0ff4c75836e 0x20743d74c778422 0xb3c165815a98f3 0x31f6141815a98f7)))))))) (q (q (q (q (q (q (q (w 0x20d24eec9dd0565 0xd142a64c7f8726 0x1e8402b873e9903 0x1d3423a87429907) (w 0x5945dc8b448e9b 0x321610d81c69773 0x732120c1710481 0x736300860506ae)) (q (w 0x321e0ad82591281 0x310a12ac25502b5 0x19240794c438cb6 0x154c3df40018002) (w 0xf2c2d340f38f7a 0x77c0944649844a 0x3c431941df85a6 0x19243d747bd81de))) (q (q (w 0xa02644c4db09ca 0xf14235467d8cfa 0x1054175841688d7 0x322e23b876a85d7) (w 0x56a44dc89b0c01 0x5945eb4c8d83a2 0x6842a881a4991f 0x32461a28008834b)) (q (w 0x1f02649c71f12e5 0x1cda64ac757086e 0x32541ca874b086e 0x1ce23a5c4c90996) (w 0x1ce6540874f0282 0x283a540c4e50f5d 0x1fea64bcab103ae 0x1f0a64cc767086e)))) (q (q (q (w 0x2f6264dc76d0902 0x2f6626684c908ea 0x32663a584751931 0x32763b3842b0fa1) (w 0x203264ccc9917b1 0x13242658c950726 0x10ac3af4c95897e 0x1d5c09e876c993f)) (q (w 0x1d8c09e87768edb 0x1f0c07986069943 0x4b420580ba81e7 0xfdc4db4127824e) (w 0x14627280508817 0x318a651cacb1395 0x32643a687dd16fe 0x278c1c1474b8e96))) (q (q (w 0x290461288a096ff 0x2a3442389e313b2 0x211e04982fb14c2 0x2e1a120c1570481) (w 0x153a5c3c6c1072a 0xbec4274c25837e 0x2e165c28792909f 0x1c541cc839d0815)) (q (w 0x20ac41a87011082 0x2d44360440b8a22 0x2d1a420c393099a 0x2542429c20910a6) (w 0x82454b49518a22 0x26862a989a0952f 0x2d460b8819b0a0d 0xb8c19d84951001))))) (q (q (q (q (w 0x1d8c21587cc98c7 0x1d863b087ca8ec7 0x1dba3e5c0f51191 0x2c623a7c74f0856) (w 0x27fc3b6476f80be 0x2e023b6c7011942 0x31452947cd83ca 0x294e1648bcc9193)) (q (w 0xa9a152c00f0549 0x3c15442a7801e 0xa8e00782a28553 0x21da366c00f0d99) (w 0x12f45a24877801e 0x2c6625d8b8c897b 0x308a5a2c4b3186d 0x29c4074b81828e))) (q (q (w 0x25fe114897e901f 0x2cf225bc4b71235 0x12cc60e491b800a 0x2a860078aa0967b) (w 0x1caa4d2c00f1349 0x12cc355472b801e 0x27be00789ee8d57 0x2a12147c00f051d)) (q (w 0x12e417544b5896a 0x23c600788f085d7 0x2eaa542c2db187d 0x3c5d644bb8976) (w 0x12e625c870a971b 0x2ee2259c4b313d5 0x2864631470b85b6 0x2eae01e8b3293d7)))) (q (q (q (w 0xf9c1fe82e31485 0x75c0ad4a43924a 0x2ee62888a96975b 0x104a5e6c5530fc1) (w 0x1c5d549f993f2 0x308e173894c983b 0x1da261bcb810011 0x40a3b4c79308f6)) (q (w 0xbb43ea4c3f878a 0x2e2a631c4171256 0x154c5ce851b10fa 0x21f61cb84bc8a37) (w 0x225c5c1e11801 0x75441e4c99846a 0x1fe43e887f30fda 0x1f4603a8c0283ab))) (q (q (w 0x120e2e284830c01 0x211a3fcc15718b5 0x211e5308b17032a 0x2ffa2b2c56505c9) (w 0x6ac4d24a6188f6 0x2e9e5d381fa97ff 0x21da62dc4770fb5 0x2945e84ca180ae)) (q (w 0x329e4598136994b 0x4da654c16b0f9d 0x17c0044cab91b6 0x1eb45dc873e995b) (w 0x1cfa5dcc77d0f52 0x1cfa657c13700be 0x12fc3134cb18282 0x4e44698caa9967)))))) (q (q (q (q (q (w 0x3c3c74cb58192 0x139c4bf8954996f 0x31aa65cc2371042 0x322a50fc475143e) (w 0x1e8c00486ab1702 0x2cca635c0d30192 0x243d28beb114a 0x34c0648c6b0f46)) (q (w 0x236c3d787a91772 0x4dc656873e9773 0x2ee409c81410192 0x2ee6061875511b6) (w 0x10dc3d180c70ea9 0x2ee65dc8cbb8852 0x260c619861308d1 0xad415c84e70086))) (q (q (w 0x2408486139042 0x2ee411b80d30192 0xb3c6434bb99966 0x11dc35542cf856e) (w 0x18ac02082ce997b 0x31a63d0807518d2 0x32fe15c894116b5 0x245f581b918d1)) (q (w 0x1ea406380bf0f46 0x31a6061875497d7 0x9cc0a88bf503f1 0xae409b82d10596) (w 0x6e4084807117a2 0x32d45f58939097e 0x1e3c6598bb91976 0x184a0fcc7ad001e)))) (q (q (q (w 0x6d46434613846e 0x1c30942cf859e 0x2ee62a886148c27 0xad25f5c2d117d9) (w 0x31ac2054c879932 0x1ea42888a970e7e 0x11bc3374a978efa 0x1e9442087010f42)) (q (w 0x17dc3d48511152e 0x1d6406987a30efa 0x7e465984bf01a6 0xf1423786c48cdf) (w 0x19ba362c46d08d2 0x18c53b466f8186 0x1bdc4a88cae9083 0x4e43be87a91056))) (q (q (w 0x31ae6588754952f 0x32be09c80c30166 0x24e40fc8a970cdd 0x2a5e19f899c8cdf) (w 0x21041bf8a670f55 0x102c63f83870f42 0x1cbc36b8511106a 0x1bdc4a8873f1976)) (q (w 0x1ea43be85f71056 0x210637880410072 0x1dac061813d0ea9 0x1bc44208a6781ea) (w 0x1eb465981f90cde 0x1e941a089848cdf 0x1abc49583870f42 0x209c205883518fe))))) (q (q (q (q (w 0x34c2fb87a90f46 0x12fc06980c30eb2 0x210633781f91966 0x16ca5fbc1bd17ed) (w 0x3343d14cb187a6 0x1bc63b4cb58852 0x31fc25687a10e7e 0x2411a8cbf196a)) (q (w 0x56a660c82b0d82 0x242c0ae89870456 0x1bc63b838305ce 0x9dc1c387a10e7e) (w 0x223c41a8c7f095a 0x1cbc36b882b0d82 0x261e3d48009196a 0x19bc0fc8cb31982))) (q (q (w 0x8d415c4c779082 0x322c3d24cb38376 0x31dc420883e9917 0x210433781f9130e) (w 0x210624b846683f3 0x32400481390d4d 0x1e82337c1f90cde 0x76e3d587a503b6)) (q (w 0x19bc4c3ca670de1 0x11920fcc7ad03f2 0x8e431e466f883e 0x299e3098cb88c7b) (w 0x1eba0fcc1f90f61 0xac263bc7a5197a 0x1aac10d8475110a 0x1cc31580430972)))) (q (q (q (w 0xcb43504cb58532 0x32d43d08b65072a 0x1e8c1e587a909ba 0x18ea350cb810e7e) (w 0xaec442832708ea 0x152c51b854f0aa2 0x1eaa31dc299037e 0x31dc3b5863b0d42)) (q (w 0x1e943d183cb0852 0x2bea31dc4e90f5e 0x299c31d46a18086 0x10c535463b81a6) (w 0x186030865c94cf 0x313a32ec0cd0011 0x18ec49c4a6b8796 0x2bee65980088c77))) (q (q (w 0x1ea43d7883d0f55 0x313e47287b2907b 0x2392419c83317b1 0x2f2421487b3001e) (w 0x18ec0fc861d0f1e 0x2f661098ca88c77 0x31de0de858d1831 0x7ea627c429189d)) (q (w 0x1e92654c21302d6 0x1c599463b8c76 0x2d3e5a78c870086 0x27e400482ed1149) (w 0x40c23483c50e36 0x14c4510876b08de 0x1eac26e8b4f0576 0x321a452c7a30f5e))))))) (q (q (q (q (q (q (w 0x68458d49f9955e 0xc9c2d08ca90e12 0xb2423483c502b6 0x1dac2378103059a) (w 0x27e415d85311442 0x1ebc3d584dd114a 0x1dac2378c3e8e13 0x22964cd870114a2)) (q (w 0x137445280d30e11 0x1ebc3d481f90f56 0x40c5128a168e13 0x14c4510876b08de) (w 0x2cca298cb4f0576 0x13bc20949f9868a 0x1abc08185e7078a 0x22943b5846f0e2a))) (q (q (w 0x266c380882b104e 0x1ebc2de87a30a62 0x40c341865c8207 0x16f43d4863b0e12) (w 0x40e3d98cbb0f5e 0x1c599803d0d41 0x1a8600389f88a63 0x40e0fc861d0205)) (q (w 0x104c1a28a1d0f45 0x294426e84ef0f56 0x11bc2338469078a 0x1c542de87010bce) (w 0x209c357878f1852 0x1ecc3c7800f0f52 0x18ec08187af1976 0x22081c1f90c3a)))) (q (q (q (w 0x2c8c3d044ef9972 0x209c357841316ca 0x1c264e687a30852 0x1843c881910e79) (w 0x1e5c00480430682 0x2d943d04191801e 0x209c35784148f2f 0x7e427787a30322)) (q (w 0x13bc3d184290e12 0x11a41e283e307ba 0x64631d810308ce 0xad41f180b11471) (w 0x1c02384c23709de 0x22960c8846f1976 0x229431d8709196d 0x7e430e81030322))) (q (q (w 0x6461d2837c8207 0x40c084883f0205 0x273465d8b488c77 0x23940ea47098c76) (w 0x18ec3d2862b196e 0xe4100815d0082 0x34c081803f0e12 0x75608186f11976)) (q (w 0x18ee3d984810ed5 0x75608188b303a9 0x13a40ea894b107d 0x43c00447098206) (w 0x1e8c62787a4907f 0x1c260698709196e 0x1c24274894b11d5 0x1d0a0eac10303aa))))) (q (q (q (q (w 0x18740ea470996d2 0xe431541d583f2 0x2b446748a58082 0x139c0ea81030df2) (w 0x2407a8770815b 0x2e145ff8774919f 0x24619821b01ea 0x11dc07284e7097e)) (q (w 0x27343be87a50e02 0x27e605287a30852 0xfc03088a5051d 0x20ca147c00901ea) (w 0x2401f8061114a 0x27e430e80a5051e 0x7e43d287a30852 0x34c05681d50206))) (q (q (w 0x2ae0558bbe80c3 0x2ac08188b100c1 0x18608181d509ce 0xb540ab824f14b9) (w 0xfc07f88d71226 0x8dc30e80090082 0x15a44678700815b 0x24020803f0a9a)) (q (w 0x2b44e687a30852 0x75403081f90206 0x93e0698103014a 0x10401c803f1555) (w 0x40c127828f8de2 0x28f2127c06103f2 0x11bc64d846316ca 0x10a43978701116e)))) (q (q (q (w 0x2ef2419cc030f46 0xb8420183050b16 0x20cc1ee84630962 0x4042a685690ad6) (w 0x240208039007e 0x40c25f80ad139a 0x93c0ea806103f2 0x2b400388ea815b)) (q (w 0x184147824f0206 0x22030c1f90206 0x261c03080c9195e 0x21043d9406180c2) (w 0x40636c84a6815b 0x40e3b5813f0e7d 0xc4a0eac0610f61 0xbfc274424f867e))) (q (q (w 0xc19f894d133a 0x5ee0bd89c2851f 0x15a60ba807b15b1 0x32c22b5c1b90571) (w 0xf41c145d38ba6 0x233e05d812e9067 0x23ae00381111665 0x29da19ec33d08c5)) (q (w 0xf7c4ac446380e6 0xcf619e88ac87bf 0x1b8a120cc510481 0xd0447546e38342) (w 0x272c4218494930f 0x2e4c15c49c38db2 0x27e65a08008939b 0x288a50ec3e310b1)))))) (q (q (q (q (q (w 0x6e456a4a218216 0xc142728a569447 0x28f65b88008944b 0x4da52ec0d10011) (w 0xd942a44a77929e 0x2abe04c882a9557 0xd1a58dc7c50efd 0x154c481434786ba)) (q (w 0x1e943d587a10f66 0x240e04c87ad0ed6 0x1e9a599c3c50e2d 0x2ad63d88755156a) (w 0x1d543d384371059 0x2d3e04c8b1b0f62 0x12ec414c0991051 0x3b41628aa096d3))) (q (q (w 0x324a550c32d0132 0xa7c4b94b858576 0x1aec38f85410976 0x2c54413882b12b6) (w 0xa7e04c8553001e 0x275a5c9c0570cd5 0x9fc4174bbf81a2 0x3c642886a97ff)) (q (w 0x1b64257486b8132 0x30fe51584e506d2 0x129a435c0ed10d5 0x132a627c2df05c2) (w 0x2641ca8057170e 0x2ad60628ab4970f 0x2ad2642c14110dd 0x1e9a55ac7a5001e)))) (q (q (q (w 0xf144d74c85990a 0x1cfc5c080090e2e 0x1e943d58ab5190a 0x3c23787a10c42) (w 0x2ad631280cb0956 0x21ba512c0cb1449 0x28f2642c0991516 0xe5439f81471702)) (q (w 0x224422c80e5190a 0xf144af88270d6a 0x188406987b1144a 0x2ad43d287a10f4e) (w 0x12ac14c800f08de 0x2640658625189e 0x5943344a258f66 0xda408046698132))) (q (q (w 0xa7a080ca2b09ca 0x1e843d687ab065a 0x27b214fc46f144a 0xa7c3d249ed8132) (w 0x1a741738b18947b 0x25cc1e2871f0842 0x21aa34ec39313da 0x28943d6486b858a)) (q (w 0x2ad6435876a93db 0x2d640b04c8788de 0xc242e3863102c3 0x28ac3bf87a91586) (w 0x18142a8855d0b8a 0x14d42cc846f0c0e 0x1cbc36b895f1186 0x27ca5acc099001e))))) (q (q (q (q (w 0x281604c8a0d140a 0x18da649c0c51635 0xfd434b863102c2 0xe2c649888f0bd2) (w 0xc2450287a90a22 0xafc161877f1586 0x14d42cc846f16b2 0x257c35a8a3d0f42)) (q (w 0x1b5c41587150dee 0x27b40078a250e5e 0x264643849f0936 0x32120b0c7b101a6) (w 0x1eb43d087a70726 0x26400788271122 0x289423781610f62 0x2b0c08041618f4a))) (q (q (w 0x58414f8a0b187e 0x2dc444681368717 0x223659e873e9057 0x4e40a387ad0f4e) (w 0x209c448854d1056 0x11640728457064e 0x257c35a8305078a 0x129c1b48099001e)) (q (w 0x11bc065830507fa 0x188c62784ab053e 0x58651281610716 0x12ea14fc0a70d9d) (w 0x1e921c5c5531136 0x264504416182c2 0x5860b087b28d9f 0x7d42378ab50f49)))) (q (q (q (w 0x100c227482b82c2 0x5844158c4f1137 0x28165e687e293db 0x1884504c9ff0f59) (w 0x1e9c211800f08de 0x58441589ed0f42 0x20ae2a9896282c3 0x27b63db83930fb1)) (q (w 0x1eca505c32d11f5 0x2ccc4e5416182c2 0x1dd2512c7f309ce 0x264007871713fa) (w 0x32c0698a568eeb 0x257c35a8774947b 0x1e943bac099001e 0x139c51e8ab5878a))) (q (q (w 0x2ccc55a85649667 0x127423782990f42 0x12660b084a10932 0x1dfa24ec0991851) (w 0x2ad604c8b1b10ca 0x1eaa599c61d02c1 0x11bc3d28b598e2e 0x30a62378b58979b)) (q (w 0x1dca5e6cbcd0f41 0x3b417387770ffe 0x1a941e284bb0842 0x257c41387750d6a) (w 0x1eac04c832d001e 0x126423787a10f4a 0xf1461444999666 0x1e8425284a30aca)))))))))) (q (q (q (q (q (w 0x58424c87a5001e 0xf140078bcc8933 0xa6424c84e7147a 0x295c05385b88933) (w 0x1dde10a81fe8eeb 0x58251ec60f1455 0x12a25e6c7a70c3e 0x28ac27283691422)) (q (w 0x28ae16f8a709423 0x2d3a538c43710dd 0x1ec43d68511018a 0x28f406984bf0f52) (w 0x58424c8bcd0c3a 0x31ac3d34499801e 0x58430d8498947b 0xc5c00c8b0c8933))) (q (q (w 0x2f362728b4f85f2 0x1e82451c43d1145 0x11bc3d38a099412 0x228c5998423001e) (w 0x1eb20b0c49902c2 0x228e3d084998726 0x1eaa599c6250955 0x2643d987ad0e42)) (q (w 0xaec46d8af28e43 0x34c06883670e42 0x11bc0b08b330f1e 0x3ca390c4ab09aa) (w 0x1e3a079c099133e 0xff44e7499f82c2 0x15340df8a5c939f 0x12bc1b4835d0196)))) (q (q (q (w 0x1c8461f89cf133e 0x2e4a255c7250956 0x1eb439f832d072e 0x12be04c87cd0f56) (w 0x1c863a381650e75 0x2439dc0710089 0x1e745c187ba8e8f 0x1d1c00481b901a6)) (q (w 0xcb45c347478c42 0x1e643be873d0f2a 0x1f14432473d8f22 0xad43bf88df0436) (w 0x1d1c39e80d30c42 0x1e9404c80cb01a2 0x5842378145028e 0x47c0928139068e))) (q (q (w 0x47e25586250246 0x2a7a091c23116b5 0x1a9c004473d946a 0x3dc0658b608e8f) (w 0xadc09182b48f33 0x12240dc88f68247 0x291406680c70012 0x267a3ddc17701aa)) (q (w 0x1e66255811f0f32 0x1f144ef89950571 0x314166877f11be 0x3dc09b8af301a6) (w 0x5843c786210132 0x47e3cc811f0956 0x303a3ccc87b1261 0x273e4308a59007e))))) (q (q (w 0x126c24f81f50ac9 0xad435a89d493bf 0x26407982bb12be 0x3dc068874693ab) (w 0x16b45ac89d48e8f 0x28d24eac3c508de 0xc5c578816f1582 0x27542678ac305f2)) (q (w 0x135426783670aca 0x126e24f849b0f76 0x277c06988df13a9 0x2d3c56144cf8936) (w 0x273a24dc4cf0936 0x126c06a89830162 0x49b899e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(7,516155),(8,109412682498185),(15,138544975421531),(16,1135043461982617789),(20,50179614501320403205255507223513284614),(38,544755278406032920444406988938),(40,76171477315286115515064503),(48,74961887142613322434355294),(52,1040445877024596103),(70,103371422700298190545748056),(73,9150666051479267508390),(75,4746653365566915461945481910894726),(76,95),(85,133605830647955),(86,986403777652408444),(88,136355885326525),(89,87971266175115),(92,123709286916303),(121,623994323983012554901719334972),(128,623995230714383416589069009102),(129,85771571437601),(143,623995230935757854622996947150),(145,8965964399368870363290),(147,465519862336850895076083253388),(169,222104838832168),(176,8966113035201688485947),(180,30829600828698431366184966),(182,788223404620783751),(189,1040455772629557383),(191,8486331036855090659496),(193,1843324),(200,1085484072322023622),(201,129204361674891),(210,586835264369383258416033947662),(214,13872496542762679066649),(227,423371354281492506),(230,7707625169460437423097580949741640),(231,128452353101016640017219596),(234,9150620989088540139614),(237,104580717454789894455574554),(239,5111711970866114490478215791067284),(241,8744666513181148037259),(243,3288653839),(250,1013431426757615773),(252,74962256289190918019096670),(270,11585118260682304167978),(275,34456525915544702910005266),(277,828762948898177171),(288,8929264587446643253417),(293,7707625170669437038695704552898632),(295,1058466322848104590),(298,134702188298408),(299,103916131229862),(300,842273747646120104),(301,9150566931049000927325),(312,13355924648408021327914),(325,9150548930945954291766),(326,136901614207129),(327,599234011486632664189098901639),(328,995415378779332754),(329,136351858475160),(330,3449203),(331,13872496542763753201720),(335,12483764403),(336,7505387856700126030729720984199195),(337,1414163272303001642),(338,1414163272303001626),(339,1414163272302936090),(340,1414162721943142426),(355,113813011087535),(359,9334894775043940892811),(363,7933036814229268979851),(364,28413151371721600143843357),(366,220457719136328),(372,297137346941367964621597106216),(373,846782120068758970748452814854),(382,118211460325511),(386,8486475169637500305608),(393,986402131404865678),(394,1094503917571219657),(395,127008761258150),(396,3579064714900986708000),(397,1040445326933483655),(399,1121523315976298665),(402,12765709902292852490266),(408,32039633624114613744893979),(414,8634067138824709456011),(419,1053963823470985419),(428,61147003124512628533347499552801423432),(432,111611974123661),(435,102816552321087),(453,309520072839559989372977274906),(466,132505379938511),(469,1058449279075877039),(475,132505379938449),(476,93469629595694),(480,1080981022584717456),(483,986402128183541899),(486,32342381650910976496230442),(488,123709622509772),(490,120410617782426),(495,990912328974688403),(500,9187568539678377894089),(511,133605831123122),(516,2213875031463086571546),(517,20605488388512722794067303033911885856),(518,1634873192169013304),(545,12987016787981905813536),(547,136903761952921),(548,14832836817),(549,1008925627905581208),(550,1135030266030686301),(551,9150593986187910349000),(561,129206576603275),(565,990912328102002771),(572,230284353173706338266110836742),(574,1837537373954220104),(577,14020088512500382474269),(578,37480131907821365445066780),(580,136351858401432),(583,139103053766856),(584,121510733349021),(585,1139531116342493384),(586,9298240006267967611082),(588,131947905556559),(589,23021416411160680992659164069807006073207819313243),(590,3383355),(597,76171292748756839694975132),(598,106389641527148872540094481),(599,594281946330502151987611951146),(601,4612208489316584243260),(602,7140032177226189398194071995605024),(603,12987052816778052313120),(604,4243192539750364536882),(605,12765628834750780792858),(606,12322888959833724805134),(631,5111781311830436381587432015020166),(640,8264537709623212818464),(650,36573880323514957748928556),(651,819750800968704143),(653,4237642543515028428393852329292736487647207468),(655,14631510227),(656,891425031574052344718489354278),(664,599229175598796691293556916363),(668,102261762416683),(683,109411956121223638827786285),(689,120960977551547),(690,8523368657785053659340),(692,70729798237272470224715911),(693,842270998598467723),(694,1085496717980573866),(695,1139539913509396685),(697,71032730754029767500349595),(710,1135036313881682090),(722,1878064824006098994),(725,136355885244595),(730,1099011914909573335),(731,309519165923789313519502458912),(739,37783396502006285545832488),(745,1139544310817661106),(749,120409141239986),(772,9150688574425945243852),(777,626471110608410154864590667915),(779,1058466323049701515),(780,28991799358),(788,213856219643910),(789,8486466158039661658246),(790,216055242899462),(791,213308745809960),(792,213310893555784),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,279805883901564223847603159054),(797,138548934877277),(798,1094498968963309715),(799,2842939),(800,3547451),(801,1094477526070542490),(803,3547417),(804,111829881506892948957519927),(808,3318049),(809,216057524879400),(810,218256548134952),(811,220455571390504),(812,216059672625224),(813,3187043),(814,118209782038662),(815,87971467477131),(816,218258695880776),(817,14765744275),(819,1914089222441615402),(820,3800308532600788828174),(821,1906744597028558015456429025345550),(822,123705394077835),(823,8117553798961654456474),(824,1103503417425625244),(826,2039904),(827,977398780709625990),(829,3547447),(830,4427475311459307946008),(832,3121467),(833,1058472370967634059),(834,3416379),(835,14020088512500852293692),(836,94905289007702009469853725),(837,3285347),(838,195168951697480),(839,222656742391880),(840,34155733486843123370377230),(841,111225787599529898527817745),(842,12618117945200271351833),(843,224306009833544),(844,1540284404713799705),(846,35893516913776679601333252806903717948),(847,1040445325188653191),(848,73148683042805687247913099),(849,3481935),(850,3514703),(851,96218006110347),(853,34760196396652087829258272),(855,3514711),(857,8670992152169519997106),(858,3416411),(859,1040455770549117063),(861,3514715),(862,222108463186019),(863,109412615340170),(866,542278793642921174728488706080),(868,309517654397566396361548759069),(869,986403780672577675),(870,11585118278274758623261),(871,8377170021389043374715695199281226),(874,3023201),(875,3449191),(876,133605831188693),(879,8560329705972183711912),(881,1860080661596823626),(882,1094498968963555482),(883,9298240006267967250602),(884,73448995856160252103032966),(885,2974049),(888,10403004550),(889,37480832969660159670714408),(890,9003105606939157643476),(892,1094498968359362743),(893,3481969),(894,963870386017157263),(895,37783396492988639521259576),(896,3579091739248066805792),(897,3468402267056396288026),(898,3416435),(899,70730204160225930346872970),(900,8043708236831950323793),(901,2089320948200596116642836349575182),(905,9298001285247925452954),(907,3948017612972844769342),(908,1040449725315760270),(909,1053958323832209555),(910,37783101309054662612598832),(912,8486322008206566809616),(913,3579091739248066953278),(914,1135028616763613340),(915,309521584070549423609587621913),(916,8966176068551625236614),(917,423371354281426970),(918,56221766037669437796352171),(919,28186492990),(920,28454928446),(921,34760417753075723381891134),(922,8486515704233438339277),(924,702645114417979425),(925,7453272829182272962699),(926,73449180359629785277874310),(928,1080977169931051089),(931,7932942221043431612562),(932,1121523314097201318),(933,58491143595840572172175143682689450016),(934,9298140877039728304144),(935,7895909108658951888924),(936,120410617364555),(940,1117015867252736089),(944,8634085150470546735193),(945,8855401009271242760281),(948,8043618171438351753274),(950,4868288383326301690490391341236286),(951,120407261847691),(952,1135026963334570077),(954,1094498968359354550),(955,1085463728604979342),(957,1134992874514653275),(960,8486430115490425069607),(961,1040432681274720431),(962,8486484158686758821927),(971,126458200178759),(972,73450877460084016599351430),(986,7896134288640320413774),(990,1824007880823758854),(994,136349642858551),(997,113810192179339),(998,131951059410991),(999,96768768655499),(1000,8671005660219421614219),(1020,8929061902373466005673),(1022,95667176218673),(1023,12322934001327489499206),(1024,8929215044004330766538),(1025,113813011112078),(1026,118761685925959),(1027,120406858768467),(1028,3023159),(1029,9150621011629736509529),(1030,9150666047626010296409),(1031,12617998483),(1032,1058459725644292241),(1033,3449209),(1034,69823804974949733793865862),(1035,37783396492988639789695036),(1036,14429536390),(1037,1761418),(1038,1094503917638443206),(1039,4612122917624525439038),(1040,8966176068551893532811),(1041,299616552193190518950048956448),(1042,13872496542763753201752),(1043,28723363902),(1044,2842686),(1045,896306371543924372040243961903),(1046,4464580491881910616120),(1047,571996609764109550678333390903),(1048,8301998703555919364230),(1049,936862535571259531),(1050,3579091737048506679328),(1051,3099395317540793450536),(1052,4464634535077439062072),(1053,3481959),(1054,73148646198791157179727910),(1055,986391133134340230),(1056,1139531116342124698),(1057,121510196502728),(1058,1058466873409683663),(1059,74962330121229603585056975),(1060,1094495670428688586),(1061,279807093454717274161278091281),(1062,127007620407462),(1063,8523373161384681005198),(1064,70730683825120790760251596),(1065,34155991750262405615443985),(1066,36574175471425634928410672),(1067,116562259992721),(1068,120960977617043),(1069,120960977592459),(1070,1058448728514674830),(1071,91277699689437103546294314),(1072,1094478076094898346),(1073,8855419025868775497821),(1074,423372453591834674),(1075,10738622606),(1076,8634062628074497925258),(1077,8965680620359905665053),(1078,2535600816706162270679768838406176),(1079,1761304),(1080,66526963769430),(1081,8120967257),(1082,1040440377856114857),(1083,11142315338119512449038),(1084,1044962120431952007),(1085,1094477525801844870),(1086,100949475365900790123339790),(1087,121504357154906),(1088,1044962122311065775),(1089,8338468814851498491950),(1090,103914385932346),(1091,8080516174183870578843),(1092,128657558978707),(1093,113811198836890),(1094,106390785351392678063595552),(1095,36574175471425635465281592),(1096,3514721),(1097,3449143),(1098,3383643),(1099,240188780772735502628699062304),(1100,102814874558598),(1101,9150593988387067846856),(1102,720662261841117318),(1103,1013431426891784399),(1104,1040449725382910154),(1105,131955220553809),(1106,8486466158036507517062),(1107,3481903),(1108,113809252540550),(1109,1099011915513651410),(1110,8634067138824709456076),(1111,123709286916174),(1112,120406926311558),(1113,14698111110),(1114,8634058125577939419334),(1115,3449175),(1116,3383639),(1117,3088727),(1118,3547439),(1119,1116992769656299574),(1120,2892119),(1121,3416445),(1122,103366643826845),(1123,123709890977992),(1124,14429536280),(1125,113812004143243),(1126,113811266068650),(1127,4462655056206179551408873255616652),(1128,87971266125870),(1129,11745247375),(1130,10268786822),(1131,103366643826827),(1132,842269349062525062),(1133,12550627462),(1134,9799065678),(1135,12215238719),(1136,6494042137350181625991),(1137,1062978718233223343),(1138,4612122917624927993888),(1139,94018647244934),(1140,1094504467595583658),(1141,8929210537655118815371),(1142,2892111),(1143,3394610784962907553862),(1144,1396179110363332663),(1145,1094503917571162290),(1146,1085494517078286505),(1147,842274846889312426),(1148,136901614297260),(1149,13356005721448725102666),(1150,990912328639307915),(1151,1044962120432017583),(1152,1040432130981970062),(1153,76171182126839191989092411),(1154,842269348726947979),(1155,15100354663),(1156,133055537406035),(1157,13208413754460270542886),(1158,8634085096041432768608),(1159,102816149790859),(1160,123709286916241),(1161,129206173802669),(1162,1135039063399211180),(1163,1080987070167130256),(1164,3383659),(1165,134156727246986),(1166,86321528971406),(1167,1040445877024571527),(1168,37783101309060161110409278),(1169,1085463729074913426),(1170,8634062630277010899082),(1171,13892731023),(1172,3121515),(1173,1540294300586934359),(1174,96218677321870),(1175,102816753819802),(1176,8633918497494601515146),(1177,1013413832088191132),(1178,1918659564040838266886),(1179,91277847263391892178780174),(1180,12282052742),(1181,1499274),(1182,114363101986951),(1183,13651153631026661179442),(1184,1139513522210095258),(1185,114363102093451),(1186,120960977617083),(1187,113812742340747),(1188,13208332681418425950255),(1189,129207784136843),(1190,1058466322848465038),(1191,129207784038539),(1192,111225640025575111036100625),(1193,13872496541113814548536),(1194,9298276039463032750258),(1195,1080963428250878096),(1196,990912328639144083),(1197,3481963),(1198,103915594293390),(1199,27918057534),(1200,1843320),(1201,109411771653779054783848495),(1202,3416427),(1203,1085481323139809415),(1204,1253514),(1205,13355960682153647882282),(1206,3948026603128125538351),(1207,13892706350),(1208,1396207697866981431),(1209,14020088508102268911676),(1210,1139539913509298381),(1211,1094495120404332698),(1212,13577366650333239574576),(1213,123703447691379),(1214,85770296074299),(1215,8966135536155247419546),(1216,96768768606347),(1217,1099011914909311159),(1218,114363102478511),(1219,8929210537655454359691),(1220,4746653365566915461932287771361414),(1221,13872496542762007986201),(1222,128658296430691),(1223,123709890445454),(1224,13577312604388663763017),(1225,120407261945998),(1226,806196014507032631),(1227,1085494518957400233),(1228,1824026575072108616),(1229,37782510954694209008042013),(1230,8670987639222433071242),(1231,8966113035201688486074),(1232,37783212016547850399481918),(1233,133604757094499),(1234,423370803921633306),(1235,1058459725509836934),(1236,10335928353),(1237,111611168899211),(1238,4464535438291236175897),(1239,118761685926023),(1240,1058466322915647623),(1241,66498742218954119836795020),(1242,11812593799),(1243,7626493056676983223126425174900808),(1244,13208413754460270772294),(1245,1044962122311065769),(1246,1121529913046130869),(1247,73450914556265487358607560),(1248,8560329705974331457736),(1249,623996742166846378499186073800),(1250,1094495120404078731),(1251,3579082729849721847878),(1252,8523368657784717525126),(1253,9298276039463033012434),(1254,968376736168665242),(1255,8965964399369407144070),(1256,8707921672962785788108),(1257,3579091739247529934880),(1259,12013617286),(1260,1040450275608510671),(1261,102816283967627),(1262,8633923006042299809964),(1264,134156727500883),(1265,1117024664621293736),(1266,120960976576539),(1267,37783211930970660580843549),(1268,2072672),(1269,76171255918323485374070989),(1270,8855419053355559501905),(1271,7708172398800109287982643586490397),(1272,55497418992198156086805039802011418694),(1273,76171292834334579537576138),(1274,76171182131347190535807180),(1275,792729753094414482),(1276,1040445877024604298),(1277,1058466873409667279),(1278,104575551798932480008347677),(1279,4169401060405654708286),(1280,931039717331005828323848421448),(1281,139103053611165),(1282,8855491120847081283680),(1283,114852565094406983399596124),(1284,8855364950236311781438),(1285,109412398870107956041179215),(1286,76171477315286115515269330),(1287,1094504467595583690),(1288,42041764574133294031844151901581590684),(1289,1139544311555596466),(1290,12322848430735546228806),(1291,14161100934),(1292,1085496717980950733),(1293,1085496717980852429),(1294,133605428519059),(1295,309520072249205631669158510624),(1296,129207382007947),(1297,69520134529876093897367686),(1298,343045836853380262709939699123293732331582),(1299,9799065738),(1300,76473524203656097062863002),(1301,1008927827197239452),(1302,1089975025887764626),(1303,73146911988722182323912850),(1304,8929066404872709161106),(1305,1396214294936748087),(1306,846779546028187787),(1307,1058449279075721355),(1308,1099011913835569335),(1309,130306826453197),(1310,123155504037921),(1311,13577366650333038387277),(1312,8929264583050610270409),(1313,599233709255209296722970951818),(1314,1094477526137757862),(1315,136903762043084),(1316,1121523315976511686),(1317,12987070831177098764368),(1318,990912328638898323),(1319,8929070911221921120426),(1320,4280162592940142247998),(1321,102816485187731),(1322,8265069165717538734161),(1323,8966135548799832473746),(1324,1094478076094898330),(1325,1121529911972421813),(1326,14429601930),(1327,113809990828177),(1328,114852565094406981922807837),(1329,1058466323519676623),(1330,1058462474557808840),(1331,114363102224523),(1332,986399382491603098),(1333,111829881547431942942285874),(1334,1058470171206344843),(1335,1040445877025063113),(1336,118205620953177),(1337,36272091640008665385730100),(1338,127006881923177),(1339,1058470167984685195),(1340,1121529913046376658),(1341,1094495119531794579),(1342,1058460275534569670),(1343,1094477525197996179),(1344,129208120270962),(1345,1094478076094660755),(1346,11437526291494759424041),(1347,11437499272096421175334),(1348,1044962121035997319),(1349,106389936675054052161749017),(1350,9150666051479267909830),(1351,114363102445713),(1352,114363102011463),(1353,1121523315976560841),(1354,130306356682952),(1355,71032730817082911062605962),(1356,12618090910408166268998),(1357,8929066404873044705419),(1358,13577348635934461657136),(1360,309517351981630540618521722909),(1361,1630414672786972714),(1362,74962367014719950362837190),(1363,14161338506),(1364,68613440138143526198296711),(1365,1058470171273437386),(1366,1062978718233125003),(1367,3383358),(1368,1094503917571096746),(1369,1058448728716075162),(1370,1116992773347065906),(1371,579421832554398342737652990090),(1372,14020088505352482938909),(1373,1058448728715903115),(1374,3468267135425726201894),(1375,936862535503962251),(1377,123709890822301),(1378,120410617757883),(1379,851283146058317978),(1380,102816485294234),(1381,133605831155925),(1382,1058449279075868826),(1383,1094503917571219669),(1384,1085463729074946190),(1385,932356186829086859),(1386,8486322025257252274310),(1387,896312544523829383),(1388,8633913992245169733770),(1389,120960977551507),(1390,1044962122311000233),(1391,123707608768654),(1392,114363102445743),(1393,71032730812578761746538634),(1394,62871485144761566481203340),(1395,1121529913046163637),(1396,1040428282691272873),(1397,8523413693231168536710),(1398,1040448076048335047),(1399,1085481323207401670),(1400,972895730300936330),(1401,103366643679386),(1402,15975159617400802197518),(1403,76170997447705630625464474),(1404,1135011021960126620),(1405,71031291808897980798419078),(1406,8633913992245169840270),(1407,4543774787472993510439074770550920),(1408,14020088509751536091181),(1409,1094498968963571890),(1410,1094498968963571893),(1411,73450582456316567458594962),(1412,8634058125027579388042),(1413,128104850071694),(1414,8523413684433464967302),(1415,1630427866859126826),(1416,9298226489421435928732),(1417,1135039063399309484),(1418,28454928443),(1419,1040455773166624934),(1420,12322906976431257542726),(1421,136351656902713),(1422,69823804979453883109982342),(1423,111829918476942290041921591),(1424,129204025663563),(1425,986402131471908998),(1426,72543814313632103021019278),(1427,96218677297287),(1428,1139544311555645621),(1429,547230554390646771201988477067),(1430,76171182131347188388020378),(1431,127008760782983),(1432,127008760971399),(1434,117659959230603),(1435,101167352037514),(1436,1089992620221554834),(1437,8486511180284925698087),(1438,106390084321065885076029457),(1439,10268852362),(1440,127007553347719),(1441,129207784546474),(1442,12765583798204147130397),(1443,13577312602188029493265),(1444,9298140851200600817696),(1445,106390084249006641569333277),(1446,13577731441903123890273),(1448,1040455771018895529),(1449,120409074057386),(1450,103366643761291),(1451,1139539913509134509),(1452,8633490607695070879806),(1453,842272098110234792),(1454,96217066496138),(1455,100065357193279),(1457,1094503917571063974),(1458,126458199138375),(1459,1094503917638443174),(1460,3948017612972643303450),(1461,9298253512116429856951),(1462,127008760971335),(1463,124258908258418),(1464,10738679943),(1465,11437260581316103290899),(1466,6899915548466227757198),(1467,76473487157030168680571050),(1468,1139539913509036205),(1469,842269349196808334),(1470,1008891537675518010),(1471,74962256302714915336290446),(1472,10537279627),(1473,12483739711),(1474,15200968365793304469596),(1476,224308023312483),(1477,76171182140359338062487722),(1478,11585037196439035723823),(1479,14429937819),(1480,1058448728514478215),(1482,1085496717980590253),(1483,8966104026349072146571),(1484,29319845722928921511976992),(1485,1058470170803527855),(1486,109412398870107956040917039),(1487,1058466873409249419),(1488,129758144512139),(1489,134154512908402),(1490,4243165518152533098566),(1491,8633913992795529773222),(1492,13577348635934797389872),(1493,599229175598796675348692066443),(1494,130304208887976),(1495,13355929156955920621615),(1496,614090803558139179633424580776),(1497,5030631863957386563715866889134251),(1498,1040455770481959054),(1499,65894353330339971014918343),(1500,1139544860908814445),(1501,8892398125847945208020),(1502,1058466322915647630),(1503,14429872266),(1504,100949106403997718168330257),(1505,1117015863091470423),(1506,132502896590993),(1507,1040432130981437511),(1508,1499222),(1509,8634058125027780444298),(1510,73450914551753090765602990),(1511,309519165923775795572653817873),(1512,846779546028163206),(1513,9298167934925336166493),(1514,6863017558368784269427),(1515,13208386729564038815782),(1516,1085468127255666827),(1517,7600761199081552486428),(1518,12282355855),(1519,100617126535334),(1520,12282118282),(1521,13356577678601401155626),(1522,14698340507),(1523,85768416796697),(1524,792729752087707787),(1525,139100771582109),(1526,103366643679389),(1527,103366643654689),(1528,8707921672960638042284),(1529,828762948495360138),(1530,98967926202513),(1531,1058470171944280203),(1532,1040455772629491847),(1533,1085494518957334697),(1534,114363102257287),(1535,571996609764109550678333382681),(1536,9298240006267967209642),(1537,8671005660219421343883),(1538,74962256293718159898493070),(1539,1842038771873669164),(1540,123617277286611945135743031),(1541,113812004118673),(1542,9150666051479267631279),(1543,842259452384067718),(1544,123707676123293),(1545,846779546229514387),(1546,96218006110353),(1547,1058442681200525451),(1548,1058470169058599051),(1549,1914089222441812010),(1550,73148092724462484783751307),(1551,932341891634380939),(1552,1058466873409659027),(1553,1058466322848006215),(1554,1058470170803527819),(1555,986402681496125579),(1557,37783101309056862575353898),(1558,1085466478122492072),(1559,132503232192687),(1560,932356184748441735),(1561,8966135553199758000274),(1562,63145347823023719496319548222385512474),(1563,86321461862534),(1564,4243174508307478405146),(1565,14314948153214964662301),(1566,29319919523412165397839901),(1568,13577366650333239771184),(1569,117581244339748101895807014),(1570,3911169165217732329512),(1571,73450914551752541345202310),(1572,8670987648569691422859),(1573,129206173704365),(1574,1040432681274704047),(1575,1135030266232520905),(1576,1040455771153162409),(1577,1139544311555612853),(1578,9335147005214604058805),(1579,936862535235256395),(1580,34760565381074806249078826),(1581,9150566911255912357917),(1582,136345952133207),(1583,9298276025712023183453),(1584,127558852329543),(1585,846820508149126330986011484239),(1586,932341891634348167),(1587,96768164479022),(1588,1499160),(1590,108202661326189092844003375),(1591,9150233632238566301712),(1592,1049437680969285774),(1593,842269349196734606),(1594,1085496717980688557),(1595,1135036313881665675),(1596,1058473471284658290),(1597,139100906021032),(1598,833266547921584281),(1599,34155733495850322625019936),(1600,1062978719373934731),(1601,113259361722383),(1604,916146661986501892092209881143),(1605,119857237205085),(1606,98967926169768),(1607,108203104088588605979025455),(1608,1058466322579603590),(1609,136353871740985),(1610,7140022271288023457882377219178528),(1611,1094503917571096749),(1612,842273747645841542),(1614,9298122867041077305433),(1615,8486186877131357364311),(1616,91277847339953085911261201),(1617,9298276039463033053394),(1618,846779546028105862),(1619,120407261823110),(1620,1085468127255675049),(1621,102815075778694),(1622,80274080784518),(1625,8670811988390866796691),(1630,34760196392146838866886685),(1631,9334894772295631700122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133e51a8c0f0e79 0x47c3c7849b0c4d 0x133a24dc1610956 0x32c0688747024a) (w 0x282c49489728e7b 0x1d1e3f387e10fc6 0x1cea39ec73d0f1d 0x5bc3a4473b81ee)) (q (w 0xc040bc850c8e93 0x12ac0b0873c8f77 0xadc07f887a8e7b 0x2e0425749298566) (w 0x68446f877d0386 0x21ec609800892e7 0x273c4948973036a 0x1cf43c787a1135e))) (q (q (w 0x6d60b0811f0956 0x1b0448c82710f55 0x68409c87a70992 0x2407f82b7024e) (w 0x49e04c842309b6 0x1e8409380fb1505 0x111452d862308de 0x6d40688a4706d6)) (q (w 0x584255849b0f1e 0x49e50287e681f7 0x1e3c07d85ad1189 0x1eb207dc1610956) (w 0x6d63d987ab0d3a 0x11bc3d084db0e8e 0x23e40b88274888b 0x1d04391469d846e)))) (q (q (q (w 0x26406580091702 0x111421187a10e8e 0x56c34e88df0576 0x1e3c07d82cd0592) (w 0x47c255862309b6 0x1cf424d846f02c2 0x3ec090812516e2 0x3544e740fb8956)) (q (w 0xadc0d084ae888b 0x1df407b8af3028e 0x237c3c784af8f42 0x1e9a222c78f088a) (w 0x1e8422282bb036a 0x12ba0dac46f0c46 0x111606889cf11be 0x199446186050f65))) (q (q (w 0x16ec284815d03de 0x56c2d787cd0a56 0x14c20e851f1702 0x1df457381370f32) (w 0x147c37c441d91be 0x14ac0b98508895f 0x12bc20e830102b6 0xaec09082cd024a)) (q (w 0x1e3c57381b5088a 0x11bc24d873d01f6 0x1e9408f84ab02c2 0x1fc42e387ee81f7) (w 0xc240c286070c0a 0x2b0c0ad88c30e2e 0xd9c4af80f3144a 0xb3409280b11306))))) (q (q (q (q (w 0xf1423782bb0592 0x26427386d91396 0x47c07d878f1822 0x189a079c4ab02c2) (w 0x3ce3d280f3023e 0x6e439d411f8c46 0xada090c0d11032 0x1804072871f0dc6)) (q (w 0x6d62a9832d0716 0x129c1b583470241 0x1e3c08f84e70db2 0x48625580fb02c2) (w 0xc141a3c3c516b1 0x17bc1a385ae86d7 0x48446f84e706d6 0x313c079846f0f42))) (q (q (w 0x1e9406980fb023e 0x26bc2d68ae281e7 0x6ec2678a350566 0xda41ae88e281f7) (w 0xff42018304823f 0x13945e689c28243 0xcbc04d8000868f 0xf1422b845904da)) (q (w 0x242c17382ef0842 0x1ea43d8877f02ca 0x224c36b87a10f5a 0x11bc4af872f0d6a) (w 0x1df404c81f5022a 0x18941a3816111be 0x625580f30e7a 0x33406a889909dd)))) (q (q (q (w 0x3cc255800100a2 0xf8452e4001933e 0x4842278051860a 0xda41ae854d037e) (w 0x313c4cf8121094e 0x607980010202 0x494407409b8c46 0x3dc06881370012)) (q (w 0x1fa40b2878a82c3 0x1eb44ff87a685df 0x1e8421188df08de 0xcbc0df8050865f) (w 0x267c08f86210a9a 0x129c1ae83690002 0x313c07981010242 0x63d280d30136))) (q (q (w 0x2028c0990e5d 0x19ec519409b8c3e 0x1c5c1e286190b72 0x28a2079c09908de) (w 0x1ad425d80e5132a 0x11bc38b83c512be 0x3143e241018132 0x1e943d58101065f)) (q (w 0x1dfc4cf87a10002 0x1b0444d86ce8203 0x1e843d6832d0886 0x4e43d3846f0c3a) (w 0x4043d587a506ce 0x267c000809b1456 0x430f8a108203 0xe5c02b8638868f)))))) (q (q (q (q (q (w 0xda63d6873f0f9a 0x1b6c4488a8b1191 0x594288839309ee 0x1ec43bf87a70f5a) (w 0x6fc26d87a10f52 0x47c2a685490efa 0x183c09084a906ba 0x267c000846f0c3a)) (q (w 0x26c5158101068e 0x4c0b0409b8132 0xadc15a8a370e52 0x1592080c2d101ee) (w 0x1c5c1e287010846 0x47e04c87a10f56 0x47c18a80fb1799 0xcbc07940fb8f4a))) (q (q (w 0x3ce3d084e70f56 0x3ec07981010001 0xb4425184a508de 0x1e9c3bf87a5133e) (w 0x404d8a030942 0x26c4cf82d117de 0x34426740f38002 0x26c16880f311be)) (q (w 0x1c0a04dc99f0002 0x186c00040f38132 0x2182000c0d30136 0x1b3204dca59007e) (w 0x104a07dca610d02 0x26426641018132 0x48604c84c8823f 0x11620b0c09908b5)))) (q (q (q (w 0x26422b432f8132 0xdae04c84ca868f 0x105a1c5c099098d 0x26420c44038132) (w 0x105604c84148827 0xdca20bc09908b9 0x2641ba43738132 0xdc604c837086eb)) (q (w 0x1c021bbc09906ed 0x26425644198132 0x111604c86fe883b 0x26b2227c09910c9) (w 0x2644f344578132 0x116e04c883888b3 0x257a22ec0990c31 0x264413449b8132))) (q (q (w 0x128e04c87308943 0x27ba252c0991349 0x26450a44a98132 0x12b604c86c88957) (w 0x212a257c09913e1 0x26441a44bb8132 0xb6604c82d8898f 0x2482264c09913f9)) (q (w 0x26452844cb8132 0x13be04c8822899b 0x19aa284c09913a5 0x26440b451f8132) (w 0x71e04c81c68acb 0x2c522f7c099179d 0x26461546018132 0x18e604c8c348c33))))) (q (q (q (q (w 0x1c72332c09912d9 0x26461e466b8132 0x1b2604c8c588d03 0x1c2a367c0991579) (w 0x26439546db8132 0x1bfe04c8c948dc7 0x102a380c0991871 0x264447440b8132)) (q (w 0x1c2e04c89a08e07 0x318a38ec09910a5 0x2645a547238132 0x1cbe04c874a8e57) (w 0x266a398c0991059 0x2643b6473b8132 0x1d1e04c886c8e7b 0x20f2030c09900c1))) (q (q (w 0x2640ed474b8132 0x1db604c8a1e83b7 0x31fa0fcc09903f1 0x26442a47ef8132) (w 0x1b1604c86c4902f 0x752411c099112d 0x1abc20140998132 0x209e0a4876a83ab)) (q (w 0x56a204c2c50811 0x2e322e8c6f50ba2 0x1eac3b5878f058a 0x18fc264482d8f66) (w 0x10c421a86968993 0xcb40d5851e8863 0x147e0cb87f8886b 0x10a41c58aaf0d81)))) (q (q (q (w 0x20e60388ad0906b 0x153241ec1091575 0x230c24d484b86ca 0x21560038be890a7) (w 0x218602380f50251 0x1e8a432c1ab0949 0x1dac3d380d3197a 0x1dac23b87a690db)) (q (w 0x23bc09b814f028e 0x1ab4351837700a6 0x1ad40ed80e5065a 0x114417684130d52) (w 0x11e2447c53506da 0x1e9c56f876b01d2 0x1cfc1ca839100aa 0x76c0298027111e))) (q (q (w 0x1ad458c83770956 0x23bc35686a90d46 0xdb4007878f0826 0xbb42288535065a) (w 0x1ebc10d84b880ab 0x1ec2074c821107a 0x11e6216842b0cea 0x1d543d184db01d2)) (q (w 0x208435087a50186 0x33c46d80c90012 0x11e43aa40e981a6 0x34c3d184ab8186) (w 0x189430f8b2c8973 0x33c00481bf11b6 0xd1a447c0e90192 0x184419387b308ea))))))) (q (q (q (q (q (q (w 0x223c3d38ba10a9e 0x12e449586a90d6a 0x1a843d283cb01d2 0x20840df87af056e) (w 0x33c3d188db0012 0x1e92074c0d30192 0x43c43444b99256 0x223e1e5805490d3)) (q (w 0x13ac447850d0f51 0x226608f87a6912f 0x1eaa44dc8bb1315 0x11441e5805515c6) (w 0x22ee3d0800f0f1e 0x226a462c5bd0f65 0x100a44dc6950b7a 0x2b52464c7151172))) (q (q (w 0x22ec4c488e38376 0x103c007878f0f52 0x1eb245dc7a511be 0x80c28785231882) (w 0x209a291c1ff0a0e 0x1eca413c7a708f6 0x2b8430283ad091e 0x100c2a182e70b36)) (q (w 0x1b0c45c89191186 0x10ac0908b990d82 0x1ebc26a87a702a2 0x49423781390eaa) (w 0x21a433885b30576 0x6840dd81af0f56 0xae415a8125064e 0x414003895908da)))) (q (q (q (w 0x2f446f80a9014e 0x3c3c780c906ce 0x1e9c2158cbc891f 0x56c52986230ed6) (w 0x1ebc27588bb063e 0x4e446f8007000a 0x1e94007878f06ce 0x1e9c215876c8b37)) (q (w 0x16ec2e687b30c46 0xd9c09c859b0b66 0xae40d78ab30f4a 0x3c3c788df020a) (w 0x1e844d182708b37 0x246420182e71612 0x16ec2f587151172 0x1eac3d288df0b66))) (q (q (w 0x2ed465f46718f62 0x13ac44d88bb0f66 0x2c6c21686710f5e 0xae40d0859b0f62) (w 0x1e943aa8007000a 0x1e3c08288df1566 0x209a2cdc2bb001e 0x166c15a467188ea)) (q (w 0x2f41b38133091e 0x41406480a70152 0x148a247c00f0f1e 0x1ea43d886b90df6) (w 0x223c39384eb068e 0x1eac19685990796 0x68426d83cc8a47 0x1543d482010a1a))))) (q (q (q (q (w 0x48c5c287ac879b 0x9c458585911232 0x26d410081a10a16 0x643d584db09ce) (w 0x166e007878f0036 0xaac10981b50f59 0x2dec4da820102b6 0x19c400c813111be)) (q (w 0x16ec007878f06ce 0xf142dc85af0462 0x1e3c1b38671079a 0x6c2478b5f001e) (w 0x1ebc2cd88df0032 0x2d7c3bf86710a46 0x3c3c783670262 0x1d5400c87a50f56))) (q (q (w 0x6c58487a10182 0x6d646f848f0012 0x2c6c21688c90bd5 0x16bc2dd85cd0f62) (w 0x64207850d16ca 0x2c243d080c10eaa 0x237c24780090036 0x1eba1e6c1b50f66)) (q (w 0x152291c7ab112e 0x14341e687a9078a 0x2c243d085230f56 0x2400c801b11be) (w 0x103202ac48f0f4a 0x143c3d88b1b1786 0x142c30d861f0a86 0x136c27382010342)))) (q (q (q (w 0xcb40da87b300aa 0x6c0608b090f42 0x2d7c46f80090032 0x1563d287ab091e) (w 0x24b40dacb7b02b5 0x6e415c8231079b 0x2a6c007878f081b 0x123c5af88df00aa)) (q (w 0x3c3c783670262 0x12444b3892480ab 0xad4129812f08be 0x1e3c0ad82190592) (w 0x2212129c361001e 0x1eb415a84bb0aa6 0x94c0ab8213047e 0x2d7c5bd89b50406))) (q (q (w 0x2a6c00487ab0272 0x3c3c783670262 0x3040a8873f11be 0xd9c0988a9b0012) (w 0x1e9c46f800f0f1e 0xd2c17183e686c3 0xd840478ae1124a 0x1e9c21586c5136a)) (q (w 0x1d5400d8139081e 0x15454d80090182 0x3c3c783670262 0x2ff21a5c48f11be) (w 0x4c454d800909ae 0x237c007878f06ce 0x103c54d834b1486 0xd9c09888df091e)))))) (q (q (q (q (q (w 0xd2e007878f00aa 0x134c45783d71289 0x2b21b0c00f0f1e 0x1eb434c8979078a) (w 0x1b1c10988b90df6 0x10ac08f82530d82 0x80c1b087a702a2 0x2dec4da8387011e)) (q (w 0x237c1b68bfd0626 0xd9c098813916be 0x3c3c780550f56 0x2406087550696) (w 0x8543d64253891e 0x47c1ca83930e7e 0x1a6445c89b50d82 0xd9c09c88df0856))) (q (q (w 0x3043aa800f0f1e 0x1e9c4bc818286c3 0x104c43c879689a7 0x2c2c26986f71172) (w 0x18943d68219072e 0x103c5bd89b50406 0x6c3d58b5f11be 0xd843d3814f0e7e)) (q (w 0x1540988925078a 0x123c00482530f42 0x156007878f06ce 0x152129c1b90799) (w 0x2d7c46f834b081a 0x1e3c1b38131091e 0x8c40ad4055801e 0x2acc5bd892d145a)))) (q (q (q (w 0x4c402a81bb159a 0x1e3c46f836716be 0x11a202ac48f001e 0x184c61982d5024a) (w 0xd2e52c823709ce 0x54c2e5855f0a39 0x1964347870d0dba 0xc441a983f905ba)) (q (w 0x14fc2f685eb049a 0x1c5406e80df0a86 0x1ab445c864712b6 0x136c21684030d62) (w 0x9dc1448c510f62 0x21d40b882e7148a 0x56c0c2834b09da 0x1eac0618755081e))) (q (q (w 0x8dc2cc813901d2 0x123c00480430342 0x236c52c864303a6 0x154007878f019e) (w 0x1e9c4c7846881bb 0x1b04138872b0f4a 0x105435688b912b6 0x3a43d580cf11b6)) (q (w 0x4e4007878f00aa 0x17d43d840df8266 0x1e8406f8423085a 0x28e43d98385078a) (w 0x136c27f85030ed6 0xb2412f82cb02fe 0x55c12b892f12fe 0x6840dc804301ba))))) (q (q (q (q (w 0x236c11b864314b2 0x33c004800f0f1e 0x1540618755091e 0x12ac02a40dd8266) (w 0x223c47587a481bf 0x123c0678009081e 0x1e3c02a80e90f56 0xd1a0bfc7af001e)) (q (w 0xf2c19686a90d6a 0x3a43d5892b0ce2 0x936007878f00aa 0x1ea43d98815059d) (w 0x236c3d0817f049a 0x37c07484eb0f5e 0x2406e88eb0f4a 0x103c2478055019e))) (q (q (w 0x1e9a126c00f0f1e 0xb9c1c3831909ae 0x37c12683850702 0x21b206fc1330272) (w 0x1ecc15b88850c3e 0x1aa435a83470ce2 0x3c3c788db1256 0x37c02183270272)) (q (w 0x123c02a80cf0012 0x11e406e87af0796 0x93602a80c30eaa 0x20ec1bb81e909f5) (w 0x11e420186ad0d46 0x2bac3d4879709ba 0xae43be87a104e6 0x9343d285310682)))) (q (q (q (w 0x13ac06f83270086 0x236c20780dd0f5e 0x1d5424780cf0012 0x15407487ab0186) (w 0x1ea206ec00f0f1e 0x13ac0bf827315d6 0x237401d86430572 0x103c09b8073007a)) (q (w 0x3c3c788db01d2 0x123c02a80cf0012 0x5dc286405581ba 0x37e069836681bb) (w 0x7f2074c81b0f45 0x944129417f95f2 0x4cc09880d117a2 0x3c3c78bbf01be))) (q (q (w 0x1543d180d311be 0x34c4e688de8267 0x1e3c02a87a30266 0x1e8c06f8131001e) (w 0x156007878f00aa 0x1eba06fc3cb01e5 0xf2c20b41339426 0x9361ae834883d3)) (q (w 0x1eba138c1ef0ef9 0x1abc20942cb8dea 0xc46069877e859f 0x1e3a1a3c00713ad) (w 0x30bc3be434b844a 0xd861e5832e86bb 0x309a1b3c3cb0825 0xe1c28443cd80e6)))))))) (q (q (q (q (q (q (q (w 0x103600d838487f3 0x123e2d1829500a1 0x12ae2c48aaf0ded 0x180a269c47b10d5) (w 0x1abc25044ff90a6 0x148e2d2849a8a3b 0x11b2298c6a30945 0x199c251459b867e)) (q (w 0xf061e089b28b4b 0x128a2f6c4750241 0x154c27f461392b6 0x7840ee83aa89ff) (w 0xeae0368bbc83bb 0xe041c1833515d9 0x2bc11f464790ae 0x199e1d0836a8cb3))) (q (q (w 0x1692354c393023d 0x24240ed45a5865a 0x1ab64dc87a883b7 0x283c64b858b1229) (w 0x2460184630686 0x1ad606980c9019e 0x1ae621284270d2d 0x1b0e3c689530f11)) (q (w 0x1162362c4810a11 0x75425044598b7a 0x18c237ac2ed0d8f 0x24021cfc39b073e) (w 0x184c2a14727965e 0x184e5d287a48a87 0x1db641e81bf145d 0x12923c4c5bd0b45)))) (q (q (q (w 0x6f42a74815844a 0xcfc62448278686 0x43c38d892490a7 0x230420a471b800e) (w 0x21ae19f880290d3 0x6ec0fe818f10b9 0x21d60df8b5490db 0x8a46548c2d03f5)) (q (w 0x123e26e848e8453 0x1f7a442c3930cd5 0x10ac39b488f921a 0x106440384148e6f) (w 0xd9a403c051116e 0x12e43d1436785da 0x212a44bc7af0973 0x33c64c484b86b6))) (q (q (w 0x22ee0398904915f 0x1abc464c0550941 0x23ae3b187e291bf 0x1eda477c1d51191) (w 0x11e444b47238e46 0x1d543d188c90d5e 0x225e06180d3046e 0x1e843d384790fdd)) (q (w 0x1efa482c0550eaa 0x24143f488eb0dea 0x15431187a315d6 0xc27580c304e6) (w 0x8d45d581370272 0x225c3508621130e 0x22bc08480d3046e 0x1d0452a87e2846b))))) (q (q (q (q (w 0x44407f844c8d43 0x1bd60dd854a81ff 0x1ed23a0c6ab0fb1 0xdd23dfc8eb0726) (w 0x2a461947d9872e 0x160a44bc2370df2 0x100a457c30b061a 0x29444548eb8856)) (q (w 0x1f440de89009213 0x1f4603e80d31276 0x2e9a452c0031149 0xe0a0b5c15b02d6) (w 0x6421adc38506b6 0x27641e983a51066 0x31c3b2483385f6 0x334004883300c2))) (q (q (w 0x1d9605f8008818f 0x95c486c28702b5 0xe141ff8503148a 0x74c01d8043074a) (w 0x26c084864314ce 0x31c3ac80990eca 0x31e31082370846 0x95c0ad82870ea9)) (q (w 0xe141ff8503148a 0x74c01d8043074a 0xa1e04d823714ce 0xe143d182e7138d) (w 0x10401c83870e32 0xa1c15c894301fe 0x31c49c861d046e 0xae201cc6210132)))) (q (q (q (w 0x1d72063ca671286 0x28e201cc0390186 0x20cc1d2840507f6 0x8dc0668009018e) (w 0xa1e0a084c681ff 0x31c1c383b30e7e 0x8dc07f87591272 0x1e9c01c80d90c42)) (q (w 0x33c31087a70132 0xe602a86250f42 0x18342448b7513b9 0x16c45b585f10baa) (w 0x1b0444c40d9846e 0x28e41e281011172 0x3fe5e186270c1a 0x1e8c07f8adf1265))) (q (q (w 0x95c06c84e70e32 0x26a452288f90136 0x10c1c282e7121a 0xab40e981bf0076) (w 0x291411b80c7070e 0x8dc4ed809b04ae 0x139c20f86f8818f 0x56a06cc3850c56)) (q (w 0x3640b8850312fe 0x74c01d8043070a 0x31c08486431042 0x203c004409b8136) (w 0x1e8404d8938818f 0x1bc201cc039019e 0x29ac3d2409b819e 0x1eac3d487a30f5e)))))) (q (q (q (q (q (w 0x1ea424787ae81b3 0x5645bb40ff8f56 0xe96214882483a7 0x15d21fdc4290241) (w 0x6bc2d5861506be 0xadc15a846708d2 0x246a1afc61b0c3a 0x17342d74405800e)) (q (w 0x15d60d88838891f 0x217a2d5c14710c1 0x23f419e45cd85b6 0x17c623d8aa0867b) (w 0x27aa0eec1dd0de9 0x1543a5456f8ade 0x3e00784348deb 0x262221ac05508b9))) (q (q (w 0x42412946f980fa 0x1d2e003876c84a7 0xda207fc05501fd 0x1b41c0436980aa) (w 0x14ac4dd47658762 0x1862f080608edb 0x307216dc2db0cd1 0x1c412946698222)) (q (w 0x208602a8ab484a7 0x10522bbc1e10aed 0x15aa412c5bb13c2 0x1ec5bf456b8222) (w 0xbfc43c869f0336 0xc4278af09067 0x2c7458b8b2f05f6 0x200c54a83809073)))) (q (q (q (w 0x217e1618b009007 0x12b2430c21b1865 0x1b143a744ad8aa6 0x21f23a7c4c7193a) (w 0xa7c2d948798a62 0x327423a875a853f 0x103c08f836b0856 0x21f62bc89d08b67)) (q (w 0x116a0efc1df0255 0xb44267489984fe 0x2b740cd8ae8899f 0xf8411d85b891f3) (w 0x1f8409385a491fb 0x1f0a486c7d30f72 0x4023dbc7b708ea 0x2ce423647c385da))) (q (q (w 0x2eb42a7491588d2 0x237444e49198a92 0x13e244ec36d0192 0x14c2c0837f05ce) (w 0xe1c16d85cd02ca 0x189404c87a686ff 0xebc533491b8c42 0xd043378ad29243)) (q (w 0x1e8c06880cb0012 0x5143d287550856 0x14243b5846f0ce2 0x4e402a84c70d8a) (w 0x24a631087b08cdf 0x19be3be83870cdd 0x117c0a882d106bd 0x2b643d982c7011e))))) (q (q (q (q (w 0x64337801b136a 0x245fe87a703ca 0x2b62168c07d0152 0xb4408684611862) (w 0xb4603e80a90012 0x1e9c0a8866f0159 0x2b640478945113e 0x166c00c8bfd136a)) (q (w 0x1f40f2888b12d2 0x6c4a68ad8815b 0x2b41afc10d0032 0x10ac40340ad80fa) (w 0x1354233466f8f4e 0x752497c8b31116 0x24bc33741d585ce 0x32c09c87550f46))) (q (q (w 0x22cc004888b12d2 0x1eca056c055015a 0x135c168466f8cd6 0x2ff44b4801b129a) (w 0x2b403e80a90012 0xb46230840c815b 0xd7e459810b06bd 0xf1c056440d80fa)) (q (w 0x4da056c07d081a 0x2b603e80ad06be 0x89420b863f0551 0x218425242a98796) (w 0x151c3c782a90f5e 0x80442e87a30342 0xc9c004801901a2 0x2b43d282c7128e)))) (q (q (q (w 0x1dfc09b80e51212 0x153a154c07d0fa2 0xfc0c98ad50a06 0xaa400d80090082) (w 0x1f409b89090fa2 0xd7e067889c8553 0x1cfc09f876b0272 0x41435f413f8f4e)) (q (w 0x384445440d90ba 0x126624c838a81c3 0x1e9a252c3c50829 0xe4c3cd41038206) (w 0xd1437884668d7f 0x1bc642483dd135e 0xd461b88351095d 0x11f23cdc1451325))) (q (q (w 0xe3e090811f071e 0x3ea424c51d1255 0xa2c36140fb844a 0x15c10486da8d87) (w 0x218600187068db7 0x1eb43d48a9d0f61 0x128c35183769257 0x76e41481da86ef)) (q (w 0x2072414c1ab0dc5 0x207617387970a5a 0x2722497c3d11481 0xbf44508383007a) (w 0x1cfc3e6869285fb 0x11dc38446938f5a 0x1c2620c84c717b6 0x24ce0d4805905b5))))))) (q (q (q (q (q (q (w 0xd3e1a783570a79 0xd5e0c6818709ed 0x1e9a29ec4e50155 0x131a4a9c75517ce) (w 0x74430495f8852 0x218603e820115aa 0x239a2e6c1ab0b99 0x30545e280c1017a)) (q (w 0x259e083859a91cf 0x25b63d088dd07c6 0x25ce02a8b6506ed 0x145c172881d06ed) (w 0x139457586e50c7a 0x11b4193881b12e6 0x2445983e307aa 0x154032805f00d6))) (q (q (w 0x16e21bbc36d00a6 0x14c4b98b2f13ae 0x145e22f832712da 0x145c23683e3144d) (w 0x5c28689728a2f 0xc9c1f18009002a 0x14c28b846908ce 0x241c3d3451792da)) (q (w 0x1a9436b8bc109ea 0x1ea45b284a100a2 0xc28b84db09ca 0x1543be800511ba) (w 0x1e8c032873f00ee 0x16e631287a680cb 0x12843d686a51782 0x1543be87a310f2)))) (q (q (q (w 0x18f45b187a88c7b 0x22cc00a801700ee 0x25b41bb873f00a6 0x13944a785168c7b) (w 0x1984241824a8a2f 0x123434d85510ed6 0x1e9c43f83330a9a 0xe341c880250076)) (q (w 0xdd43e18009072a 0x1abc1e283e308de 0x11b4234871f0d4a 0x25cc1938aaf0942) (w 0x19428b87a916ca 0x166402987a30c7a 0x1cfc22880550a6a 0x206a032c96d06ee))) (q (q (w 0x19400988b3172e 0xcce43d8ab280cb 0x138c3698c0704d5 0x19ec251883b09ee) (w 0xebc3e6437588ba 0x144464743778762 0x15240d2854e871b 0xbec1a18ad2834b)) (q (w 0x17cc54643919392 0xc5417244838a0a 0x11d441a4315959e 0x145e02a84c689c7) (w 0x25a43aa454f8852 0xf642488a4c8be7 0x189428b87a68c7b 0x18943d38a71070e))))) (q (q (q (q (w 0x131a34dc6210f62 0x1e8a263c05514e2 0x1f0e3d2881b09c6 0x2e0402a8b7101f2) (w 0x2431e87c2903b 0x1f0e02a8b81103a 0x20d440ec0c50f45 0x1dac31d813d0eaa)) (q (w 0xe1c1de83b70f86 0x18843d886250f4e 0x4e402a861d0f66 0x11a42378834827b) (w 0xf43d184e30f4a 0x15407a865f018a 0x5043aa80bd167e 0x4e409e873f0206))) (q (q (w 0x1ec431287a7070e 0x4f630e87b30c42 0x1a6a1dbc4c70f61 0x257c3d144c7827a) (w 0x1e9c1c38055098e 0x4f431087b10c4a 0x2ec12e812c827b 0xa1a096c007008e)) (q (w 0x4c4c9425d872a 0x1eb43e68978850f 0xc0028be0898f 0x1f0e19b899c8d37) (w 0x24f2483c6af0829 0x10743d6493d8026 0x15a220ec7a70e7e 0xd0c55645698006)))) (q (q (q (w 0x259e0548966929f 0x1d600180751445 0xce40248a670089 0x1dc2022c0631286) (w 0x255a031c46f08d2 0x10415b477182ae 0x18464748ab10c22 0x141a4abc9af0f45)) (q (w 0x5e459781ff0b22 0x119c30589ca92db 0x2ac1f186e50b5e 0x260e65189ae8c17) (w 0x30124c4c0191661 0x24a4c5cb2f02f2 0x14ca4cac507033a 0x255a0cfc323033e))) (q (q (w 0x152a191c4230852 0x77460049579716 0x2c3420f8a5683bb 0x94c0dc8ac69337) (w 0x6458e499f97a2 0xd6c17249a1962e 0x1e403988189347 0x32c458484f909e)) (q (w 0xf741ea88b181a2 0x26a65c08818934b 0x17d24d1c2fb1345 0x327c3ef429f853e) (w 0x37400d8aea935b 0x2d7442e49af82ee 0x208a4ddccb30326 0x53c60a48238856)))))) (q (q (q (q (q (w 0x271e1168c329387 0x27263f08b690f71 0x2c9a0eec1bb03b9 0x10a439549cd82f2) (w 0x214e4298a968e57 0x273e17684290805 0x2e424e9c0f50d4d 0x9fc13549d580ee)) (q (w 0x1b161c986c493b7 0x1c1a4eec42d0805 0x2f2a4efc3850086 0xc1e183862b0086) (w 0x1860ba817700c1 0x29f24f0c2f515dd 0x23c3b849e78746 0x27be03e8aea93d7))) (q (q (w 0x27c606488d31201 0x27c64f881bd1275 0x1df2298c5310fb1 0x2cbc4eb49f193e2) (w 0x27f64f884eb0076 0x5dc501c0d315d5 0x16241c38abe940b 0x220c5028aaf0dee)) (q (w 0x13b402a82630bc2 0x27c427588810a1e 0x1df40bb81ff0406 0x261450148838006) (w 0x220c0498a038b26 0x7fc56c80030086 0x22040bb824113fa 0x9063be89f109d6)))) (q (q (q (w 0x9645e88b511369 0x9040d782ab055e 0x9063be89f109d6 0x2d6c00482571949) (w 0x2fc24442578372 0x280a05fc1c50012 0x265405f87cf0086 0x6c62882571102)) (q (w 0x13ac06e82410f06 0x2fe3be817713e2 0x5dc1428c8d17bd 0x13ac120878318a2) (w 0x2fe05f877d13e2 0x1df405f80711201 0x27c427587271272 0x100a05fc77d017e))) (q (q (w 0x8b461740dd978e 0x1df2120c783189a 0x154298425797ba 0x154c25d42ab85ce) (w 0x186c2fa87b30846 0xe8409f895f0f62 0x122639f80550f4e 0x299c30f83870cdd)) (q (w 0x1e8417d87a30912 0x6c4eb85a90556 0x66c0cb88ff0f06 0x1543d6821916a2) (w 0x1cfc05f89f10f56 0x7fc101890103a2 0xaae3be817704ae 0x4e41c382e70a01))))) (q (q (q (q (w 0x1a9c4c282c71242 0x1d5438c87a3085a 0x2f2225dc043007e 0x1541ca814112be) (w 0x1cfc25d87a10b72 0xa0c3aa86210f62 0xaac109815b0482 0x95c0ff890103a2)) (q (w 0x24ec3be80bf02ee 0x9060cb8c7c8283 0x66c47f81d50941 0x2fc02a87830dd2) (w 0x1df40bb81ff1202 0x150c1b7840283ab 0x2bac25084db0d5e 0x65c10c84bb0f42))) (q (q (w 0x30c3aa842d03aa 0x7440d087ab00aa 0x5dc49d800303fe 0x1df40a080531202) (w 0x8620eac7a313e2 0x122433b42578c42 0x16a42d68623053e 0x65c3a487ad0f06)) (q (w 0x95c5a88bd90336 0xc0dc81d50f62 0x27c43d587a31276 0x80c48081d1017e) (w 0x5dc0a0805303fe 0x3720a0c0d30efa 0x10b425087310d5e 0x1d543d880d30f46)))) (q (q (q (w 0x1e0c13b8241050a 0x834108815b045a 0x50405f877d00aa 0x2fc0bb8bde817f) (w 0x19b43d340bf8efa 0x37602a87a312be 0x232422d86af1049 0x15406987a3085a)) (q (w 0x1ec413782770eaa 0x2cc09c80dc8283 0x1394536894b070e 0xfec3d340dd81a6) (w 0x74608d88910cda 0x199446480e5022e 0x2fc06e87ab10ca 0x1dac06987a30f1e))) (q (q (w 0x3940e840dd9702 0x1eac43286651192 0x45c33241d18f1e 0x1eac0e8811790ca) (w 0x2e043b580dd188e 0x33c3c78171017e 0x5a206ec0d30f46 0x10540f8800d013a)) (q (w 0x117435788bd0806 0x1eac0d588651192 0x1541318c471906 0x5c40c280bf09da) (w 0x150a006c7a30f1e 0xe14286832709b6 0x2324357840305ce 0x187c1e141698356))))))))) (q (q (q (q (q (q (q (q (w 0x4f42968bf106ca 0x2d9c2728a6d0d6a 0x3403981690f56 0x2fc0f2805501ba) (w 0x33c3c7817102aa 0x1e8c3aa842d004a 0x2cdc13a821b01a6 0x5c43d88141148a)) (q (w 0x188430c87ac801b 0x6ac30d87b309b6 0x1e3c3b684e50f56 0x2fc0aa800d0d3a) (w 0x37621688ee801b 0x169a09ec0ed0ed5 0x18a433082210792 0x159c37986ed0dde))) (q (q (w 0x2c0e5818b0afe 0x7c4367830d0056 0x20ec22e88bd17ae 0xd4c24d87050946) (w 0x1df2005c4dd0a86 0xb142b2414183f6 0x5c62de84fe82d3 0x71a0c2c4dd1415)) (q (w 0x114c29141cb858a 0x16f411285650e02 0x7565b187ae83a3 0x3d42d584070259) (w 0xb941798a8e825b 0x2c0c3d741f190ae 0x20544f2852283f7 0x10b43ed4211844a)))) (q (q (q (w 0x100c20983cb0eb6 0x1f8c43187408443 0x9be24584668483 0x2dba13ac52f0b2d) (w 0xa0e1e284db0b3e 0x1a9a14fc3c5120d 0xe5c36d42ab8216 0xc3633d845c85e7)) (q (w 0x21b40da435384da 0x1eba0dac1bb1592 0x1834010436f94fe 0x2ac2d883ff1506) (w 0x5c43d640ab8476 0x38a0b8c7b30f56 0x38e0cf8533033a 0x1eb20cec9030f1d))) (q (q (w 0x175c455419f8d5a 0x15c3c043c9941a 0x23a43d740578e42 0xf761ee87ae880f) (w 0x1eba116c22d0f5d 0x8cc3d742318462 0x12262ea87ae8467 0x1eba25dc5b10f5d)) (q (w 0x16642ec44e58b5e 0x14b62cc85dc8a03 0x13aa297c87b0f5d 0x16a43d744eb8b32) (w 0x159e2d687ae8a63 0x1eba11fc599047d 0xf5c3d743d387a6 0xf6e1ed87ae87af))))) (q (q (q (q (w 0xfaa1f3c59907cd 0xf8c3d743eb8b32 0xf861f087ae87c7 0x1eba11bc2370f5d) (w 0x8ec3d7459f8b9e 0x8e611c87ae8477 0x13a22d4c9770f5d 0x1b943d744e98b32)) (q (w 0x16b64e587ae8b57 0x1eba2d7c7290f5d 0x1b643d745b1941a 0xffe1ff87ae8b9f) (w 0x20022eaca0f0f5d 0x29ec3d745d78b32 0x177655287ae8bb3 0xfa2330cacb0f5d))) (q (q (w 0x2c1c3d743e98b32 0x19de58287ae8cdf 0x1eba34ec9f30f5d 0x166454d46ad95ce) (w 0x1b6654187ae8d6b 0x1eba36dc9550f5d 0x16d43d746e5937e 0x1ba652b87ae8b6b)) (q (w 0x1eba376c9c50f5d 0x2ca43d746ef92fe 0x101620287ae8de7 0x1eba382c9bd0f5d) (w 0x314c3d7472198aa 0x1ca661987ae8e4f 0x293a3a0cab10f5d 0x325c3d747498b32)))) (q (q (q (w 0x1e062cc88468edb 0x15ba3c1c8ab0f5d 0x16643fc456f8b32 0x19a62cc86688f9f) (w 0x1eba37ac5990de9 0x166414745d38ba6 0x1fe62cc8986851f 0x1eba000c0010f5d)) (q (w 0x48c3d747758eea 0x134e26987ae8247 0x1eba3ccc7990f5d 0x190c3d74801943a) (w 0x147e2cc851e8c87 0x1eba412c5991485 0x123c3d745d18ba2 0x211e47987ae891f))) (q (q (w 0x1d2a42bcb670f5d 0xe43d7474b8b32 0x3662cc80d88073 0x28c207fc59901fd) (w 0x16640e948638b32 0x21ee53c87ae83a7 0x76a440c5991229 0x133c3d741db8b32)) (q (w 0x1bc637887ae899f 0x1eba441c599125d 0x18443d748ab91fa 0x23a64e387ae8c23) (w 0x1eba29ec53d0f5d 0x1943d74315862a 0x23ce4cd87ae80cb 0x1962199c3330f5d)))))) (q (q (q (q (q (w 0x260c3d745998b32 0x23f64d287ae8cb3 0x1eba44bc8970f5d 0x343d7460b8c16) (w 0x2ae05587ae801b 0x9c21e4c3c90f5d 0x316c3f242718ffa 0x1b6446c82b68f5f)) (q (w 0x15423d8b6891ff 0x2abc360841c922b 0x2e3c068899e9243 0x114428492f9036) (w 0x19ac4d483871206 0x1e3c3d987ad0432 0x80c00187ab125e 0xa9a022c15902ae))) (q (q (w 0x3b423d82c50c72 0xe5416b87a08c73 0x19c43d3836b070e 0x18e43b589d30292) (w 0x1b0438f86bb0d0a 0x2e0c55784a10936 0x1cfc335c92f0f1e 0x2e0c3d28045042a)) (q (w 0x1163d587b3125e 0x214611286211041 0x18841008b1b12e1 0x1c43c788510dda) (w 0x2e0c0288893018a 0x270c3d346ed925e 0x1bb43d68219110a 0x11445980ad0f42)))) (q (q (q (w 0x1ecc5c1815702b2 0x80c00187ab125e 0x17bc37687ac808b 0x24bc5c180ad0f42) (w 0x1e92376c2030f56 0x2fd439f86ed0cd6 0x1163d587b3008a 0x1e943d685530b49)) (q (w 0x89458d85a90c42 0x144449826d04d6 0x10c0ae87190f42 0x21540fe81ff0342) (w 0x1ecc5c180c5008a 0x1c43d5892f0f1e 0x16a61ca8508808b 0x1b32022c0451035))) (q (q (w 0x135458844c98992 0x11a4236854d07fa 0x1dac36687a5068a 0x6f4497878f0f66) (w 0xd14595846889ab 0xe541c887a08cd7 0x19c42f6836b0846 0x1cfc3d3866b0f4a)) (q (w 0x4c426a8b810292 0x6f403880030f66 0x394204876a8723 0x1a141c886a713a6) (w 0x9b433c86731122 0x24bc3c787b3044a 0xe4640d819302ba 0x206c1c88a8118ed))))) (q (q (q (q (w 0x1164978b83008a 0xc03881bd15a9 0x10262d487a08723 0x135625184dd1835) (w 0x16a63e984290fb5 0x1eac3d085f10ed5 0x1dfc11280fe8be3 0x19ce0688c368cd7)) (q (w 0x1ea43d58c8f0efd 0x1b3611288648cf3 0x1bb65d185bb08b5 0x5a238cc0ed01bd) (w 0x28c1f348518902 0x2156360811e8147 0xb4a432cc610805 0x86c5d142d383b2))) (q (q (w 0xbf41e980b892ab 0x77436f42fd8842 0x25de54081dc92e3 0x254a4bfc4750a11) (w 0x1542274983818a 0x257c3d78778930f 0x6c460f47af8a12 0x4f609e87a4932b)) (q (w 0x3b63bc80ed0fb5 0x181a3bcc0550f5d 0xe641c545618ac2 0x269604388769337) (w 0x1082339c0cb0ce5 0xc860488ae50642 0x55c0be88d3182d 0x15343d549a98012)))) (q (q (q (w 0x161c1b985510a76 0x22f437b86a503da 0x15422e8aaf0942 0xe5c3be857b0f9a) (w 0xf401d805f0e7e 0x237446980130012 0x29c0fd453b80a6 0x16ec4aa41fb8cde)) (q (w 0x40c284890c8cdf 0x26d622686a100aa 0x1062120c7630481 0x111220cc5090f7e) (w 0x21243ee87db04fe 0x1d8e424875a8a13 0x14263b185090efd 0x1b043b1c055155d))) (q (q (w 0x1ad24dfc121137b 0x5e449149c58212 0x13aa491c00502b6 0x1cdc3a249c790ba) (w 0x1d164c580088e6f 0x106622684191219 0x1e941e586990f4d 0x272e1e58698921b)) (q (w 0x2fca4f8cc5f0fc9 0x26ec0c988f7020a 0x186c60684eb0376 0x2247bc61d02ee) (w 0x27ce0dd89bb939a 0x1d164f984eb0e89 0x2aca4f7c9ef1809 0x27bc27589f393ae))))))) (q (q (q (q (q (q (w 0x27143a28005020a 0x1df430d861d11ee 0x2463d880e8e8b 0x27143a2816f02f2) (w 0x1ee23a2c77d11ee 0x1134309437386e6 0x23c4c28327015a 0x164410c814f14be)) (q (w 0x66c17381051212 0x7fc283850d0012 0x13ac5fc807d1176 0xde40f98afe8b23) (w 0x176c4c78125009e 0x21641ea846d16a6 0x2f40088909000e 0x1f408280a902de))) (q (q (w 0x13e16784a08023 0x275c00887a50796 0x13ac5fc8055000e 0x2714004401185ce) (w 0x16442758bf90022 0x251c2c989ea8023 0x1e9a092cae1121e 0x121c31e81390e9e)) (q (w 0x2f448480a912b2 0xb9409280090e0e 0xd6c638831d070e 0x2fe4008850515c2) (w 0x4602a807d09d6 0x240ad81051591 0x6ec43689c5139a 0x24ea008c07d0022)))) (q (q (q (w 0x1e8a092c1771176 0x27ca008c1250022 0x2bac2758009020a 0x1d1403880770022) (w 0x7ce46d8ac8824b 0x1e943b5847b0ac9 0x7cc0ad42cf8f66 0x1dc092816f03ee)) (q (w 0x7ce46a8b1a824b 0x251455980a91049 0x11ec3d2810d0ad6 0x1ec43b5856508de) (w 0xab44dd431d8f66 0xc72156c1050212 0x15415d82c904a2 0x2fec49042518022))) (q (q (w 0x56c3ac886d09d6 0xb5456f8147028a 0xab409b813904a2 0x5c43d8425180aa) (w 0x21d440789ba82e3 0x9ac3c642d58376 0x14440988930bd2 0x140417089c10a1e)) (q (w 0x28414982610b76 0x7cc00480bd045e 0x57416a84eb00aa 0x12d43c340a182f2) (w 0x2abc44986c104da 0x5340a5821b00a2 0x2cd41588139028a 0x2840dc81090d4e))))) (q (q (q (q (w 0x28602a87a302ba 0x1d640f9cb6d0d8d 0x13ac02a87a312d2 0x8be10081b905aa) (w 0x86c2ed8b6d0441 0x2c6c0f9828b089e 0x7ce3d18051116e 0x7cc060814d1955)) (q (w 0xb542758055045e 0x2ed40ad40a18142 0xb5427580a103e7 0x1d14092801104a2) (w 0x445988aea8143 0x52c12b422f89d6 0x243c08486a7166a 0x26d40a5841884a3))) (q (q (w 0x31c0d086230592 0x4e402a88db1592 0x2a9c09b89250c42 0x8bc0bc825111b6) (w 0x44275831f02b6 0x56c1568ac8818f 0x31c0dd886d05aa 0x31e09287450142)) (q (w 0x31c0bb89c7135d 0x1df43a28011024a 0x31e4be87b28023 0x1c0406f85fd0a45) (w 0x1352092c2250796 0x1fe41f5422f8aa6 0x1052128c36d0072 0xf5c17242578a3a)))) (q (q (q (w 0x24f41ad84eb109a 0x986009850d129a 0x4a601b80410251 0x1ec2145c055009d) (w 0x1e3a149c7a712be 0xff402640c7818e 0x135c4a3404d85c6 0x2a4068841f0012)) (q (w 0x222c1688008855b 0xab41f584d710b6 0x1f405c83fd0152 0x6ec11e86da855b) (w 0xb1c38387710a8e 0x2a9c00d8c650402 0xac603e80a90012 0x80411e85030db5))) (q (q (w 0x260401f88a50ee2 0x222c1588109128e 0x2a430f862309ae 0xf4c03e83af0762) (w 0xab605c82ad07ae 0xac655786f71255 0x44e08988dd026d 0x19ec20b878504d5)) (q (w 0x2c6c250845d0d76 0xd3400481d50182 0x39409a8385064e 0x188c4a38113009a) (w 0xec405483c50efe 0xab43be84010746 0x2e41eb836d00aa 0x1344a38aa6809b)))))) (q (q (q (q (q (w 0xb9c027404d89ae 0xf1402a804d0227 0x13605c83d30f46 0xe1400981350f31) (w 0x104c1738947069a 0xf1402a84a10d5e 0x1774158413587ae 0x4d446580090036)) (q (w 0x1e8c02684d70c46 0xea41c380a907a6 0x2e41bb83a3075e 0x13602a82ad0efa) (w 0x2dc4068810d07d5 0x2a446580090152 0x1e3a09ac4d7009a 0x22156c7c511e2))) (q (q (w 0x30406283eb10b6 0x2a422e867b055a 0x4d43bf862300aa 0x13605c83fd009a) (w 0xe0c09b841f1061 0x24f450b80731286 0x1ec2026c04d0152 0xb9c06ec75501ba)) (q (w 0x240398383026b 0x30c05486230f46 0xab602680d3019e 0x1e8c0048135128d) (w 0x34c156862309ae 0x2a402680c3019e 0x4d61e383e4809b 0x1eca156c5b30f4d)))) (q (q (q (w 0x1eac3d6878f095a 0xac64a983870f4e 0x1dac158861b0525 0x9441c380551792) (w 0x2e044a980a901a6 0x2eb2128c0c3009a 0x1a742ea8721001a 0xd0c60183eb0e82)) (q (w 0x2a40698251049e 0x2152006c0c3074e 0x186c06e42519172 0x1e92158c0c31792) (w 0xab43608895065e 0x251c17382b1089a 0x3407281310216 0x1341e28b8112a6))) (q (q (w 0x361c38bc90186 0x245c1f2810b0269 0x34c02680a9001a 0x4c60fc87a6801b) (w 0x3649d80730019 0x4d608f88c10201 0x2f241e281130705 0x24ec006807300aa)) (q (w 0x1cdc434811e801b 0xf141c383b3147a 0x113452f874c83f3 0x40445c86c10242) (w 0x187409c86211786 0x250c1c1813705ce 0x1341e281f9079a 0x1cc0068bc90186))))) (q (q (q (q (w 0x7c41141219276 0xc9c1a087a50c3a 0xb9c09a401f878a 0x7c1c08385070e) (w 0x20451e87550856 0xf1449d80730242 0x345e480c3009a 0x7e1e2828a801b)) (q (w 0x36026800d0f4d 0x1e9a090c45f0521 0xe1c1284135809a 0x186c40f87b283f3) (w 0xe1c3d283b700aa 0x107c40d83830682 0x237409a8327078a 0x24f2128c0a906da))) (q (q (w 0x35c215869903f2 0xf143aa82510f46 0x4d609a800d0152 0x2cf20fccad50ef9) (w 0x1df2128c9790daa 0xcd41f240ad815a 0x2a44d3429185c6 0x1eba156c1350182)) (q (w 0xfe422684c10c36 0x1abc1738415116a 0x154250804f0f4e 0x13409b8145078a) (w 0xd3402080730f46 0x2a409a80c50522 0x2a40608b23055a 0x5144e9404f826a)))) (q (q (q (w 0x1e8c173801e826b 0x249c1c2401f883e 0x7e027801f0152 0x14341f58a810699) (w 0x34455380a904c2 0x1e400d835b070a 0x36c3ad404f942e 0x224c20a841704d6)) (q (w 0x128402886af0d76 0x4dc07287a902ca 0x8043be813900aa 0xf142738547129a) (w 0x113a100c385064e 0xffc3aa821b01b6 0x3400f877f00aa 0xf1402a82570182))) (q (q (w 0x3441f283eb0f46 0x118409b42578152 0x1e8c027820104ae 0x6c06880c1070a) (w 0x4e45538a1700f2 0x13e006801f0efe 0x7c442184010251 0xd6c51e8953075a)) (q (w 0x2cd420f83850706 0x7c09c800d009a 0x251a006c04f00e6 0xf1402a81130272) (w 0x3406287a3009e 0xe84128400d803e 0x117402b8af4803f 0x154284404d8d9e)))))))) (q (q (q (q (q (q (q (w 0xb8c19d85d6809f 0x18a415e8c3a80af 0x89407580e70cca 0x3ae0af81630d9a) (w 0x291c089c00d13b1 0x1a7c2ca891e8253 0x2c45d141f180f6 0xbec53181908163)) (q (w 0x214a0c8c33f0226 0x21ac24942019502 0x44c330883884a3 0x23e40ad42579502) (w 0x25dc0dd86f316ae 0x275c42342619502 0x2a045fc8827001a 0xab64f383d08523))) (q (q (w 0x2bea0ffc21303fd 0x5d60ba8bf7107e 0xac617083e50b61 0x188c24185dd15e2) (w 0x140ea8a810c4a 0x2bc2168c61f0006 0x189430f848318ee 0xb445408b0d03aa)) (q (w 0x152c0fb838285ab 0x1a7416583490c12 0x14cc4f182df05c2 0x1894311861f18ee) (w 0x2c340ea8c79032a 0xb5616a82d11502 0x188c2ee82e10b61 0x2dbc12a856d0ae2)))) (q (q (q (w 0x31e40ca8a8109ca 0x177212ac40703aa 0x23a40ad86230ada 0x65454082e107a6) (w 0xb5412a81d518f2 0x9cc30484ba84ab 0x9541728bbb0a52 0x75454084071686)) (q (w 0x95600382d518f2 0x2eec29982df0d39 0x8b4382872707fe 0x95402185d51232) (w 0x75463c81951502 0x187c36d422d85aa 0x240e0823902b2 0x2a045468af1112e))) (q (q (w 0x75416a817705a2 0x9563118625045a 0xc761ff82390011 0x2eec17e86090595) (w 0x1d045a18349062a 0xc743118255080e 0x31e416882d5045a 0x188c2d8422d9502)) (q (w 0xd2400383e50c3e 0x1d0417282f505f2 0x9561168a811686 0x7400483430dc9) (w 0x15e40aa80930a66 0xf6c1e986251502 0x8b45a18741080e 0x188c540825505c2))))) (q (q (q (q (w 0x9cc4b886e8803b 0x15e40aa80930a66 0xb845a184070c4a 0x188c540825507fe) (w 0x5545d8401d803a 0x18942bc86e703fa 0x1c11c834906f6 0x2d0c3a08407003a)) (q (w 0x9541ff82e1045a 0x7630f86231502 0x220fec2f514c9 0x16c45db830107c2) (w 0x7f44e882df0c46 0x10c30f822d1502 0x1cb20fec01d0baa 0x8e41198bb303e6))) (q (q (w 0xbfc2d780090c46 0xffc4e8862506f6 0x10c0fe82e105c6 0x741168a810baa) (w 0x7f6312869c83e7 0x7cc2a2861f05c6 0x107c5db4233803a 0x187c11686230b62)) (q (w 0xb7c0fe42558466 0x740f985450c3e 0x55c31185de83fb 0x7dc3e1889702fa) (w 0xd9453682ff0c3e 0x2a0417d82cb05ca 0x8b40fe82551006 0x8cc00e81f30a8a)))) (q (q (q (w 0x55c29585de83ef 0xb442e8809285a3 0xbec0fb82cb0a0e 0x7f417282551436) (w 0x187c0f981d70466 0x76540822d003a 0x262049c16f03fd 0x33c61b41d7819e)) (q (w 0x322c4f441f38192 0xcb4228876b05b2 0x14d40d585f10f66 0x83447041f786da) (w 0xcfc55589b083fb 0x237c20a41ff93ea 0x8b63cb8402841b 0x18a2119ca810db5))) (q (q (w 0x315a02cc05b00b2 0x242a12ac161070e 0xbb447742cb85ce 0xf24244878285a3) (w 0x86c2dd84ba85ab 0xb8602a830c85b3 0x2e8a17cc9ad0f91 0x10a408f42fd8b3e)) (q (w 0xc76215811e861b 0x8ac5ea432f872a 0x6418081d48457 0xcd602a881e8603) (w 0x1d221a6c2fb1519 0x2cb21adc2cd036e 0x6fc3a08a810082 0xdde02a849a8083)))))) (q (q (q (q (q (w 0x119c02b83d905c9 0x26f41b540578922 0x37e02a80de86f3 0x276a1bdc1471829) (w 0x116a1d1c05502ca 0x1540f743a780aa 0x7b602a81ec83df 0x9a20f5c05503d5)) (q (w 0x154135426980aa 0x99e02a826684d7 0x1112136c05504d9 0x15447243a980aa) (w 0xebe02a8456875b 0x1421dbc05513fd 0x154251405180aa 0xf2602a8716878f))) (q (q (w 0x20ba1e6c0550e65 0x15426543d580aa 0xf8602a84cc87b3 0x1592014c0550051) (w 0x1542f743eb80aa 0xff602a86c887f3 0x12ca209c0550d9d 0x154205441780aa)) (q (w 0x106602a87028817 0x1c72222c0550e15 0x154398444f80aa 0x116e02a873a88af) (w 0x1fba22ec0550e79 0x15440b445f80aa 0x122602a8b488907 0x2ffa249c0551411)))) (q (q (q (w 0x154079449b80aa 0x128602a883481e7 0x150a251c05509fd 0x1542d244ad80aa) (w 0x130602a88068967 0x21e2265c0550a45 0x15438444cd80aa 0x76e02a81da89cb)) (q (w 0x2dca27fc0551131 0x1544e4450180aa 0x138e02a84e28a0b 0x692255c0550955) (w 0x15412e41a580aa 0xdd602a837484bb 0x2212283c0550d89 0x1540e8450980aa))) (q (q (w 0x2e02a800a83a3 0x9c2108c0550421 0x154167427180aa 0xa4e02a8292859f) (w 0x2142026c0550099 0x154204451d80aa 0x8be02a822e8813 0x21220b4c05502d1)) (q (w 0x1544bf452380aa 0x14ce02a87188a57 0x1bb226ac05509a9 0x15449b454380aa) (w 0xd4e02a83528acb 0x4920b8c05502e1 0x1544ed412580aa 0x15ae084899e80ab))))) (q (q (q (q (w 0xbbc21a867b04d5 0x1df2177c78b0efa 0x19bc4c3456d925e 0x41436c4591874e) (w 0x16560df86108b27 0x6d21adc15906b5 0xc2b5440d881a 0x11613180448ad7)) (q (w 0x11b2050c92f0141 0xd061a0810b001a 0x60228fc51f0431 0x1c043bf418182aa) (w 0xe1c1bc45a58f1e 0xd0461080088b5f 0x175622f87f68ba3 0x7ea2ebc3dd08cd))) (q (q (w 0x68437145dd9156 0x23242ce89068bdf 0x13fe13f84ff130e 0x104c37b84f10b09) (w 0x19c3bb459d8ec6 0xa8c01682a480cf 0xa9629c87aa805b 0x2229cc0190011)) (q (w 0x17c63e580c11212 0xbf2304ca810dd1 0x16f420b42fd87b6 0xa9c31f83608c23) (w 0xd862a984b2854f 0x6060e2818115b1 0x2c4a0e2c1bd1901 0x42c03881e30c1e)))) (q (q (q (w 0x78e51081c5068a 0x1ec2259c4f10b45 0x2dc17244f1859e 0x183e0b2826a816f) (w 0x26ca309c8330ef9 0x1daa0fac43903ea 0x2cec13540fb81f6 0x18fe54086de8c7b)) (q (w 0x168a330c15d04d9 0x3a337ca85188a 0x1eb43d287ab072e 0x14c46e878f0e7e) (w 0x4ec3b5400f8f9a 0x2b643be469d8e7e 0x4ec3b7873e8d3f 0x1dac00480c50eaa))) (q (q (w 0x4ee09c80cb01a2 0x2424689ab08d1 0x32c06888b10276 0x1dbc51e413b8272) (w 0x4ec40d80c50272 0x7de0fb87aa8277 0x44a353c0c70e01 0x86c33246c58846)) (q (w 0x1b2633989828d8f 0x24404a81990045 0x1b240628a3c8047 0x25634e87548123) (w 0xe5c0d24199818a 0xf4007888309d2 0x1ff400087a11906 0x274c3e5865f0efa))))))) (q (q (q (q (q (w 0x34439f87ad0012 0x66456181390196 0x4e41e8862509b2 0x3d402581f48003) (w 0x32c26c80090882 0x40688139093e 0x18941e040018332 0x197c01884d1018a)) (q (w 0x4e440d80f50f96 0x24409d81990002 0x1ec40b487b28003 0xc12007c78f0ed6) (w 0x4f42d283d3003a 0xefc09d819d0f1e 0x2e0406389110776 0xed41e8861f01a6))) (q (q (w 0xc604880011036 0x263c39280330045 0x8a019c05f09b2 0xcc21e83d10092) (w 0x34430f80c51702 0xc2019c13900be 0x440d80330762 0x1df2000c13b0122)) (q (w 0x8543be403180de 0xf629d87ac8067 0x4e40658109026e 0x244312881b0002) (w 0x12602c862e8003 0x4b2011c3210045 0x106c01181470892 0x11c02f8003028e)))) (q (q (q (w 0x7243034023818a 0x160c2c28153098a 0x171451f85c70d1e 0x12842fc8582808f) (w 0x9e42f38047073a 0x230c37b871504fa 0x10a41bb876308ae 0x1a417f8ab6808f)) (q (w 0x66c285404b8006 0x24243be4059831e 0xb0c2b082dc80d3 0x1be140867d0cfe) (w 0x1bc12382490c09 0x172c122898680df 0x7aa048c68f0e1e 0x1df2096c189030e))) (q (q (w 0x6bc3be413b841e 0x61e17682f882d3 0x1df20c7cb7b0ef9 0x86c141419990da) (w 0x66e0b28c6d04da 0x12220d2c98b0ef9 0xa7c2c841af8bee 0x6d43be41c99192)) (q (w 0x1e8416887a8836b 0x83e130877c83eb 0xeda10ac15d04d5 0x1eb43d087b308ea) (w 0x22dc2918722848b 0x2e6c3be424780a2 0x8941e587928493 0x12d2130c5a30b42))))) (q (q (w 0x10a41d64281937a 0xa7e237846a8507 0x102a16ec39d0a2d 0x144402343058852) (w 0xc8616f8302808f 0x1f021d8c8a30a2d 0x14243d043b58792 0x110c1fd87c08777)) (q (w 0xf0636287a2877f 0xd0c474876d02b5 0x31e21e8ca81000e 0xffc17282f50a4a) (w 0x44c1e880090472 0x265c0bd8a1b062a 0x17b9502 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(5,2515303550009019421672902249234470),(6,1728719),(7,9298276008122253205596),(8,8523359635189950996526),(14,1058472921126355058),(15,309519165923789312967666040849),(16,1135043461982617789),(17,977399327176663179),(20,6125438744705404038538038238920710),(22,1414163272303001611),(24,113809185431598),(25,132503030603822),(28,102816619053134),(30,16107323535),(32,76171182131349937166835826),(34,9298199462872781086752),(35,309521583996816496009446613025),(36,23878203610465966420541455),(37,70730683825116388485349511),(38,69520835506133846121111594),(39,623996741244247920398138277975),(40,420),(42,1396182408629633049),(43,581898015048859899945064489075),(44,127006882013353),(48,824254950284402785),(49,9298068826046585380957),(50,129207314276466),(51,1085463728604979335),(52,113810192097326),(55,63140865398117378243453527212329074712),(58,8486434621845811880075),(70,103371422700298190545748056),(72,307044495029234029039094005815),(73,1085494515534733454),(74,85772108693537),(75,4746653365566915461945481910894726),(76,1117019163707097185),(77,12282192010),(80,614088081851533396103169728558),(81,963886882651021427),(85,1117016964952383602),(86,14698537006),(88,9150580471538992431218),(89,87971266175115),(91,918844285683703957),(92,123709286916303),(95,15503646766),(99,138550948626493),(108,111834272426527470155358258),(110,136349643104326),(111,517964540790104090),(112,977394930338185369),(113,614090803631881119930512515220),(116,1130582),(117,34760565182894980355907613),(118,9150566931048664883227),(121,50583642456090),(125,47152719195987748139262007),(127,1053968764427460658),(128,1540279456911474758),(129,123155772473377),(137,127008090284239),(139,3947868971642803986461),(143,1585320401054597152),(144,995413179554685074),(145,6936818041063652671602),(146,37783175023969513712836634),(147,9298240005718076661856),(148,1121523315238363340),(150,1360118426701742121),(152,9150666050929377599622),(153,1139534962686836850),(154,96217804775563),(157,132503030833198),(158,119857236893723),(159,1008920128266567713),(160,96768433111086),(169,222104838832168),(176,1558296054712582170),(180,102815948431406),(181,70729023460508926341406892),(182,788223404620783751),(184,9298276037814301646908),(186,71032730817071915745009831),(189,72846451641947425848352882),(191,76169300311222052193534094),(192,4746653355894328169277149863297158),(193,1843324),(194,896306371617738378730550288463),(195,569520125813064405312535650375),(199,842268248410013742),(200,8892389116448727556303),(201,129204361674891),(204,1058448728111824942),(205,886458763679773548575596142639),(206,76171182126839191989338268),(207,13208949747138566045766),(210,9150666051479267237934),(214,13872496542762679066649),(215,981853444753784864),(218,1058448727105191982),(226,1062978719373975691),(227,32989308665882),(228,4464625524579582279735),(229,562982392370012186),(230,7707625169460437423097580949741640),(231,128452353101016640017219596),(232,37783396492986988374745143),(233,9334894774494520754291),(234,1058472919313989746),(235,136354878382177),(237,8634058124472252817434),(238,9298240006267967332527),(239,623988277582909994478114914452),(241,1080993117883457675),(243,3288653839),(244,12765664862997775466522),(245,1360113478899417126),(246,1360113478899417102),(247,1360113478899384334),(248,1085494517682266247),(249,12282208401),(250,126457662341207),(251,8633778838071021101103),(252,8486322022506594091054),(253,8338914727845095194738),(254,6457139642003507781767),(255,76171182131347190535807111),(256,71032915284523648158122098),(262,5906292818),(263,8855495628299160141870),(264,66499000275189672045895722),(266,170435509944375),(270,11585118260682304167978),(272,103372308143979643743690822),(275,34456525915544702910005266),(276,72844680538322124993282214),(277,6863017558367844589683),(278,12618608891993197838423),(279,4612203994514123972650),(280,102816485367922),(281,76171477279255116050219122),(282,136901748514995),(283,102816619585650),(284,100617327632498),(285,102816350888050),(287,819754100241612915),(288,326708295050078081655874518054824764432416),(290,9298239990316390899800),(291,8486484171882576412759),(292,1058470170803527726),(293,7707625170669437038695704552898632),(294,995415378242396298),(295,1058466322848104590),(296,76473229046743719797670030),(297,102816418226315),(298,856717076402198422209696505882),(299,71032915266509249380204658),(300,842273747646120104),(301,9150566931049000927325),(302,436897547668365329),(304,916141522391061676920597569591),(307,1396146674501828646),(308,170428060852274),(309,170428060852262),(310,170427993702438),(311,1139534415481421978),(312,11142617126028152455182),(314,8892393607402762928297),(320,623996740801408964639542927392),(321,4612231007314721300512),(323,120407261945991),(325,5839142982),(326,136901614207129),(327,581898014790542441863391010931),(328,1058472919918043250),(329,1117015858729320480),(330,3449203),(331,13872496542763753201720),(335,986399379404070995),(336,7505387856700126030729720984199195),(337,1414163272303001642),(338,128655343083563),(339,284754017687187867269845041178),(340,129206509232288),(341,120408268603531),(342,8670983143871089336518),(344,5111781309412621775474955117543538),(355,113813011087535),(357,13208765039629923311654),(359,9298140883638408863804),(360,56630755123279),(361,1135011022429913265),(362,9150643533480057020530),(363,7933036814229268979851),(364,124252666609715),(365,463901001343385614),(366,508960090112991264),(368,311),(372,297137346941367964621597106216),(373,846782120068758970748452814854),(375,8855473083362115977272),(377,34155954825249060334985233),(380,8486511197880870289497),(382,1121513417150193778),(384,1058472920454586482),(386,307045703955184262902547406880),(387,4746653365566915461945483857084550),(390,12987052816778589241376),(392,1761334),(393,986402131404865678),(394,1058472920589369458),(395,127008761258150),(396,3579064714900986708000),(397,1040445326933483655),(398,12986944724889504055321),(399,1121523315976298665),(400,963883583713894534),(401,945830146903646297),(402,12765709902292852490266),(407,106389051186294267465375761),(408,32039633624114613744893979),(409,71031291772857637833588850),(410,563003285842837578),(414,1053963273782313099),(416,14698537099),(419,12013691014),(421,102262299353139),(422,74962256293718162717466831),(423,1630361895557537869),(424,6774587279018832520536411041497158),(425,3691397158),(427,1612345298024603689),(428,61147003124512628533347499552801423432),(429,8670811987840976789619),(430,132503232192558),(431,113811735707805),(432,4612194984015260409898),(435,12618090917005437362255),(436,8855085730906832756774),(437,1585320401323032608),(439,842266599142613106),(440,1504246261309063238),(441,100953571006960863132860430),(442,299615947804099218073278840870),(443,416),(444,53332488618016),(445,96217804783761),(447,59489078611643519304379446552884011050),(453,1585320401323098192),(454,886401642377635721902182293551),(455,123323420671523352985853984),(456,1058472368484507787),(463,1747449987371507729),(465,11437526317883374034969),(466,113643491678320666228826199),(467,66528238829624),(468,563016481593032760),(469,1058466322915647633),(470,563003285842886688),(471,66524144877593),(472,1080977166776860704),(474,74961001415156162498355282),(475,508960090381549647),(476,93469629595694),(477,7600621570451344990256),(479,871584748658291338996532043808),(480,127007485272150),(483,424),(484,481935743771099215),(486,4243215057748501389391),(490,69823804902845404135489591),(491,120410819158130),(492,563012083009781840),(493,117112149532786),(494,120410953375858),(495,990912328974688403),(496,63779392733266),(497,120410684416114),(499,963886882650996851),(500,9187460451637516640371),(501,563016481593065532),(508,4612194984014454849553),(509,12987052816778924843040),(510,517972787932512298),(511,124259109585010),(513,188022394642502),(514,16375767154),(515,1062978720179241074),(516,927794855726546961),(517,307045703955184262902547415072),(518,8670866033785418399882),(521,26391433527334),(522,188022394642514),(523,563013731606028348),(524,544997684231733304),(526,12987588814957059964960),(536,1837521980254421017),(538,432),(545,12987016787981905813536),(546,563013732679901276),(547,136903761952921),(549,1008925627905581208),(550,1135030266030686301),(551,508963937799495697),(555,66527433523256),(556,37783396492986989851140125),(557,563003285641101341),(558,72543149938081230081458264),(559,508960090113040416),(561,129206576603275),(572,5973401625),(574,1837537373954220104),(577,544997684231667760),(578,37480131907821365445066780),(580,1135026959375073312),(583,1139547610090717298),(584,121510733349021),(585,1080977166776893528),(586,9298240006267967611082),(588,12987588745134581940303),(589,69823804902845404135481369),(590,3383355),(592,544988887400505424),(593,563013732679901244),(594,188030649040983),(596,940939013525403965817992208413),(597,62129386946608),(598,58830449360938),(599,6774587278111916776881606179225670),(601,111829918476949987696984103),(603,12987052816778052313120),(604,1540350933690376280),(605,134155586650226),(606,12322888959833724805134),(608,8080367511959618904096),(611,111230030490288337657135151),(612,37782326473739374294351901),(613,63779392602162),(614,4169428079254035374094),(615,9334894770645156020338),(617,563012631691485213),(618,517973337956999210),(625,4612231007314721300560),(626,65894057930196371574030368),(628,15436898419),(629,15705333875),(631,36574286156395326617550880),(632,9298276025714439249980),(639,4464630028179209642009),(640,1396148323769171987),(642,70730425516595134570651674),(643,4612194978516896579613),(644,4612194984015663063088),(650,36573880323514957748928556),(651,53332220182560),(653,4237642543515028428393852329292736487647207468),(654,4612231017210728374301),(655,594267440659900176538755268723),(656,891425031574052344718489354278),(657,63228026224727),(661,563003285842821152),(662,1135041810500321395),(663,842271545871089778),(664,134705409581170),(665,4243165518152532975645),(668,11208376458),(669,9799065713),(670,1058472916428152946),(673,7748434218219788238904),(679,544988887064903712),(683,109411956121223638827786285),(689,120960977551547),(690,11142315338119445266446),(691,124808731189362),(692,8634008573885799587975),(693,12550791307),(694,14429937710),(695,8670987648570161209459),(697,71032730754029767500349595),(698,132502896615563),(699,1135037413930401981),(710,1135036313881682090),(713,103366643572850),(714,9335110974215608688754),(716,950359589014364275),(717,1058466323049865370),(718,34156139364758386114945066),(719,136905641074802),(722,837769593967050778),(724,9150593986729276547159),(725,1017933926604423282),(726,9298276030116244635762),(727,114905475416096),(728,76171477279255118197964914),(729,871585958027008451779867836448),(730,1099002568590942322),(731,309519165923789313519502458912),(732,1974368),(742,91277847448039477437923375),(743,124259646742642),(744,1058466873409659014),(745,1139528917520367730),(746,76171181631376704605380640),(747,990912328974418034),(748,986399381619105906),(749,120409141239986),(750,8338914727844826472562),(758,12987070831177367224352),(759,94012271190042),(760,932341340871827609),(761,1130520),(768,3473467),(772,71032915243979706371031154),(773,1117016967099867250),(775,1396172513092231215),(776,4612231017210728636476),(777,9150666051477992169518),(779,1058466323049701515),(780,4612194984015730008106),(788,213856219643910),(789,8486466158039661658246),(790,216055242899462),(792,213310893555784),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,940939013525403961419945697309),(797,138548934877277),(798,767592345856524664549379858479),(799,71032952232041246404968562),(800,3547451),(801,842273747041992818),(803,8523382166934332252302),(804,111829881506892948957519927),(808,3318049),(809,216057524879400),(810,218256548134952),(811,220455571390504),(812,76171477238713925323776114),(813,3187043),(814,118209782038662),(816,170435509936178),(817,14765744275),(818,481918149437308975),(819,12987016787981905428497),(820,8080637777418975797363),(821,8634112154473709068347),(822,123705394077835),(823,4126059831970073725397927969633190445918314540),(824,88519075405915),(825,14429692049),(826,2039904),(827,1017933926738862194),(828,108207494967663784778072111),(829,3547447),(830,4427475311459307946008),(832,3579078221850168524829),(833,1058472370967634059),(834,3416379),(835,14020088512500852293692),(836,94905289007702009469853725),(837,3285347),(838,195168951697480),(839,222656742391880),(840,34155733486843123370377230),(841,111230030490288337657126959),(842,12618117945200271351833),(843,224306009833544),(844,1540284404713799705),(845,1499271),(847,8633913987295756763182),(848,1080987069696835665),(849,3481935),(850,3514703),(851,76169189527141825707958298),(852,12987016787981637378080),(853,34760196396652087829258272),(854,1121520564580032626),(855,3514711),(857,8670992152169519997106),(858,6899902034917157068915),(859,1040455770549117063),(860,1837521980254511180),(861,3514715),(862,222108463186019),(863,8855274878243026100282),(865,7626800098753644282063944331755574),(867,806203161198420015),(869,986403780672577675),(870,4243233054552609906714),(875,3449191),(877,9298276030114096889970),(879,8560329705972183711912),(882,71032952232058840738758770),(884,8338874179505261527154),(885,2974049),(887,8338770595064497520754),(888,8670960626972531286130),(890,1053968764359983142),(892,579425459663930110099156189318),(893,3481969),(894,963870386017157263),(895,871584749913088801011032358944),(898,1121520564311597170),(899,70730204160225930346872970),(905,9298001285247925452954),(909,8634062628076712738963),(916,8338910223695174844530),(917,106390084357094681826557981),(919,7140032177226632345236223594078240),(922,8486515704233438339277),(924,702645114417979425),(931,309521584070576447957808676896),(932,6936818044912748806259),(933,8670811987839701573747),(936,120410617364555),(940,1117015867252736089),(944,8634085150470546735193),(945,413),(946,123708951314577),(948,8043618171438351753274),(951,120407261847691),(952,131953543487632),(954,1017928976990388338),(955,1085463728604979342),(956,614085967374930066595136536608),(957,1134992874514653275),(960,74962256293718162583183475),(961,1099007517198532722),(964,13651153631026661310514),(971,126458200178759),(972,70729060313450380912541810),(973,120407060586638),(986,7896134288640320413774),(987,9298140911124588765262),(989,1040455773166362759),(990,1824007880823758854),(991,594278926599015239825683587153),(993,71032730763038616022532234),(997,113810192179339),(998,131951059410991),(999,6863017558368448749683),(1000,129206509297839),(1004,12322933991431280402446),(1023,12322934001327489499206),(1024,120960977100914),(1025,1067469673812541582),(1026,118761685925959),(1028,3023159),(1029,9150621011629736509529),(1030,9150666047626010296409),(1031,12617998483),(1032,1058459725644292241),(1034,517946396431958042),(1036,14429536390),(1037,1761418),(1038,1253462),(1040,136351656902706),(1042,579422134970316159343226077299),(1044,481918149437284378),(1045,896306371543924372040243961903),(1046,94909975052706117683920943),(1051,3099395317540793450536),(1053,3481959),(1054,129205167079563),(1056,1139531116342124698),(1058,1058466873409683663),(1061,129206643695786),(1062,127007620407462),(1063,1040450825364340943),(1065,8670987648569691291822),(1067,1058473471284396146),(1068,120960977617043),(1070,1058448728514674830),(1071,14020088509751536082989),(1072,70730646931628243549544618),(1073,6899902032168378056819),(1074,12618617908535617060951),(1075,10738622606),(1079,1761304),(1080,66526963769430),(1081,8120967257),(1082,129205234262155),(1083,11142315338119512449038),(1085,1121520566325100658),(1086,623994324019996184319509495980),(1087,121504357154906),(1088,8080637785666051260531),(1091,8080516174183870578843),(1092,128657558978707),(1093,113811198836890),(1094,106390785351392678063595552),(1095,8634112177563386011744),(1096,3514721),(1097,3449143),(1099,8338910223695779127410),(1101,37783396492986990186659865),(1102,932345738918338694),(1103,1013431426891784399),(1104,1040449725382910154),(1105,131955220553809),(1106,1035945575932190859),(1107,3481903),(1108,113809252540550),(1110,8634067138824709456076),(1111,1657386792527667271),(1113,14698111110),(1115,3449175),(1117,932347938948300939),(1118,3547439),(1119,1116992769656299574),(1121,3416445),(1122,138546586230899),(1123,123709890977992),(1124,428),(1125,113812004143243),(1126,113811266068650),(1127,4462655056206179551408873255616652),(1128,87971266125870),(1129,11745247375),(1130,10268786822),(1131,103366643826827),(1132,842269349062525062),(1133,12550627462),(1137,71032878246906568029356166),(1139,1085463728202391697),(1140,68312352552513623454531698),(1141,1540284404713701401),(1142,2892111),(1143,5906292806),(1144,1396179110363332663),(1145,4685796232327918672648607036915826),(1146,1085494517078286505),(1149,13356005721448725102666),(1150,120410953326706),(1151,6936818041062712983666),(1152,1040432130981970062),(1153,76171182126839191989092411),(1154,8265069170115585171488),(1156,113811198836883),(1158,12618581872588349956121),(1161,129206173802669),(1162,4612167953620597448730),(1163,1080987070167130256),(1165,132506587684998),(1166,86321528971406),(1169,8892371074009718390919),(1170,8634062630277010899082),(1172,1974392),(1174,96218677321870),(1176,8633918497494601515146),(1177,3800385095994014294027),(1178,1918659564040838266886),(1180,12282052742),(1181,1499274),(1183,13651153631026661179442),(1184,1139513522210095258),(1186,120960977617083),(1188,13208332681418425950255),(1189,129207784136843),(1190,1058466322848465038),(1191,1062978718568669323),(1192,111225640025575111036100625),(1193,123155772538913),(1194,134154512384051),(1195,9298240006267967348906),(1197,3481963),(1198,103915594293390),(1200,1843320),(1201,109411771653779054783848495),(1202,3416427),(1203,129207314800787),(1204,1253514),(1205,13355960682153647882282),(1206,1085494518957334663),(1207,13892706350),(1209,1035945567341592590),(1210,1139539913509298381),(1213,123703447691379),(1218,114363102478511),(1219,3758546994),(1220,15503999111),(1222,128658296430691),(1223,123709890445454),(1224,13577312604388663763017),(1225,120407261945998),(1226,932341891634405515),(1228,1824026575072108616),(1229,12987016787981905887309),(1230,8670987639222433071242),(1232,8523413693780991590574),(1233,8523364152535823220878),(1234,747748125482682656079890096145),(1236,71031107332450595076456582),(1238,8486511163792654278743),(1243,7626493056676983223126425174900808),(1244,13208413754460270772294),(1247,53332488683552),(1249,123706803437713),(1250,842273197621600371),(1253,12618090913706902478873),(1254,127005338452103),(1255,12618117938603604238415),(1256,8707921672962785788108),(1257,96218006134923),(1258,129205167054983),(1259,12013617286),(1262,1540297598853234713),(1263,70730204160225930347110542),(1264,1085494517682487497),(1265,1117024664621293736),(1266,120960976576539),(1268,2072672),(1270,8855419053355559501905),(1271,614090803558139187329536147590),(1272,9298276029017134923869),(1274,76171182131347190535807180),(1275,792729753094414482),(1276,1040445877024604298),(1277,1058466873409667279),(1280,931039717331005828323848421448),(1283,114852565094406983399596124),(1285,109412398870107956041179215),(1292,1085496717980950733),(1296,129207382007947),(1309,130306826453197),(1310,123155504037921),(1315,136903762043084),(1316,1121523315976511686),(1317,12987070831177098764368),(1321,102816485187731),(1327,113809990828177),(1328,114852565094406981922807837),(1331,114363102224523),(1332,986399382491603098),(1335,1040445877025063113),(1336,118205620953177),(1337,36272091640008665385730100),(1338,127006881923177),(1339,1058470167984685195),(1344,129208120270962),(1346,11437526291494759424041),(1347,11437499272096421175334),(1348,1044962121035997319),(1351,114363102445713),(1352,114363102011463),(1353,1121523315976560841),(1356,12618090910408166268998),(1361,1630414672786972714),(1363,14161338506),(1364,68613440138143526198296711),(1369,1058448728716075162),(1372,14020088505352482938909),(1378,120410617757883),(1380,102816485294234),(1382,1058449279075868826),(1386,8486322025257252274310),(1387,896312544523829383),(1388,8633913992245169733770),(1389,120960977551507),(1391,123707608768654),(1392,114363102445743),(1393,71032730812578761746538634),(1397,8523413693231168536710),(1403,76170997447705630625464474),(1406,8633913992245169840270),(1412,8634058125027579388042),(1414,8523413684433464967302),(1415,1630427866859126826),(1417,1135039063399309484),(1421,136351656902713),(1422,69823804979453883109982342),(1423,111829918476942290041921591),(1424,129204025663563),(1426,72543814313632103021019278),(1434,117659959230603),(1438,106390084321065885076029457),(1439,10268852362),(1440,127007553347719),(1442,12765583798204147130397),(1443,13577312602188029493265),(1446,13577731441903123890273),(1449,120409074057386),(1463,124258908258418),(1464,10738679943),(1468,1139539913509036205),(1470,1008891537675518010),(1472,10537279627),(1476,224308023312483),(1482,1085496717980590253),(1486,109412398870107956040917039),(1487,1058466873409249419),(1488,129758144512139),(1489,134154512908402),(1492,13577348635934797389872),(1495,13355929156955920621615),(1500,1139544860908814445),(1502,1058466322915647630),(1504,100949106403997718168330257),(1505,1117015863091470423),(1513,9298167934925336166493),(1516,1085468127255666827),(1520,12282118282),(1521,13356577678601401155626),(1522,14698340507),(1525,139100771582109),(1526,103366643679389),(1528,8707921672960638042284),(1530,98967926202513),(1532,1040455772629491847),(1533,1085494518957334697),(1534,114363102257287),(1536,9298240006267967209642),(1537,8671005660219421343883),(1539,1842038771873669164),(1540,123617277286611945135743031),(1541,113812004118673),(1546,96218006110353),(1548,1058470169058599051),(1552,1058466873409659027),(1553,1058466322848006215),(1554,1058470170803527819),(1569,117581244339748101895807014),(1573,129206173704365),(1582,136345952133207),(1584,127558852329543),(1587,96768164479022),(1588,1499160),(1591,9150233632238566301712),(1593,842269349196734606),(1594,1085496717980688557),(1595,1135036313881665675),(1596,1058473471284658290),(1597,139100906021032),(1601,113259361722383),(1604,916146661986501892092209881143),(1605,119857237205085),(1606,98967926169768),(1608,1058466322579603590),(1609,136353871740985),(1612,842273747645841542),(1616,91277847339953085911261201),(1619,120407261823110),(1622,80274080784518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c0ae80530ac9 0x44c3d142f58a1a 0xf4e211842907a3 0xab608982fb0559) (w 0x101e0d08551080d 0x1ae21a6c34d0225 0x2dc071441b8c6e 0xc545408857062e)) (q (w 0xe2423f836a816f 0x2a2428784ee81c7 0xc564fd85d1070e 0x11bc24880c70e8d) (w 0x1ecc21485bd062a 0x6444f0861d0f46 0x4842d84191867e 0x4865408487092a))) (q (q (w 0x16ac1eb853d0c11 0x227c53743159502 0x344224389918e 0x1a1a1c4c33f0712) (w 0x1234245887f018e 0x10f625f845108de 0xefe1fd83bf0fe9 0x1106480804315b1)) (q (w 0x12dc34b842f071d 0x8ac004438f81c6 0x136c25d422b82ee 0x217c2ad85bb0a7e) (w 0x25541344449834e 0xf7421185eb0b76 0x14143e944518226 0x10bc219835888d7)))) (q (q (q (w 0x10cc0e643598dee 0x11d429583ad085e 0x14fa0e6c7630e3e 0x1df20d3c1a70ab6) (w 0x11bc378442f8ad2 0x124635484430846 0x10a44e786a90fd1 0x11bc1c389fa893f)) (q (w 0xde225ac3fb061a 0xd663b1845f06b2 0x5860b08b210c0d 0x67a12ac2550941) (w 0x14ac3cf419f931a 0x1afc3c844b78f26 0x131624a8468897f 0x119a144c2890f9d))) (q (q (w 0x27b2268c6e90a7a 0x268a08fc11f0bda 0x115a21dc1130876 0x166a26cc15d14ea) (w 0x1a3426f44ef878a 0x142e43b87aa8a0b 0x3182264c47b0991 0x2d1c3ec815d0a1e)) (q (w 0x2864172453f83de 0x2b522b0ca81062a 0xff22b4c38515ae 0x10cc16e43fd864e) (w 0x402387a285bb 0x87c15f8664808f 0x10ce27081a6843f 0x17602e862d0c89))))) (q (q (q (q (w 0xf022c8c06d1299 0x232444889bf07f6 0x3403e82508783 0x14e457e4251867e) (w 0x1f6445807d1212 0x25221cfcc43073d 0x16ec5dc400b8016 0x114c22a84cb0a82)) (q (w 0x114e1bb896508de 0x6ac2e6808905b5 0x132e2de81cc8113 0x1af229cc3cb0669) (w 0x168609286490f7a 0x222c430803f00f9 0xb0c04181ce807f 0x27e2041c51b10ee))) (q (q (w 0x73e1c3846f1002 0x171e48483910011 0xd422f5c209003d 0x10941c9844305da) (w 0x10a422f4351884e 0x17b64a58a768727 0x220225bc4bf096d 0x12fe003810b068a)) (q (w 0x27c4214811f0ba9 0x23c208fc3bf0f6e 0xb0c26f86d3180e 0x13b42de81d10b46) (w 0xa5421a867b044a 0x2c5d743bf80a2 0x39c02485648017 0x1b3407582bd0582)))) (q (q (q (w 0x10d445e82250cca 0x2244357849e8093 0x19ec1d140eb9192 0x66c14542bd8d62) (w 0x1b5c21a867b05da 0x1edc1fd419b80a2 0x11bc37f42c18f82 0xf7447e80c5115a)) (q (w 0x27d41b28984893f 0xd9619f88530a92 0x159621181131015 0x2ae21f4c3e90875) (w 0x26143be45d58902 0x18b62a985d48bf3 0x18be18e81fb0f45 0x19163b389cb0fb9))) (q (q (w 0x169c1e287510959 0x1d62324c051052a 0x12cc2f445658aca 0x12ce11285bd150e) (w 0x17a621a867b0c1d 0x25a232fc42d09fd 0x7940be467f8556 0x6f60de877c82fb)) (q (w 0x1df20d9c1b30ef9 0x1ec3be41bb8376 0x5e60bc877c80f7 0x1fa03bc0770ef9) (w 0x84c3be407f83ca 0x7060f281c08427 0x1df20e1c1e50385 0x5dc3be41b98372)))))) (q (q (q (q (q (w 0x1c6038877c82ef 0x1df2035c06b0ef9 0x6c43be416f82de 0xb1e163877c8363) (w 0x1df2343c95d0ef9 0x24b43be41938326 0x15ce0f285728d1b 0x1df234ec8f50ef9)) (q (w 0x2aa43be46b19022 0x1afe0f2899c8d7b 0x1df216bc2d70ef9 0x1ad43be46c59612) (w 0x1b260f28b0c8d6b 0x1df2367c1e51639 0x27dc3be416d82da 0x1b56469877c8da7))) (q (q (w 0x1df236ccae30ef9 0x21743be46e3972a 0x1ba6570877c8dcf 0x1df2376cbfd0ef9) (w 0x1be43be46f19202 0x1b7e0f286de8de7 0x1df237ccbfb0ef9 0x30643be46ff910e)) (q (w 0x1c0e0f28bf08e03 0x214a384cc730ef9 0x794147470b83ca 0x1c3e5ec877c851f) (w 0x1df238bcc770ef9 0xc7c3be41238246 0x1c660f28930863f 0x1df238ec1e50f31)))) (q (q (q (w 0x30543be47218f76 0x1c96566877c8e47 0x1df20bfc17f0ef9 0x1c1c3be47279566) (w 0x94e129877c8e0f 0x1df22bac5750ef9 0x222c3be472d919a 0x1cce5bc877c8e63)) (q (w 0x1df238dc1e50e35 0x5ac3be47379176 0x8a6114877c82d7 0x1df239dc7d10ef9) (w 0xaa43be40e181c2 0x1036206877c8553 0x1df239ec1e51341 0x7944794741929e))) (q (q (w 0x1ade35b877c8e8b 0x1df23a3c8610ef9 0x1ddc3be474d91ce 0xcce199877c8e9f) (w 0x1df203ac0750ef9 0x274c3be456b8ad6 0x7760ee877c8ea3 0x1df23b3c1e50f85)) (q (w 0x25b43be476d95ee 0x1e164ea877c8eef 0x1df23c6c9c30ef9 0x133c3be479193be) (w 0x9c60f28270899f 0x1df2030c0610ef9 0x23643be479993de 0x4d609a877c8f5f))))) (q (q (q (q (w 0x1df23dbcbf90ef9 0x26543be47bb97ea 0x1f0647f877c8f7b 0x1df2022c0450ef9) (w 0x248c3be43918722 0x1f164e6877c8f87 0x1df2050c0a10ef9 0x2bf43be47c9938a)) (q (w 0x7c60f8877c8f9f 0x1df212bc1e504ad 0x5d43be42918522 0x24e049877c82eb) (w 0x1df20fec1fd0ef9 0xdec3be47d191c6 0x147e28f877c86f7 0x1df2177c1e505dd))) (q (q (w 0x7143be41e383c6 0x6060c0877c838b 0x18fa033c0670ef9 0x17c43be463f83ca) (w 0x946128877c8be3 0x1df20f2c1e50401 0x11043be42018512 0x8ae115877c8513)) (q (w 0x1df203ec07d0ef9 0xc6c3be44418b8e 0x15a62b4877c8637 0x1df201fc03f0ef9) (w 0x19fc3be42ab8556 0x19fe00087a28b8f 0x21e045808703dd 0x2f0a039c0731805)))) (q (q (q (w 0x29400482d10182 0x4e425e8053026e 0xd0403e41ef8cfe 0x2cfc39c403f807e) (w 0x47408c81c6897b 0x68c16182a28233 0x190414a82790cde 0x10d402883a90cf6)) (q (w 0x1b1c224411d844a 0x22c4d241c78586 0x11260e3851a8753 0x409c86fd026d) (w 0xa1c33180088a37 0x11bc2408a210ed6 0x11763ac845c850f 0x1afc36483210691))) (q (q (w 0x108c21583d08643 0xf4617384d88693 0x946274870b04a1 0x1cb454781650595) (w 0xe1c1d082030e7e 0x152c2a885830b0a 0x51441042cb8a22 0x59413644d98552)) (q (w 0x205409e84d90a97 0x19ec36b82cb0342 0x127421a80510dee 0x1ea43d387ad044a) (w 0x94427482630f1e 0xb2e0a285f084a3 0x19fa128c2510f61 0x23241ac86af139e))))))) (q (q (q (q (q (q (w 0x1e9c3d688a30f42 0x9442fb85350f52 0x3a2128c61d0f62 0xe441548139060a) (w 0x8140f544d98f52 0x10d41ba88bd0346 0x13641bac1650a22 0x1ea43d887a70f5a)) (q (w 0x9442fb853504c6 0xd643d044d98f1e 0x1ea43d387ad1146 0xd6626c85f70a6a) (w 0x1e8446486a503dd 0xd643d487a71146 0x1ec4131839109b2 0x1ea41ba87ac83df))) (q (q (w 0x14d412881ef0f1e 0x12220f7c61d0f62 0x14aa128c0ad10e6 0x164454787a5070e) (w 0x254427c873f05ce 0x1bec41d825102ca 0x1eb43d986010a22 0x7bc3c787a90f4e)) (q (w 0x124460484b284a3 0x19ec14a847d0b06 0x1bec3d186c10e2a 0x10d402882dd06f2) (w 0x18043d280eb0ec6 0x1ecc3d085110a56 0x1ea43d387ad1146 0x3ae12881ef0f1e)))) (q (q (q (w 0x1e9c3d680470f65 0x1ec407581ef0f52 0x122421480e8808f 0x1e92075c391015a) (w 0x324c2f442518e16 0x12d4244435984c6 0x3ac1ac87a30852 0x1ea413187630d82)) (q (w 0x2c6a075c1ef0f4e 0xe4440d435992d2 0x1e5c21488ee88fb 0x98c23e84b38f46) (w 0x18d223ec0eb0f4e 0xb6c151805b0446 0x17a460381a30586 0x19041c7847d1266))) (q (q (w 0x1e843b184350d82 0x1ea43d387b301d6 0x1e8202dc1ef0f1e 0x4e415480eb85a2) (w 0x942111c7a90cfe 0x7463c784e903a2 0x93c1d980f90205 0x13e2128c065177a)) (q (w 0x21c2f2873f1522 0x1e942718417070e 0x59433f81d104a2 0x14436b8435117a) (w 0x14542f341d18f52 0x1284525847f0bfa 0x194c3268143010e 0x19fc21482c3058a))))) (q (q (q (q (w 0x22f43b187150d82 0x7440754087886a 0x17a413e8279010e 0x59421a867b0746) (w 0x1e3c3d487b30446 0x19fc214804703de 0x11e3d887a700b6 0x2a1c02dc2d904cd)) (q (w 0x19ec3b18715052e 0x59427b84db086a 0x3ae02886d70a22 0x25a43aa842d01d1) (w 0x11ec2f7816083a3 0x1d8c38f87a5027a 0x5863b588c90d76 0x1ea41ac81d10831))) (q (q (w 0x18943d682630722 0x89413641ef808e 0x5941ba84350cf6 0x7bc29a878f0f52) (w 0x1eb4312804683df 0x186c023c7b103de 0x1ea4112854a83df 0x88e21a867b0f1e)) (q (w 0x66e3d4819b0f41 0xcfc0ff84950ba1 0x1dac0a3873e83ff 0x1e942548b3d04a3) (w 0x1e9c3d687b30552 0x13a40f7836504cf 0x19043b1871f0d82 0x1e3c46486bb086a)))) (q (q (q (w 0x14ac1a880e8852f 0x1ecc3d088a308be 0x1b043d487a70f5a 0x3a646486a50ec6) (w 0xe440f78535052e 0x17ca14bc22304c6 0x1e5c46486af11d6 0x98c1c887a70552)) (q (w 0xb6605e86d485a3 0x19fc000813905a1 0x188c111829705a3 0x144c41b4223808e) (w 0xd4624887a2852f 0x7bc29a80ad01d1 0x9421acc2630722 0x1e941548b3d09a6))) (q (q (w 0x1e3c3d387ad0f66 0x1d8c360822303de 0x7bc29a80e906b2 0x2522128c2630722) (w 0x136c3d480651846 0x14436b82230e16 0x1e821acc2510553 0x88c3d6819b06a2)) (q (w 0x9443b186c10f4e 0x15f427c435186b2 0xe64547824b05ce 0x11d439f8387073a) (w 0x1e940b28b3d0a56 0x1ea43d687b30912 0x1b5c3b1871f0d82 0x14ac3d2424b80a2)))))) (q (q (q (q (q (w 0x92c1acc7b31146 0x178412887a706a2 0x946111804703de 0x9420b0c1610f65) (w 0x264a128c0470c46 0x171c51e895300d6 0xb4412843518272 0x19fc0cd82a905a3)) (q (w 0x2e8a154c2d104a2 0x16ec136821b001a 0x10d433d8165082e 0x36c1bf838a86cb) (w 0x4b4192867d064e 0x9b4135829b053a 0x19ec45e87630d82 0x1b5c46486bb086a))) (q (q (w 0xb0c23a816500a2 0x1ecc3d28365057e 0x17843d487a70f5a 0x94411181ef0f1e) (w 0x66c15482d1008e 0x188c128867f05a2 0x10ac355419b808e 0x7be3b582cb0eaa)) (q (w 0x1e543cf85390f25 0x18ec204873e8447 0xa6e0a5874c84a3 0x11e0cd8621008d) (w 0x93a0cdc6730e7d 0xc6c4b78009020e 0x10a42914107867e 0xa763d887a70f4a)))) (q (q (q (w 0x4d44b442a98f46 0x1dac168c755057f 0x117c34084370637 0x1eb445187a10f4a) (w 0x1e82192c7b10f4e 0x1ec43d387ad0726 0x23521bac7a306cb 0x304136815d0326)) (q (w 0x10d41d7867b0eaa 0xdfe3c787b1044a 0x1e9c3398a710839 0xd9425a829c8717) (w 0x228a1c9c7a70f62 0x1e9464586810782 0x8944c3439d8ed6 0x1b041c987a31926))) (q (q (w 0xe4e3c78263093a 0x102624680f908cd 0xefc49f87a5078a 0x89429a861f0f66) (w 0x14414a87b10726 0x1e9220bc0470f1e 0x24fc0e5846f13ca 0x187c3d9800f01f6)) (q (w 0xa543d88393044a 0x105c3b5878f00a2 0x125c2528466801f 0x425c40fb81f2) (w 0x124c1c383aa8397 0x1dac08181190942 0xe4e33f87a70852 0x4763d985bd0239))))) (q (q (q (q (w 0x10a40e5839301f6 0x89433f85350f4e 0x18ca07dc8c90d5e 0x9b436881a902c6) (w 0xf3c26f843d0422 0xefc49f85a30f4a 0x3ec30f87b30b7a 0x14438f867b052a)) (q (w 0x1ec4112849d086a 0xdfc27685350f1e 0x3e007867f008e 0x1ecc2de81ad10dd) (w 0x1e3c24e87150c3a 0x10a430e811c81f7 0x13b429a80fb0f46 0x1ec43c7800f06fe))) (q (q (w 0x3a07dc7a7008e 0x2a3a007c0fb0c4a 0x3e453440fb8766 0x6a603c828e823b) (w 0x16120b1c16304d9 0x143c406826b1012 0xf540ae82030aa2 0x64c3808ba118f2)) (q (w 0x18240048b1b083e 0x69413180cb018a 0x6b6023800f1502 0x8640e5c14b1669) (w 0x2bc00489a90bda 0x5bc0ad82d50266 0x18740d287330f32 0x6b43d840af9502)))) (q (q (q (w 0x11c30f861d015e 0x1d12057c00f04c6 0x4ce54083010196 0x1abc2dd84a50f05) (w 0x1e9c21488c9074e 0x3c05781330f46 0x7aa0d6c263008e 0x5742c08c070346)) (q (w 0x51405b89b70d2e 0x11c42398715117a 0x10d416e839d137e 0x25d43d2854f0ec6) (w 0x18743d685f70e16 0x4cc3d184291502 0x2c6c023800f015e 0xb9c36440b784c6))) (q (q (w 0xd920d1c0c10806 0x18743d381ad016e 0x11c05781330f46 0x1ec43c7800f04c6) (w 0x2a9c57540b78c3e 0x32c0ad829105aa 0x1b8c3bb86f90012 0x182c00e41ad9502)) (q (w 0x6b40d286270012 0x13020d6ca810e2e 0x116c244876b01f2 0x1e8c3d387b30852) (w 0x8f411941eb8266 0x14941f186df02ae 0x2a0418a85610b62 0x7ac0d64203835a)))))))) (q (q (q (q (q (q (q (w 0x2dc1318047001e 0x2a9c18b41eb8f62 0x288435f833b05ca 0x80c2d883e30242) (w 0x4cc0f5801d062a 0x11c54080b7035a 0x16a05bc00f04c6 0x16e21a83a70cf6)) (q (w 0x115c0ae850f10ad 0x2c6a02dca8100b6 0x232402d86af0346 0x19fc3d887a70852) (w 0x2dc057805b9502 0x187c0078263008e 0x2bc02d81ac815f 0x3c1318047016e))) (q (q (w 0x242308b7080b7 0xf8c0908a210d7e 0x7418a82030b62 0x405781ad00b6) (w 0x3c54080b70272 0x1e92007c04704c6 0x16e023878f1912 0x2be028829504c1)) (q (w 0x206205bc61b001d 0x292402b41218e42 0x1adc1b8800905ce 0x31c1bd82190d42) (w 0x20543d082a301ca 0x6840ff878f044a 0x11c3108c01063e 0x1a9421a8641016e)))) (q (q (q (w 0x1524193800f1192 0x15e43818ba10242 0x11c00780b70c42 0x15cc39080088243) (w 0x131424a8adb1296 0x48450c833b0ade 0x11b2090c0b7008e 0x20542d380e5078a)) (q (w 0x68e0288295044a 0x13f421041eb8f1e 0x9dc2dd83c50bea 0x89447885a30b4e) (w 0xa5421a867b09b6 0x4843c7820380a2 0x846023800f148e 0x41a119c9670011))) (q (q (w 0x68a083c047038a 0x68e26d81a10a8e 0x1eb423784430f4d 0x1f141e2800910b2) (w 0x8940d187a10b4e 0x71408383510f1e 0x1d8c360804709b6 0x1532083c051052a)) (q (w 0x68e1a0833f0382 0x1e843ff84110d51 0x1d8c36087a70f5a 0x8942d388c90d4a) (w 0xeda0e2c051052a 0x1e8414387ff0822 0x4e43d387b30f5a 0x1e3c11285a7038a))))) (q (q (q (q (w 0x12fc0e0854d064e 0x1a9414a81070346 0x136c05b88c900a2 0x15e410887a30242) (w 0x41e0078621016e 0x136c2a681a103d5 0x68e083833b0242 0x14414a834b0b4d)) (q (w 0x136c0d18a3b078a 0x99a083c1070242 0x1d8c38f86c1016e 0x232435d84350c82) (w 0x1edc03480088243 0x11c090805b0272 0xf0a034c051052a 0x13f41be83850062))) (q (q (w 0x2bc2dd85f50a52 0x1d4c26d8447051a 0xf2c19386990a92 0x1a43ca87930446) (w 0x1d0408388c90d5e 0x4a43d180b70af2 0x1e52018c00f008e 0xd643d34069896e)) (q (w 0x4865238202815f 0x11c090805b0f45 0x21f40078051052a 0x2dc0838069016e) (w 0x16c4e840698062 0x41c02882950cfe 0xc403480b70af2 0x113415387a48063)))) (q (q (q (w 0x38416580e5018e 0x65c29685f50896 0x140c63382190ee2 0x212c2a481a109fa) (w 0xfa42fc82c70d62 0xcdc171896f1006 0x1e3c4b783e90f46 0xc408380b7001e)) (q (w 0x2dc0574031808e 0x4f434c82d080b7 0x1ecc3d281250796 0x232435780698f4e) (w 0x16c3c7867f01c3 0xc608380b70062 0x1d542318b4111a9 0x12242958349070e))) (q (q (w 0x1e9c090c7b30f4a 0x1e92092c0b7008e 0xa540b187b30b42 0x19fc21a80510cf6) (w 0x49409ec78f044a 0x2dc02384ed0a6a 0xc409e805b024b 0x2dc02384ed0a6a)) (q (w 0xc60078621020e 0x41e02280690f45 0x6cc19f8c4b0e59 0x11402341978062) (w 0x13240f741a3816e 0x11d40d187a30796 0x1e9c3d987a5044a 0x65e0cb80b70f1e)))))) (q (q (q (q (q (w 0x169c0d488b309dd 0x1c2c26d8051052a 0x65c092878f044a 0x169c2138504824b) (w 0x119c40d83c50f46 0x11bc23f8b9f01f2 0xde43b583f3052a 0x228c283845f00a2)) (q (w 0x1e9c3d987ad0f42 0x1e3c11284ed0a6a 0x16c09280b7008e 0x16e0078621024a) (w 0xd441a081a90465 0x634255412580b6 0x10ac4c3806f0312 0x292c38f83b7084e))) (q (q (w 0x28a037c7630d82 0x11bc23381df0802 0x5642f080f900de 0x1e9c00081390062) (w 0x2dc3d982250f42 0x16c33f81250f1e 0x157435c4031801e 0x181c24980e70c6a)) (q (w 0x18ec3b585a5005a 0xd440b18031018e 0x10d438f867b0c82 0x1eb445182250ec6) (w 0x98c3c787a70f66 0x49402d867f016e 0x1e3a018c00f0c42 0x16c33f80b701c2)))) (q (q (q (w 0x13b429a813d0062 0xc402d80b7008e 0x21ea018c00f0c46 0x7fc090405b87b6) (w 0x3c30d87a71502 0x1d52037c031008e 0x1e8c3b5842b0f36 0x114283845f00ca)) (q (w 0x1ecc3d687a1015e 0xf8c5b740a38f4e 0x3c30d80a2816f 0x28e0378031008e) (w 0x13445cf8aa703a9 0x109c257846f05ce 0x110c2958a4b0ed6 0x2bc283845f01c6))) (q (q (w 0x1ecc3d687a11146 0x1d8c3608a810a6a 0x1e8c3d388c90d4a 0x186c03780a30266) (w 0x98c023800f0062 0xb92037c00f0c46 0x16e003805b0ece 0xb8c051c5790e05)) (q (w 0x1ca411e83e502b2 0x2a4c148805b0c12 0x16e540861b03fe 0x14f439180bd1479) (w 0x186c38b89890012 0xc4023800f1502 0x3c311806f0272 0xd1408584c481c3))))) (q (q (q (q (w 0x18fc0aa80a281cf 0x1afc19d82e50a52 0x2a0430d831501ce 0xb8c0ac887c8147) (w 0x182439483e5047a 0x1c19040e79502 0x28c54080e7000a 0x1bc000805b01c2)) (q (w 0x98c023800f0c36 0x3e00786210062 0xc1c062861b1635 0x1d1c3c8801b11e2) (w 0x19ec131896f015a 0x1ec2018c00f086a 0x119c459861b0646 0xde42d3846f078a))) (q (q (w 0x1e9c451898d0a2e 0x3c1128051052a 0xc92023c78f0062 0x1e3c01880470c36) (w 0x39407c86a6808f 0xd04330869e80b7 0xa7a037c00f12de 0x23ec22185a7064e)) (q (w 0x1eb43d087ab131a 0x1d8c36087a70f66 0xddc4b28051052a 0x10d433d805b00de) (w 0x11c3c78225001e 0x4bc3b880ba8147 0xd46338917164a 0x57406582d70086)))) (q (q (q (w 0x6c13683070302 0xaec06382cb06f6 0x1e4440a82a301ca 0x98c4b787470342) (w 0x3c21a86410cf6 0x28c023878f044a 0x11e02380a3015e 0x1b544c98b3f12a5)) (q (w 0x28e09c82ab1112 0x4028829501b1 0xb6451e40d9844a 0x39e391813701c3) (w 0x1e3c01f80a301b1 0x3c13180470272 0x1ba06cc61f008f 0x1e3c11284350cf6))) (q (q (w 0xf64105829680df 0x17041cb83f90652 0x1cfc0d388fb0b86 0x1e843d5898d0cd6) (w 0x25943d487b30f5a 0x1bc02d878d06ee 0x3c131878f01b2 0xc43c7406f808e)) (q (w 0x1ecc4bd866a8063 0x11c00782630062 0x6143d540318f1e 0x1ecc3d687a10f4a) (w 0xc406c80478f52 0x3c1bb896500de 0x17342bf8bae8063 0x1eb43d5898d0cf2))))))) (q (q (q (q (q (q (w 0x22f43c782630f52 0x259402886d7086a 0xc6018800f06ee 0x1be05687810551) (w 0x1e841b288710d51 0x1b043d687a700de 0x13ac30f87b10ec6 0x1be30d800f0062)) (q (w 0x1e94056861f0145 0xafc3b581190a66 0x3c3d883af0eaa 0x186c33f878f044a) (w 0x1ac070406f80de 0xafc18e87548147 0x18b4056876b1146 0x1eac3d381070f46))) (q (q (w 0xc43d987ad008a 0x1d8c38f86c100de 0x1e3c00788c90d5e 0xebc16880c681b3) (w 0x1bc00787b102e2 0x3863c782250c46 0x16c03440d981b2 0x4e43c780a3026e)) (q (w 0x16e46486af0cfe 0x1a603780d901c2 0x1b424283ed0c8d 0x148c1aa811b053a) (w 0xf043d18517083a 0x1d8c360878107a6 0x1eb43d387b105ba 0x1e8c1c5876a80df)))) (q (q (q (w 0x1bc3d083650092 0xc427587b1150a 0x10d433d87630d82 0x3c3d586650d9a) (w 0x186c034878f044a 0x131a018c61f0bee 0x1263d6873f0742 0x38c35482070835)) (q (w 0x1e8c52f87a10776 0x1b043d380490ce6 0x190441687630dee 0xb0c072821f086a) (w 0xc43d982250cca 0x1e3c3d586cd0f5a 0x1e92037c069001e 0x11bc22a83c508ca))) (q (q (w 0xc9c0728a07127e 0x1504037896101b3 0x1ecc0d586cd0aa6 0x1d8c38f87ad0f56) (w 0xddc4b28051052a 0x1e3c112800f00d2 0x2d41f340318062 0x125c420812b0802)) (q (w 0x16fc185863080df 0x2a64250899b0c52 0x3c422980ef163e 0xebc3aa806f0f4a) (w 0x1abc3b186c10852 0x89402882951192 0x186c3d8406f81ca 0x2d403789e8816b))))) (q (q (q (q (w 0x45c0b182bb0ed6 0x8940d586cd0cca 0x19ec3c787ad0f56 0x4e40078069086a) (w 0x1be018867f0002 0x2d647586510285 0x292c0c582e902a6 0x228c5a685090652)) (q (w 0x1eb42a9867f0f42 0x12452f80490102 0x1abc3b186f70d82 0x3643d886751192) (w 0x20b407282c30a82 0x199408b821f0aa6 0x1ecc11281ab0d9a 0x1c7c3c787ad0f56))) (q (q (w 0xa5421a86410ec6 0x1a41bb896500a2 0xc60378031001e 0x11144df83f50b91) (w 0x1be427811280d3 0x4a408982e3109d 0x38610a87ce81b3 0xf1415f8b450ed5)) (q (w 0x7ec3ba87550f4a 0xc1420587a3086e 0x17dc3d487a70f62 0x139c018878f04c6) (w 0x1eb400788c90d76 0xc1440e8b1a81c7 0x1ea43d387b101d6 0x1e3c01885f704c6)))) (q (q (q (w 0x1e82071c7ad01c6 0x1e9c3d8803f139e 0x4e400782630f52 0x232435780ef8cfe) (w 0xfc420a40f181c6 0x81460387110b96 0xe942e6842904f2 0x1ea43d387b101d6)) (q (w 0x22f43b187150bee 0xc446486af086a 0x1eac3c780f10cfe 0x38e3d6800f01c6) (w 0x44c1ce80230839 0x1e9c05683d31036 0xc92011c7630d82 0x38c3c78023093e))) (q (q (w 0x1b043d887a70062 0x1d52011c00f0ec6 0xe7417382bf11d6 0xd941c380ad0dd2) (w 0x1abc01187a30a9e 0x1e3c3d387b11192 0xd0440d402381c6 0xc41c5839d093e)) (q (w 0x232444880e30f1e 0x3c63d887a7001e 0x4042be83ef136d 0xe0c19382e70a82) (w 0xe1c1cc806d0702 0x153c1b283fb083a 0xb7407887a30852 0x1eac3d387b10356)))))) (q (q (q (q (q (w 0x1abc2fb878f0062 0x1d8c38a88c91122 0x3c011837712ca 0x95424940238f5a) (w 0x1ca423b84290a06 0x86c3b587b10f4a 0x2413680f50f4e 0x1f3c0ae8179194e)) (q (w 0x28c433813701ca 0x409c803101c6 0x1aec21a867b0cfe 0x3c600780231192) (w 0x247407c804b0011 0x28f2025ca5f00da 0x4e43e5804b12d2 0x195427085568097))) (q (q (w 0x3d6325864f0cb6 0x1212080c2091941 0x6ac4b185410652 0x41c2aa8090820f) (w 0x115c1d3851907ee 0x50a048c37712ca 0x4b413f827901ea 0x1e841db81010122)) (q (w 0x10d445e81150096 0x1eac0d5837712ca 0x1e9c21485f709da 0x15fc2f3404b8cfe) (w 0x136c2dd8413175e 0x150c5b78ba304ca 0xddc4b287630e2a 0x45c252821b0356)))) (q (q (q (w 0x1e9c214804b0ed6 0x1eac46486af0cfe 0x38c3c780f10f62 0x1eb400780230062) (w 0x12e31380238c36 0x3c05180e1026d 0x51c44640918272 0x98c056803f0f4a)) (q (w 0x228c31740e1801e 0xafc3aa80e1015e 0x1b0438f862d0ed6 0xc413184e70ec6) (w 0x3c3d587ad0f1e 0x3863d380230f66 0xc7424480ad1145 0x1143aa87a30856))) (q (q (w 0x1c7c316876b057e 0x1eb43c787630d82 0x8c3d9800f0f56 0x7d2070c0e10f4e) (w 0xafc01f87550856 0x18b43b5867f0272 0x98c07087630e3e 0x1e9c00787ab0f1e)) (q (w 0x38e3d680230f66 0x1a7c05281790011 0x38c0518751026e 0x1d8c38f862d0ed6) (w 0x1eb43c780e10272 0x8c3d9800f0f56 0x1c3403440a58f4e 0x8140a986571332))))) (q (q (q (q (w 0x16744c8821d040e 0x10d430c86f70c82 0x178401887a90ec6 0x1ecc2a987a70096) (w 0x2940d587ad0046 0x38600787ab0f1e 0x26643d283090239 0xc9c386806908ea)) (q (w 0x1504368868b0ed6 0x2594270862d043a 0xddc30c871f0c82 0x6ac2a98763086a) (w 0x1e3c01880e109da 0x1eac3d6804b0bc2 0x1e9c01187b3001e 0xbc405a4069814a))) (q (q (w 0x81c102893502a6 0xb6c2ce85010056 0x10d433d867f02ca 0x29ca015c8c90d5e) (w 0x2664222899b07e2 0x10ac34c88eb115e 0x138436886510286 0x8742a080810056)) (q (w 0x1abc4b280490c5a 0x1b0437b871f0c82 0x10d446483770c32 0x6ac034867f0ec6) (w 0x1ecc3d38553014a 0x1e3c01887ad0f56 0x12c2f0800f0046 0x22015c61f0047)))) (q (q (q (w 0x240c025c2ab1112 0x53415f80c1007e 0x8c3c7800f04c6 0x5243a881d0807f) (w 0x7ec3d286390ed6 0x2c6c20c842d0f46 0x139c3d4803f0eaa 0x1eb4011878f0062)) (q (w 0x1c7c3d887b30f56 0x1aec21a86410ec6 0xfe00782631192 0x18e43d280ad0095) (w 0x53415f80c10ed6 0xf444ee404b8f56 0x2c6c02a842d00d3 0x1e8c025c04b0eaa))) (q (q (w 0x1abc35d803f008a 0x232438f867b0c82 0x98c3d88763086a 0x1ecc00780230f1e) (w 0x20601186230056 0x1f60a4875100f9 0x1cfc2638ba90105 0x20e2a981ab0f9a)) (q (w 0x182c060876f0011 0x3ac22440a5829a 0x20ac3d280a51636 0x29604187650f42) (w 0x154c26d8541064e 0xc43d887b3173a 0x1c7c37b83c70046 0xddc4b28435117a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c3d581ab0f5a 0x1e3c131800f0056 0x188c01140818102 0x190402540818102) (w 0x1abc35d871f0cf6 0x1ec44648763086a 0x1e3c13187b3007e 0xac040867f0046)) (q (w 0xfe0118623001e 0xf1c13180a50f61 0x22f43b1871f0dee 0xc9c5ce84db086a) (w 0x6ac3d685530a82 0x1ecc311837712ca 0x1e3c01887ab0056 0x8e007803f0046))) (q (q (w 0xf8c233402b8c3a 0x2d041a088b30012 0xfe31280228063 0x2a040c29b0205) (w 0x1ea44c681ab02ca 0xddc4b286d70f56 0x231407f400b80a2 0xac3c782250f62)) (q (w 0x27431940a5801e 0x89413185a5005a 0xdac1a78430805b 0x59c01685fd137e) (w 0x194c31b86dd0a42 0x23c41ab867d02a6 0x1ecc2e181a70b4e 0x1e9c07f87a9131a)))) (q (q (q (w 0x1d8c360857b0f56 0x1b5c21a86410cf6 0x8942f0837712ca 0x2943c78051052a) (w 0xb600780230056 0x2c33285fb175d 0x25943d580ff131a 0xb2005c22506ee)) (q (w 0x1e3c005802b00b6 0x2e0118625001e 0x1e9421b86390635 0x12ca016c7b30912) (w 0x98c01680ad03f6 0x1d8c38f800b09ce 0x232435d84350c82 0xac00787ab0f1e))) (q (q (w 0xfc01187a71252 0x1d543cd876a80b7 0x7ec3d183a30e56 0x1b0400584e704c6) (w 0x10d43d9867b0ec6 0x1eac0d582db00a6 0x3c01587a90f1e 0x2e3d887a700b6)) (q (w 0x2243b5819b0f45 0x122429586890852 0x22f43d8800b0f4a 0x16c3c784350c82) (w 0x1ecc3d4800f0f56 0x8c31087a70056 0x172005c0230c4a 0x9c4e7840305e2))))) (q (q (q (q (w 0x9f404380851052 0x10a410e82db0a02 0x17340b285e90746 0x22f407787b10356) (w 0x1abc21a86410cf6 0x3c3d5867f1192 0x1ecc3d4878f0016 0x8c31087a70056)) (q (w 0xdec39f400b807e 0x18ec3d080f9072a 0xa4c01683fb015a 0x1d8c38f86c10f4e) (w 0x232435d84350c82 0x1143d1804b0f62 0x2c3c787b30f62 0x10d4320867b0e3e))) (q (q (w 0x1eac46486bb0d5e 0x98c007802b0ec6 0x179c1878a00805b 0xe3c3d083d30a2e) (w 0x2a1442f86370dc2 0x8c2bd82250b7a 0x1c54360800b09da 0x87433d87630e3e)) (q (w 0x1e3c21a86410356 0xc201fc02b0f66 0x145c018c46f070e 0xac1e983c10912) (w 0x57c13540458016 0x1c7c0e38637180e 0x8741bb89650cf6 0xe3c21a86410356)))) (q (q (q (w 0x1143d087630d82 0xac3d9878f007e 0x8c3d587b10b72 0x202016c02d001e) (w 0x98c0488b1b057e 0x1ecc3d8804b0046 0x1c7c00582630f1e 0x10d4320867b0ec6)) (q (w 0xac46486bb0d5e 0xfe016867f001e 0x50c2ff808b0941 0x9c32885410a16) (w 0x217c49a8153005e 0x2743328a8502c6 0x16f449f851d09fe 0x1d8c38f86cd044a))) (q (q (w 0x14414a867b117a 0x6ac10e837712ca 0x10d4320803f0f56 0xac3d9878f001e) (w 0x19fc3d887a70852 0x62c2094027805a 0xbe13e815f08ae 0x193c32d84330ca9)) (q (w 0xc2c20140458c96 0x15642e281530d1e 0x175425086050ab6 0x1d8c38f82c50902) (w 0x190410e88c90d5e 0x6ac214802f086a 0x9fc03480548097 0x232435784350cf6)))))) (q (q (q (q (q (w 0x18dc5c484ac80ab 0x3e423481c7064e 0x138c25087a508de 0x1dac02a81430752) (w 0x9c01780450096 0x2c27687a70852 0x259445e87630e3e 0x1ec4016867f06ee)) (q (w 0xfc3d581ab043a 0x1e3c00784350c82 0x8c312802b0f66 0x3e3b483ea8017) (w 0x2e01186210015 0x1cec3bf40238efe 0x10bc09840278016 0x8a015c0270046))) (q (q (w 0x7a2015c02b017e 0xa5446486bb0542 0xf2c1bb896500a2 0x1ecc4c688fa805b) (w 0x24ea017c7ad0f56 0xc9c017403f8682 0xddc4b280d30c56 0x1a6c013861b12de)) (q (w 0x5aa017c0230056 0x7c3d240458f7a 0x233a00fc7ab0e7e 0x2e8c0a8859f094e) (w 0xee400680c304e6 0xdc19c82d30f76 0x229446880450086 0x34c31586f3000e)))) (q (q (q (w 0xfc39d84e70e0a 0x25bc011869b0c36 0x8aa017c02b005e 0x319c0de8c8d050a) (w 0xde0bb82010de2 0x1cc4533808f0a3d 0x1f3c633869f0362 0x1a6c0bb86f1006e)) (q (w 0xac017896f0046 0x4a416f843a806f 0x2ec169812e8097 0x245c3b88b2502a2) (w 0x1cc45338035011e 0xee4633869f0512 0x25bc06180c90f9e 0x8c0bb861b0522))) (q (q (w 0xae015802f006e 0x187c015402f8c46 0xd40638170806b 0x9c015807d005e) (w 0xd604b8706805f 0x1eb43d584a30f65 0x341398ba30b76 0x18ac37980430772)) (q (w 0x1f401f80c701a6 0x10bc017861f12de 0xbe013802b0046 0x1f3c53384d70e61) (w 0x9c4b783b90d3e 0xbc015802302ee 0x1f4c01687e08057 0xc9c04c8795111e))))) (q (q (q (q (w 0x34c21787a30c56 0xac0138625007e 0xac310896f0046 0x56c09d8044804f) (w 0xd2015c02b0e1e 0x34c474402d8cba 0xfc01680070056 0x25bc39d842f09ce)) (q (w 0x8c05f8023004e 0x34c0398938804f 0x8a015c0230d36 0xcac2a0402d819e) (w 0x10b43d282eb0aaa 0x1d5417880250682 0x32406180dd0012 0x1eac3d680d30f46))) (q (q (w 0xac15287b10f52 0xddc4b288c90d5e 0x8c0678023004e 0x9601680231236) (w 0x228417a8327161d 0x322a015c1ab05f6 0x1b40f98387177a 0xf4c448841d0a2e)) (q (w 0x943d383c11192 0x6ba016c7b10046 0xf4c30e87b30322 0x1e9c0168023004a) (w 0x7940bd402f8f62 0x8c0178025004e 0xfc011402d805a 0x25941c3802a805f)))) (q (q (q (w 0xddc28b87a3117a 0x1eac3d28523086a 0xb41e980270f1e 0x1e9c3d8802f004a) (w 0xf040e785168057 0x941e9802b0682 0xe72015c7a70f62 0x2324448841d03e6)) (q (w 0xf4c01580230f1e 0x1874244402d804a 0xac01283d3005a 0x2272015c7a70f62) (w 0xf2c22c876b0292 0xb606787a50f66 0xab41c487a30f1e 0x8c012802b0c3e))) (q (q (w 0xdc0f2801c806f 0xde0158025004e 0x1e8c01f861f0059 0x1e3c01284eb069a) (w 0x8c01b802b008b 0x1d9202dc02b0c4a 0x1ecc04185531546 0x9c3d687ab054a)) (q (w 0x22f44b2805d8f1e 0xddc1e386f70e3e 0x187c01b8763086a 0xac312802b00b6) (w 0x30c4a9402b8f62 0x4fc02dc1f3006f 0x31c007879e80d3 0xbc00e867f005a))))))) (q (q (q (q (q (q (w 0x1a430f813906be 0x94005802b0efe 0x3b412d80de801f 0x3c3ce87db0ff6) (w 0x187c33f813906be 0x1dfc034802f003a 0x3e012802b0016 0x1dfc007804500d1)) (q (w 0x172012c00b0056 0x22f44b280250c3e 0xddc1e386f70e3e 0x3c0348763086a) (w 0x1ec4015800b0efe 0xac3bf80690c4a 0x96310800f8016 0x12c41b180650701))) (q (q (w 0xf8c17e859b01fa 0xcfc2e880090472 0xae007869b0682 0x12e2016c00d091d) (w 0x1d541a0802f8856 0x1e8c06480c30012 0x1abc34d87a701a6 0x1daa022c0231192)) (q (w 0x134c39f805d83e6 0xac3d987a5167a 0x1eb43bf87a70c36 0x2244022800b0f1e) (w 0x3a015c00f1192 0x17402440458c36 0x1eb43d587b30c5a 0x1bdc38f80270f1e)))) (q (q (q (w 0x8c02287630f4e 0x322c06f40278056 0x9601280268057 0x960128623001d) (w 0x2c3bf862300d1 0xc42007c00f004a 0x10ac63440258016 0x3c3d0845f004f)) (q (w 0x1eb401287a30046 0x79c27c40458f4e 0x133437b883b0b12 0x12741e38511072e) (w 0x1ea43d8873f0f2e 0x1e8c007878f0f42 0x1e3202ec02301a6 0x11402e806997ca))) (q (q (w 0x188c022405d8046 0x3243a8800880e7 0x78c49c407d8292 0x14dc4dc4081819e) (w 0x1a8c41d858306e2 0x2043d583c70df6 0x1444034873f072e 0x1e843d487b10f2e)) (q (w 0x1eb2012c025001e 0x176022862300ba 0x1e3a034c0cf00f9 0x187c03480c702c2) (w 0x672041c04500fb 0x1a600780690c3e 0x1a2042c21b0e51 0x11402e80230106))))) (q (q (q (q (w 0x9c427987d880bb 0x3243b78be08107 0x113c39f4087829e 0x1ea43d88511010e) (w 0x22600787ad0f42 0x1cfc6418083089d 0x1eb43d087a9010e 0xf1c45386a3001e)) (q (w 0x20e011805d008a 0x22e3c784a90305 0x1dac04584d30305 0x1a14461873f03e6) (w 0x23241bb844f0d76 0x1ea43d887a50a22 0x3c3c787ad0f42 0x8c02e80450117))) (q (q (w 0x2fc02ec0730106 0x29840c140838046 0x7cc043876b0f4a 0x14fa047c7b10f1e) (w 0x1f34048c73f1906 0x1740118045011e 0x1bec46486a50f42 0xddc46183c7114e)) (q (w 0x7da04bc00f0106 0x7cc04387a5003a 0x161c20387aa8133 0x320c1cb810103da) (w 0x25c04c87cd0e7e 0x1141e386fb114e 0x1e3c02e80830046 0x1cc3d6800f0f42)))) (q (q (q (w 0x1dfc0678130808b 0x30c51e405d8016 0x1dfc044808a80e7 0x20403e40838016) (w 0x1f602e800b0efe 0x2c3bf802500d1 0x174041805d00fa 0x1e9c01587a4804b)) (q (w 0x11402d877e8057 0x64c3e7405d8016 0x1e340bb806b1276 0xddc461808e80d3) (w 0x1f6005877f00ba 0x3c3c780990f41 0x9402e807d00d2 0x1e8202ec00b0efe))) (q (q (w 0x229c351800f0122 0x2fc3e683c70df6 0x174005877f004a 0x16c03940258f5a) (w 0x94311800b0efe 0x1163108025808a 0x1d5202dc6250049 0x1ca02ec7a50d2a)) (q (w 0x2c3bf81f300b6 0x1d54197873e80b7 0x3e00787a10f4e 0x1d5c3ad83670ebd) (w 0x1b040f9800e80d3 0x1cac3d9400f8ec6 0x1dac039c7b10f4e 0x1e8c061800e80fb)))))) (q (q (q (q (q (w 0x26fa007c02301a6 0x1ec43d3863b0852 0x20e3ac84c08103 0x34c3d1800f0101) (w 0x189401180250c3a 0xdc02d800f804a 0x1894005800f0efe 0xa64005c045004a)) (q (w 0x176403d8008801f 0x6ec03a833f0ad2 0x92427480390016 0x8e005836d067e) (w 0x1fd43f5822f0ff5 0x1f7c09384d4804b 0x1ad42cc8924806f 0x1160058ac90572))) (q (q (w 0x1f8202dc4dd0fd9 0x8c40054037806e 0x226164800a8103 0x2a045c1b70015) (w 0x6ec005408f837e 0x25e297800a8123 0x2a04cc1110015 0x434005409d821e)) (q (w 0x2d6084800a814b 0x2a05dc2af0015 0x41400540bf81ee 0x376159800a818f) (w 0x2a070c2b70015 0xae400540e3856a 0x3b611b800a81d7 0x2a077c1690015)))) (q (q (q (w 0x8ec00540f18372 0x3de166800a81eb 0x2a07cc8db0015 0x1acc00540fd91ae) (w 0x40656f800a81ff 0x2a082c6bd0015 0x1b2c005410786de 0x42e356800a8213)) (q (w 0x2df2086c6b50015 0x1b64005410f801e 0x456373800a8223 0x2a08bc18f0015) (w 0x185c005411984b2 0x476341800a8237 0x2a090c9410015 0x294c00541258dde))) (q (q (w 0x4a637f800a824f 0x2a095cc7b0015 0x19a4005412d8e12 0x48e091800a825f) (w 0x2a099c7130015 0x1c64005413d97da 0x50e38e800a827f 0x2a0a4cc250015)) (q (w 0x1d2400541518c86 0x57e392800a82a7 0x2a0b0c83d0015 0x251400541638e4e) (w 0x5a6129800a82cf 0x2a0b5c5630015 0x1c6c00541778332 0x6063a5800a82f7))))) (q (q (q (q (w 0x2a0c1c8750015 0x2b14005418587be 0xe601c800a8313 0x2a0c5c7370015) (w 0x8a4005418d846a 0x646407800a831f 0x89a0c9c8630015 0x31d4005400f801e)) (q (w 0x6662ed800a832f 0x2a0cdc1d30015 0x1654005419d881a 0x69e199800a8347) (w 0x2a03ac0750015 0x77400541a98ad6 0x6be3b6800a8357 0x2a0d8c8970015))) (q (q (w 0x2ac00541b38f0a 0x6de564800a8157 0x2a0dccbeb0015 0x133c00541bb96a6) (w 0x6fe3d7800a837b 0x2a0e0c7c10015 0x15b400541c59816 0x286050800a838f)) (q (w 0x2a0e7c7c90015 0x4400541d19196 0x74e107800a8023 0x2a0bac1750015) (w 0x1f4400541dd9932 0x6d60da800a83bf 0x2a0f1c35b0015 0x164c00540418082)))) (q (q (q (w 0x45c346815a8017 0x6fc04b80b6822f 0x177432c8008816f 0x173c19e41e587ba) (w 0x16d41ee81e50bbe 0xcc12841e58cee 0x13a40ba40338f4e 0x2440b18151031e)) (q (w 0x63e0d9800882eb 0x2760ba8099013a 0x35606680d5037d 0x3540bac8891049) (w 0x1f9a06ac09d01e2 0x18410d888f0f12 0x3543d880eb0282 0x188402882950c3a))) (q (q (w 0x49436d4061813a 0x356310861d01da 0x323430e80890065 0x84c08c80eb01c6) (w 0x139c06a80610276 0xaec0704033813a 0x2403d811680c3 0x44204ec107036e)) (q (w 0x43408840d59296 0x64a086c4e901aa 0x244053c163014e 0x2b40ba4111814a) (w 0x71c08881cf014a 0x4460d981de815b 0x466086811792de 0xd601a801b0d89)))))))) (q (q (q (q (q (q (w 0x464092c07512de 0xd9209dc1c7015a 0x71c3d181758c3a 0x1fc426587f283bf) (w 0x113415f864483cf 0x79c19683c9066a 0x47c2bd87a50796 0x22dc3d181df0582)) (q (w 0x46402887630d82 0xd9c3dc411f838e 0x47c0efc7df0fa6 0x1e8c09d8051116e) (w 0x49208fc1c7015a 0x91c3d14125838e 0x4ee0e38119024a 0x10a426183cb0769))) (q (q (w 0x1eac3d1813b0b52 0x71c08c811f024a 0x14445b81df015a 0x1e8c0568119024a) (w 0x1dc0da40ad838e 0x130208fc391034e 0x2940e387a318ba 0x222436a413b8f4e)) (q (w 0x4e4398813703bf 0x2b4052811f0276 0x312c12686148277 0x204298815b0ae2) (w 0x1faa095c12b01ba 0x10a4208883b09f6 0x1ecc1d680f3078e 0x4ac22687a70f4a)))) (q (q (q (w 0x1dc08a817702ba 0x45c06a84db0012 0x39405f80c70da6 0x1e8c0488391023e) (w 0x35609d80ad038e 0x492079c0bb0e51 0x8b206ac13b01aa 0x1abc3d180c10eb2)) (q (w 0xfea08ac1c71192 0x4540de87b11916 0x1b0409d80ad0f46 0x1e9c0e380d50ec6) (w 0x1ec42148488815b 0x4ec0e380ad0f46 0x3563ac89be815b 0x3e2056c0ad0f4d))) (q (q (w 0x254c09b81158182 0x45e09c81b90146 0x2b4073c13901cd 0x4940d984408257) (w 0x643a7845c824b 0x11340e380f90182 0x12f4092806b017e 0x4ac05f80b5018e)) (q (w 0x2b408b81390276 0x43c46880088257 0x27743ae80bd0182 0x1ee446482ed0d5e) (w 0x4ac3ef87e5024a 0x1e8c09d80ad0272 0xcc09840ad838e 0x2b406780a5007e))))) (q (q (q (q (w 0x30c3ac85228067 0xe40eb87d30f8e 0x26a01fc1c706da 0x1c40ee409b816a) (w 0x4ae0da816300ee 0xf3427a85e307c1 0x6c426e883b0796 0x1f4c27387e1078e)) (q (w 0x4c63e387df05da 0x4c409580cf021d 0xfc0eb87e50f72 0xce05681c70066) (w 0x33c01fc0f9026d 0x2b401981390146 0x1d844b582f88067 0x1e8c1e384c112b6))) (q (q (w 0x275c0d080bd16de 0xd040e381f90012 0xc4c193802309ce 0x28e052800d12de) (w 0x11bc05185af0dd9 0x28e052800d08ce 0x29404880a7023d 0x11444481be814f)) (q (w 0x2b605180a7014a 0x6ec0a2861b02fd 0x4dc44481bf01ae 0x4c605281c1038e) (w 0x25c1f181bf0375 0x2b40988071124a 0x28c05380a50066 0x13040c387b4815b)))) (q (q (q (w 0x24941e287a30516 0x29c05680030182 0x1e9c05281c70146 0x1d40da80348147) (w 0x47a01ac1c712de 0x91a056c035021a 0x6fc0c9410d8856 0x1e8c0868069017a)) (q (w 0xd40e388c90d5e 0x4d40bf41318146 0x6fc394809700e2 0x2dba038c1c7017a) (w 0x1c406b80f50152 0xcc09881c10c36 0x28c05684e7038e 0x1a6086806880e3))) (q (q (w 0x27b44df837b0ef5 0x186c2d987bf0d42 0x1c436080c10c42 0x1e8c01980350ec6) (w 0xde2038c0a3038e 0x1ba41c3861b089a 0xca056c96f033a 0xff42fc40f58c36)) (q (w 0x37c1c387d50fae 0x6840e387a306f2 0x3d422687290e8e 0x2b427387470176) (w 0x3940518033038e 0x1c405a80c7017e 0x186c31080e8815b 0x1c405a80330a6a)))))) (q (q (q (q (w 0x30403440e9815a 0x3a407281da80d3 0x1e8c0518071015a 0x3043df40f5838e) (w 0x113404b8379137e 0x3d4310861b0e52 0x71c01980e909ce 0x31c05a80bf0146)) (q (w 0x1c63d380ad00e2 0xbb43e983cb0515 0x77a051c7df0f72 0x2943988137014e) (w 0x3e2053c0710272 0x232435780e700d2 0x4940e387a30146 0x39c03840698272))) (q (q (w 0x640fe815a8147 0x1ca405d809702da 0x1ac08884e70216 0x29c03481c7097a) (w 0x2d405f803300e2 0x1eaa019c0a3018e 0x1f9c3dc81b3122a 0xcc08787730fa6)) (q (w 0x49405180e5017e 0x1c409c8117014e 0x1a6078893a8067 0xcc038c1a91275) (w 0x192449f805a8067 0x5c415d80e30436 0x14414a87ab004a 0x16e30f81e4804b)))) (q (q (w 0x2e417282f70705 0x121c1eb84668147 0x1cd403d80a2814f 0x274273805b016e) (w 0xcc05383410046 0x6ac2b384088047 0x5040ec835d035e 0x187c08e81a7002a)) (w 0x6d40b1815f036e 0xac0330122 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(5,12617670770),(6,1728719),(7,4206091864026900660242),(8,1040449173210423342),(10,8671005662964643414062),(14,1058472921126355058),(15,579421830155952271253500723232),(16,1135043461982617789),(17,614087780800782707001054347310),(18,41875712499088505114653695970351136810),(19,100611824230487),(20,6125438744705404038538038238920710),(21,8265123215510271090714),(22,1139547610090692722),(23,103371201321300480488038425),(24,8523382164179311632465),(25,15436873774),(26,8486484172436829061166),(27,623994323983120713863026966570),(28,12281856078),(30,16107323535),(31,10738581638),(32,9298240006268302483570),(34,579422134675060176569446064174),(35,896344759624742164816830513267),(36,111230030490288337657274415),(37,1121523315238363278),(38,69520835506133846121111594),(39,623996741244247920398138277975),(40,420),(42,8522940745993075220505),(43,581898015048859899945064489075),(44,127006882013353),(46,12618554814707104899159),(48,11409768509),(49,9298068826046585380957),(50,129207314276466),(51,1085458779393286190),(52,12282322990),(53,9731956782),(55,127008023150799),(56,1499182),(57,106394770402116375717085213),(58,1035941725963640878),(59,9597673518),(62,106394770402116380348047392),(63,7600707155339020124207),(64,12148170866),(65,5030592245039798639504480138879008),(66,8338910223693027098675),(67,123709756465297),(68,12685058205),(69,15772000427),(70,103371422700298190545748056),(71,15771984011),(72,15771983918),(73,1085494515131858990),(74,85772108693537),(75,98415552807026),(76,14698111115),(77,1499291),(80,9150625492140961980462),(82,1794203),(83,1013430326977052786),(85,136354609651826),(87,9298240000220116664352),(88,9150580471538992431218),(89,87971266175115),(90,1269899),(95,1286299),(99,1269907),(106,74961665921305920362217504),(108,136904701567183),(110,12617924778),(111,517964540790104090),(112,12617859226),(117,11946770586),(118,12282388594),(119,11611234350),(120,11476754478),(121,68312352552507024639934578),(123,12684992669),(124,1269894),(125,132505044304017),(126,12617924747),(127,1058470721700380850),(128,15100780686),(129,123155772473377),(130,8375614537016328380462),(131,93468824330354),(132,120410617757835),(133,136904365744242),(137,127008090284239),(138,1269913),(139,139103253676065),(140,8671005662416766656558),(141,129207314825355),(143,8671005642623678300206),(144,139100369076378),(145,846769099258085422),(146,8486484172436829110318),(147,12147990675),(148,986385086827159598),(149,129204898447406),(150,95117487751214),(151,986405975736017011),(153,1135006074090520730),(158,12617777309),(159,1053940179675463727),(161,8633769856713981050927),(164,129207784521867),(168,100616723710066),(169,846776797584769139),(175,129205233991726),(176,15772041355),(177,129204562903086),(179,14765744338),(180,12080734254),(181,14765744330),(183,127004935774254),(184,9298276037814301646908),(186,9335169517163748450336),(188,127004801294382),(189,1053962723153567791),(190,819747502366441519),(192,1058445978326098035),(193,15772123275),(194,120960977658003),(196,14698561738),(197,113810594684974),(198,16711606451),(199,129202415288366),(200,1540243),(201,819748601005752435),(203,132506923581613),(204,14698381490),(205,1139510772894089331),(206,1058455323369619502),(207,108207716346633456483983430),(209,1139539913844285554),(210,9150666051479267237934),(214,9298276035065321242670),(216,1017933376915955826),(218,129202952192046),(219,12148097178),(220,16979853469),(221,14698299562),(222,1139497026381037614),(223,94018043166766),(224,846761401334513710),(225,1053936882281431087),(226,13892821137),(227,1761326),(228,4464625524579582279735),(229,963870386621128843),(230,309521584107537497796823965728),(231,100064887201838),(232,13892845707),(233,1080993118688264238),(234,1058472919313989746),(238,100617327558790),(241,1058445979601313907),(246,1360113478899417102),(248,1085494517681938478),(249,12282208401),(262,5906292818),(265,132503030800430),(272,103372308143979643743690822),(281,1058466322847973510),(287,819754100241612915),(288,326708295050078081655874518054824764432416),(290,9298239990316390899800),(291,8486484171882576412759),(293,343044507361673531910620238909192190418976),(295,1058466322848104590),(299,71032915266509249379713071),(302,436897547668365329),(308,170428060852274),(309,170428060852262),(310,170427993702438),(311,1139534415481421978),(314,8892393607402762928297),(320,623996740801408964639542927392),(321,4612231007314721300512),(325,5839142982),(329,1117015858729320480),(334,1117015867520868439),(344,5111781309412621775474955117543538),(350,12655011426748204441625),(359,9298140883638408863804),(365,463901001343385614),(368,311),(375,8855473083357954768943),(377,34155954825249060334985233),(390,12987052816778589241376),(395,127008761258150),(396,3579064714900986708000),(399,1121523315976249390),(408,32039633624114613744893979),(410,563003285842837578),(416,14698537099),(419,12013691014),(420,1040445319886348313),(425,3691397158),(428,9298239996920775581728),(432,4612194984015260409898),(434,9150666047629633970208),(436,8855085730906832756774),(441,100953571006960863132860430),(442,9150666047630171815968),(443,416),(444,53332488618016),(454,886401642377635721902182293551),(456,1058472368484212782),(463,59485265268544525803150469104295788561),(465,11437526317883374034969),(470,563003285842886688),(472,1080977166776860704),(483,424),(494,120410953375858),(497,120410684416114),(508,4612194984014454849553),(509,12987052816778924843040),(511,124259109585010),(513,188022394642502),(514,16375767154),(522,188022394642514),(526,12987588814957059964960),(538,432),(545,12987016787981905813536),(550,1135030266030686301),(552,62480003920862672815812206777862651959),(557,563003285641101341),(559,508960090113040416),(561,129206576603275),(565,70730425570698803507068954),(572,5973401625),(577,544997684231667760),(580,1135026959375073312),(588,12987588745134581940303),(589,69823804902845404135481369),(604,1540350933690376280),(605,134155586650226),(607,1058466323317743731),(608,8080367511959618904096),(613,309521584070644009649404862496),(626,65894057930196371574030368),(628,15436898419),(629,15705333875),(632,9298276025714439249980),(643,4612194978516896579613),(651,53332220182560),(653,819739804778512417),(657,63228026224727),(661,563003285842821152),(669,9799065713),(690,9150593980686123450457),(698,132502762119214),(699,1135037413930401981),(710,1135036313881682090),(716,950359589014364275),(725,1017933926604423282),(726,9298276030116244635762),(731,309519165923789313519502458912),(745,1139528917520367730),(747,990912328974418034),(756,56628607377455),(757,309519165923789312967598931985),(758,129207784177803),(773,1117016967099867250),(775,1396172513092231215),(776,4612231017210728636476),(777,9150666051477992169518),(797,138548934877277),(798,767592345856524664549379858479),(799,71032952232041246001872943),(815,544998782669348889),(819,12987016787981905428497),(822,123705394077835),(824,88519075405915),(825,14429692049),(829,3547447),(831,704545),(835,103915459821614),(840,34155733486843123370377230),(841,111230030490288337657126959),(845,1499271),(846,1085494517078237230),(848,1080987069696835665),(850,3514703),(855,3514711),(865,7626800098753644282063944331755574),(866,8634058125027579084846),(868,8523413684433464639535),(871,69823804979453883109654575),(874,9799065646),(875,3449191),(882,71032952232058840738758770),(884,114363102445614),(885,2974049),(890,1053968764359983142),(913,87971266175022),(916,8338910223695174844530),(919,7140032177226632345236223594078240),(926,8523413693780991590447),(931,70730646931628243549503534),(940,1117015867252736089),(945,413),(951,120407261847691),(956,614085967374930066595136536608),(971,126458200178759),(993,8892371074009248358446),(994,127005002620974),(998,131951059410991),(1024,120960977100914),(1026,118761685925959),(1029,9150621011629736509529),(1036,14429536390),(1037,1761418),(1038,1253462),(1040,136351656902706),(1042,579422134970316159343226077299),(1053,3481959),(1062,127007620407462),(1074,12618617908535617060951),(1088,8080637785666051260531),(1096,3514721),(1097,3449143),(1101,37783396492986990186659865),(1105,131955220553809),(1107,3481903),(1108,113809252540550),(1115,3449175),(1118,3547439),(1119,1116992769656299574),(1124,428),(1128,87971266125870),(1130,10268786822),(1142,2892111),(1154,8265069170115585171488),(1158,12618581872588349956121),(1161,129206173802669),(1162,4612167953620597448730),(1170,8634062630277010899082),(1180,12282052742),(1181,1499274),(1193,123155772538913),(1195,9298240006267967348906),(1197,3481963),(1202,3416427),(1203,129207314800787),(1207,13892706350),(1209,1035945567341592590),(1219,3758546994),(1220,15503999111),(1223,123709890445454),(1238,8486511163792654278743),(1247,53332488683552),(1259,12013617286),(1262,1540297598853234713),(1265,1117024664621293736),(1285,109412398870107956041179215),(1292,1085496717980950733),(1296,129207382007947),(1310,123155504037921),(1336,118205620953177),(1344,129208120270962),(1397,8523413693231168536710),(1417,1135039063399309484),(1421,136351656902713),(1434,117659959230603),(1438,106390084321065885076029457),(1440,127007553347719),(1464,10738679943),(1472,10537279627),(1489,134154512908402),(1504,100949106403997718168330257),(1505,1117015863091470423),(1513,9298167934925336166493),(1521,13356577678601401155626),(1552,1058466873409659027),(1591,9150233632238566301712),(1596,1058473471284658290),(1601,113259361722383),(1605,119857237205085),(1608,1058466322579603590),(1622,80274080784518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x482010c0210975 0x187c019405b8102 0x1ee27481290b1a 0x255a010c02101b9) (w 0x1ec0af86250c3e 0x1ee048803309d2 0x119a04ec797033d 0x2944b7898f001a)) (q (w 0xf1431280248147 0x28c02289250342 0x29403d81cf0c3e 0x1743d840258066) (w 0xb9c110405d8f46 0x1e8c09286c5029a 0x71c46486af0232 0x73c1e3895b008e))) (q (q (w 0x9408c86250c3e 0x1e5c14540258066 0x1e8c1378047878a 0x1ec02385ac80f7) (w 0x8c00a84e7014e 0x71c3d18025014a 0x135c37440158066 0x1d1a011c96f033a)) (q (w 0x31c01184e701e6 0xcc03a8125006a 0x8e00a8025038e 0xe4408f80c7031d) (w 0x1b5409b4035804a 0x1e2a023c14d017a 0x1e5c4ee40758d86 0x11c03dc7550f62)))) (q (q (q (w 0x71c3d188c90d5e 0xca011c0230066 0x21413440478c4a 0x2c6c03a84350cf6) (w 0x71c08a87630e2a 0xd42738015004a 0xcc3128023018e 0x1eca00ac0330c46)) (q (w 0x1e843d2876b122a 0x2743d840238f56 0x861ff8020804b 0x5201ac3f90e7d) (w 0x1d6075806980d2 0x774139818b0049 0x20ec034815100ea 0x5409580cf078e))) (q (q (w 0x11c00a809b038e 0x1eaa00ac0330c46 0xd843d2402597c6 0xce3d587a10f66) (w 0x1eb43d080350f65 0x18443d240358f56 0x2012023c7b30f4e 0x2c440040698846)) (q (w 0x5c34e407587c6 0x15dc2cb40178126 0x256c01287ac810b 0x25bc0194025878e) (w 0x1eb403a86270202 0x6fc04b81c1037a 0x28407880910342 0x162019c01501de))))) (q (q (q (q (w 0x1dc0d281050036 0x4cc306840480b3 0x6fc04b81c10066 0x3c4050815b00b2) (w 0x382019c01501de 0x58a02cc96f0d0e 0xcc3e2818113ae 0x1840b84075802a)) (q (w 0x71c008819b00ea 0x22030c0150066 0x18403ac10702d2 0xce00a80330f8a) (w 0x12ec030c4db0049 0x48c0db825f0342 0x2840e9805b0102 0x54019815702b2))) (q (q (w 0x16e3e280088067 0x31c05a801501de 0x187c08b836480ef 0x240e386130f46) (w 0xcc05a80c7002a 0x74c00486130046 0x2d406380770142 0xcc07280a5017e)) (q (w 0x1a941b94023802a 0x1a845e988c906f2 0x1664193805300d6 0x78c48981b50c46) (w 0x16430d815302c6 0x71c008815901de 0x1ae035812c8067 0x1dfa022c045015d)))) (q (q (q (w 0x188c022409184da 0x164011861b0066 0x71c00880ef00ee 0x2f404a4033802a) (w 0x2344070800901ee 0x1f1403580330272 0x5400880ef00ee 0x6840124033838e)) (q (w 0x186c0ad831f09b6 0x5401981d30046 0x1c8c081402581de 0x18408540458272) (w 0x8c30d81a1004a 0x8e00a803303a6 0x8c3e281b700e9 0x16a012c033002a))) (q (q (w 0x9405a80c70046 0x6ec1674023802a 0x3844eb82bb01ee 0x1dc31087c30f62) (w 0x55407785750336 0x71c00a801102b2 0x21400540118046 0xc0c0df82df109a)) (q (w 0x84c34e801712de 0x56c0b780930a4e 0x18840d681c701de 0x8c00a80110c3a) (w 0x2406381068017 0x540b4800b0f8a 0x2244039400b8022 0x2243b586251192)))))) (q (q (q (q (q (w 0x71c3d181570246 0x4430e86210016 0x48c04480450046 0x55c01180110c4a) (w 0x40c140400b8016 0x5e40f8806708d6 0x2200bc625089a 0x2fc0638017016a)) (q (w 0x6b400580e5014a 0x8c008861d0c42 0x1c40e380150f46 0x1dfc1c687aa8017) (w 0x7b2008c7a90f62 0x153200ac3c7114e 0x1ec200bc345011e 0x8e3d287a70506))) (q (q (w 0x5c07081e11625 0x5e5108099011e 0x2c1a081dd027d 0xce1a18148804b) (w 0x1eca022c3410465 0x85c2cb40238046 0x4dc009807e80b3 0x186656813680b7)) (q (w 0x32c068806781f2 0x1e9c645844280d7 0x52c03540718f42 0x1ce0a381b880d7) (w 0x2203ac1811035 0x1c2030c0610396 0x52038c7ad02f6 0x1f340c981a11906)))) (q (q (q (w 0x228c2158318802b 0x103c3d387970eaa 0x64c0d0804c80ef 0x24e0c08818810b) (w 0x224400580710011 0x107c36440719192 0x64c02180af0212 0x2c038800709d6)) (q (w 0x1d406886730c36 0x141c3d340718f46 0x241204ac7a10f66 0x25e00487ad017a) (w 0x25444082410fc5 0x51c4c4876b0a8e 0x145b880c10326 0x103c30d8181012e))) (q (q (w 0x5ec057409580e2 0x4da04cc00b0012 0x26204ec05f0396 0x103c04e80950c36) (w 0x5640e1409980e2 0x28609f8193047e 0x27404c80a3800a 0x2c038840f012a)) (q (w 0x25644080ae80e3 0x140c989890a8e 0x60403a87a3012e 0x275c09f40978c36) (w 0x52053c00b0133 0x1c400580a7000e 0x1400a4097812e 0x560058071012e))))) (q (q (q (q (w 0x32c038c0770f45 0x3440384097817a 0x25c00480718182 0xde2056c0150302) (w 0x10c01b80631146 0x240c98b810342 0x54056861b012e 0x3aa01bc01500e2)) (q (w 0x1340d08193068e 0x2c01b87cd002a 0x143e68084809b 0x2c00a8037009a) (w 0xde05280ae802b 0x25200ac61b002a 0x34c0c680eb0086 0x33c00a861b0012))) (q (q (w 0x186c01b80150192 0xde454804a802b 0xf2c3e986670e85 0x113417387ad0516) (w 0x23240a286c91122 0xd0404e8b3509d6 0x1e8c004818103a2 0x5430d800b006e)) (q (w 0x1d5423c845a806f 0x12e0e280bd0ed6 0x1eac2378c210f49 0x1cfc0248667167a) (w 0x1d8c37b88c91122 0x1d541a489be809b 0x1340e280bd0c76 0xdc3d687b30f4e)))) (q (q (q (w 0xde00a861b0016 0x143427585470325 0xbfc00c8079070a 0xde00a8037000a) (w 0x1bd400680690911 0x240b281810682 0x18e3d387a90efe 0x186c01b80150016)) (q (w 0x2743e6801e806f 0x1e9c00481810682 0x186c01b87ad0f66 0x13200fc0150016) (w 0x1eb43d987a70096 0x2c06587a30c36 0x243200fc01f002a 0x1abc3aa842b0982))) (q (q (w 0x3043d187a71192 0xaa00fc01f01a2 0xae3d180bf01ca 0xde05280f901a2) (w 0x114012401f803e 0x1e9c0138488808b 0x1a6c02280d30f46 0x3e400f80150c36)) (q (w 0x235200ac01f0d36 0x6e40818953013a 0x4e409b80130002 0x10ac34887a0803f) (w 0x59c193846f0f4e 0x2f405487550312 0x409780090f5a 0x4dc00980530cfe))))))) (q (q (q (q (q (q (w 0x14ec09b40278272 0x1e9a025c7ad0272 0x1d5433f8001005e 0x2324357804b017a) (w 0x12e4b987a0805f 0x54013c027005d 0x1b446a8a3c805f 0xbc034c1d1009b)) (q (w 0x5409c81370026 0x2fc08a8952805f 0x5600a802f00db 0x1e9c3d88a7108bd) (w 0xdd400a87a10f5a 0x1b3c008402f802a 0x1b5c03a801189d6 0xbc00a800b00a2))) (q (q (w 0x2f43aa40718f5a 0xbc1a080090cbe 0x1ec403887a30efe 0x148c3d2402f802a) (w 0x1c43d18429005e 0xbe00a87a70f62 0x1abc3d384c10971 0x3043d18bc31192)) (q (w 0xdc00a802f01a2 0xd94022829c805f 0xbc00a80d30f46 0xbc04d802f019e) (w 0x540368026802b 0x4dc064803c804f 0x1a4013402f8272 0x4e403681370026)))) (q (q (q (w 0x9e3108015802a 0x26fc45f860f1015 0x1e1a01bc4350cf6 0x19ec36480370c7a) (w 0x11bc06284351636 0x11b40b584eb083e 0x2402181811102 0x2201bc00b0326)) (q (w 0x11c3d840458302 0x261c10d80fd0576 0x18743bf80c51636 0x5401380370012) (w 0x1e841ca8c6e808f 0x35c0a2877909ca 0x2401d809d026e 0x1e8c01380370326))) (q (q (w 0x1e8a01bc7a7008e 0x32c3ac80478982 0x1a601b80bd004e 0x1e8c034861d009d) (w 0x9c00a80cb0eb2 0x59a034c037017a 0x1abc2378415078a 0x1d72038c8c9137e)) (q (w 0x1a43f287870cbe 0xdc05e80cb0f46 0x187400a4037804e 0x1e8c060808280d3) (w 0x1d6013803701a2 0x13e3d18759009d 0x1d406880690182 0xde3d38037004e))))) (q (q (q (q (w 0x12fc49d407581a6 0x352041c03700ea 0x2e04059814b089a 0x256061872e810b) (w 0x224404a80851275 0x188430e80d31192 0x20e0418037002a 0x25649c80d3097d)) (q (w 0x1e9a041c0830f4d 0x30c0c68759008e 0x209444080430376 0xdc005817b01a6) (w 0x21439740478106 0x3243ac8009011a 0x232444886af0186 0x11c30e8075004e))) (q (q (w 0xdc0678015006e 0x1e9426587b2806f 0x15ec31087a70f62 0xdc02289670a6a) (w 0xcc2023c069002a 0xcd421384250736 0x19c429583cb01be 0x1e943d984890e7e)) (q (w 0x1e8c07d861d0f4e 0x34409b824f0036 0xdb429a804700f2 0x18a00dc015006e) (w 0x13ac367861d0196 0xdc00d80150016 0x2c1a08098808f 0x18c013829c80c7)))) (q (q (q (w 0x11c3d180370036 0x9c00180a2804f 0x1532001c00b0036 0x23c23183430b16) (w 0x6e00a80c90012 0x1d6446486af0971 0x5406980c30c42 0xc01b801b004a)) (q (w 0x3e4001c003019e 0x294015401b81a2 0x56a001c01b0006 0x49c1de852500b2) (w 0x624045854500ae 0x2f405481bb12a6 0x12fc022805b13ae 0x400a800b012a))) (q (q (w 0xc09c81370026 0x11405e804e8037 0x4dc0098001003e 0x5431080030272) (w 0x17c51e401b8036 0x9e06480c30012 0x4e409b80130036 0xef413a401b8006)) (q (w 0x85c0c480570a8a 0x91c16d89ac8057 0x254c093815b0056 0x243bf80bd0152) (w 0x275c07581a11276 0x13a40cb85ed00b6 0x400a800b0036 0x4dc00980530cfe)))))) (q (q (q (q (q (w 0x209200dc0030272 0x64a015c17b025e 0x2f400480378076 0x5400f8621009e) (w 0x4dc00d802b0026 0x2c00180010272 0x4e409b8013004e 0x56001806d0006)) (q (w 0x74409b80130099 0x5403680138272 0xdc05040038006 0x6145108008802b) (w 0x189400b80088037 0x6c2458093019a 0x2bac02540178006 0x3fc099815702fa))) (q (q (w 0x53c09b89d700a6 0x2a40c4832704de 0xc00b84bf008a 0x1fc4c7401b8016) (w 0x11405481670036 0x5c25f80030016 0x5e00b84bf1276 0x13c200dc61f0005)) (q (w 0xaec00d80030c46 0x7e00b80450322 0x60c15d818d09e1 0x32400d800902c2) (w 0x1ec200bc017003e 0x188c00fc7550cbe 0xc04987a30efe 0x324312803c804f)))) (q (q (q (w 0xc00b8101004e 0x1e9444d87b0802f 0xae58d87550f66 0x24e40e884d708c5) (w 0x5e0018017004e 0x9e001866d0011 0x1eca01bc6230005 0x18943d587a10d26)) (q (w 0xc01387630dee 0x9e00d800b002e 0x5c0138007014d 0x1ea40b286f4800f) (w 0x10fc21082e70efe 0x2c275873d0006 0x36003800d002e 0x2c6c312801105dd))) (q (q (w 0x1cf402886d7001a 0x1c00b84eb0016 0x7c3bf400d8006 0x343d180370023) (w 0x1abc012805c801b 0x3406980371192 0x344003c017000e 0x3400887a2801b)) (q (w 0x1e00380cf006e 0x2f406080450029 0xc061814d026e 0x3e4001c0070016) (w 0x1e8c00d802a800f 0x29400380cf01a2 0x1eb2001c0370006 0x1e843d4873f05e6))))) (q (q (q (q (w 0x1a006c7a30efe 0x1ea001c0030182 0x1e3aa87a9057a 0x150426d81a10041) (w 0x4619685531416 0x561ee811b1035 0xde400bc46f0bad 0x228c0008359014a)) (q (w 0x188400dc0030c36 0x10dc00083b0803f 0x863aa87a70f62 0x12244df80a5002d) (w 0x8430e80010006 0x1d5400f87b1086e 0x6436440178f4e 0xc6454082e703aa))) (q (q (w 0x1e8c215800b00ee 0x18844518755002e 0x1e9200cc7a70006 0x6e409b824500ca) (w 0x6409c8953017e 0x1e8c21580030c42 0x663aa87a7002e 0x1d543d3842b0a2d)) (q (w 0x146c0028142803f 0x254c51e80bf013a 0x228a002c0030016 0x64002801f0c42) (w 0x663d380170f46 0x643d88055000d 0x1e9c00b87a30856 0x5e3bf87550016)))) (q (q (q (w 0xf401f40198c46 0x53c06580d1003f 0x59428883690043 0x2c00a801d0f52) (w 0x2200ac7ad0006 0x10430580259312 0x1c30f801d1502 0xc00580150f46)) (q (w 0x1ec400b877f0f42 0x1e00b86250032 0x1d8c37b80210d25 0x1eac005861f0f66) (w 0x1e8c21681c8802b 0x1d543d08003002a 0x1ec458d80170efe 0x5c31280070032))) (q (q (w 0x24ea00ac0d3000f 0xc00bc0ed02c2 0xc00b80068033 0x16dc237816a802f) (w 0x24ec01782bb0086 0x3b405281bb0332 0x1bac24c401d8006 0x1e9426d84751416)) (q (w 0x186c3d9801d0362 0xc3d680170f56 0x1e8c21580070f42 0x18843aa87a7002a) (w 0x254c0ba807c802b 0x974448873f03e6 0x10dc06987a31192 0x1e843d380150f62)))))))) (q (q (q (q (q (q (w 0x187c00ac0070eaa 0x4404387a4802f 0x1eb400b87b30d26 0x1bdc3d580ed0f42) (w 0xc1bb89650ec6 0x1c00a80190c46 0x1e00a86250016 0x2a040d180ab0049)) (q (w 0x32440a440118006 0xc5c31f81730012 0x16ac50c82e50a4a 0x2a04055800b014a) (w 0xac437240158006 0x1ca4040815b0a4e 0x2a040cb80ab002a 0x93a00ac0030c3a))) (q (q (w 0xb841d1401780ca 0x1e9c03884888033 0x188c30d875508f2 0x7600380d90f46) (w 0x1bc2e9821b1041 0x1c001836d0072 0x8402a87a28043 0x1dfc276861f0aca)) (q (w 0xc003836d0072 0x8600e87b10eaa 0x2423c82ff0935 0x95c01980ab0f46) (w 0xe43bf800b1502 0x1d54001800706da 0x10e43d340278f62 0x114403784230912)))) (q (q (q (w 0xdb401c877f0226 0xae3b187150006 0xac3d1847900a9 0x1ec401084350cf6) (w 0x1dfc00e8b1b0eaa 0xc003836d0072 0x163c0ca89e2803b 0x2d0417f8c7903aa)) (q (w 0x2a0401980ab0012 0x29400b40098006 0x1e9c12580178006 0x1dfc010c0030016) (w 0xe430d86210c46 0x178400e800706da 0xc016402b8006 0x86c048402d89ce))) (q (q (w 0x2c0528341027e 0xc003836d0072 0x188c12587a6805f 0xe43bf85e10016) (w 0xb6016800306da 0xb40b282e1005d 0xdb401c877f0f52 0x188400e802b0016)) (q (w 0x17a2015c003000e 0xdb401c877f1636 0x1ea40158003000e 0x254a00ec00b003a) (w 0x7409c81b90c3e 0x188c07c80128057 0x7454080271312 0x1ec2013c003000e))))) (q (q (q (q (w 0x9c002862300aa 0x1dfc33f800108f2 0xc1b68039003a 0x180a002c0070eaa) (w 0x16ec102855f0052 0x27c1788ba3001e 0x9ec1068403078a 0x1eb410d824301b6)) (q (w 0x1abc310809104d6 0x1ec438f88bd0cf6 0x643b184351192 0x1ecc00287a902ca) (w 0x19fc00587550056 0xdb401c801d0efe 0x92002c003000e 0x1045408005017a))) (q (q (w 0x4431340078006 0x3c0628014801f 0x12004c0050012 0x186c003400f818a) (w 0x3043b788d4800f 0x1d8c37b80490296 0x143d387ab0f66 0x3040a140118016)) (q (w 0x186c00840158682 0x2f400f4019800e 0x7e0a5801d8182 0x1ecc3d285eb0e7e) (w 0x2c3d387ab0f5a 0x3e40304025800a 0x186c00c8024804f 0xc41fd4007800e)))) (q (q (q (w 0x1e9c3d8829306ca 0x3c3d187630d82 0x322a00cc0070006 0x10a41fd841d00e6) (w 0x1d8c360800f0f46 0x6400387a70f62 0x6400880248033 0x1c2003c0070012)) (q (w 0x3c3d180230852 0x188430e87a70f62 0x29400a4007800e 0x4600280030016) (w 0x50a00ac01d0009 0x2c06080f9013a 0x600080050006 0x4a00ac1390029))) (q (q (w 0x540034013822a 0x10a443240198c42 0x86c13687a702ba 0xec0ad80eb0a4e) (w 0x16c09b808901ee 0x224c45b80bf027a 0x402887b10206 0x4c00c8009002a)) (q (w 0x1c09c867f0efe 0x12000c0050016 0x2f40334007803e 0x26002814b0182) (w 0x1eb439f83a10905 0x1f343d387a90f62 0x4005861b0012 0x8400d800c8013)))))) (q (q (q (q (w 0x1784005877f0f4e 0x189c0008009000e 0x24012400d8012 0x4401a4015801a) (w 0x3400387cd002a 0x72003c00b0012 0x1e00280070272 0x304013806b0009)) (q (w 0x1a004c005017a 0x23b4186400d8c42 0x1e843d883951782 0x1e8c3d387a90e7e) (w 0x4005800d001e 0x1874003400d8012 0xfd436b839e801f 0x1441d6852b0bc6))) (q (q (w 0x1ecc3d28165039a 0x1ea439f80170f62 0x15ec005877f0f4e 0x14d4007800d0012) (w 0x400380030c42 0x14011881c8007 0x18840018011001e 0xd4a001c007001a)) (q (w 0x4dc01d80eb0436 0x4c05f816500b6 0x1ea408181390efe 0x2c00080090006) (w 0x53400e4001800a 0x43128001000a 0x50186 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z353,(R Z1420 u32 32),Z2345,Z3589⟩,⟨Z653,Z1792,Z2630,Z3832⟩,⟨(R Z967 u81 81),(R (R Z2008 u111 111) u119 119),Z2878,Z4038⟩⟩,⟨⟨Z159,Z1245,(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u75 (R u65 Z434 65) 75),Z1464,Z2371,Z3683⟩,⟨Z707,(R u98 Z1840 98),(R Z2673 u50 50),Z3874⟩,⟨Z1023,Z2031,(R (R Z2933 u59 59) u61 61),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u81 81),Z2256,Z3339⟩,⟨(R u79 (R u75 Z543 75) 79),Z1508,Z2446,Z3758⟩,⟨Z795,Z1893,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R Z1070 u81 81),Z2060,Z2971,Z4112⟩⟩,⟨⟨Z329,Z1337,Z2320,Z3531⟩,⟨(R u75 Z598 75),(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3800⟩,⟨Z926,(R u98 Z1938 98),Z2773,Z3935⟩,⟨(R u82 Z1120 82),Z2106,Z3071,Z4136⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1192,(R u98 Z2160 98),(R u128 Z3214 128)⟩,⟨Z363,Z1429,Z2357,Z3613⟩,⟨(R u79 Z658 79),Z1799,(R Z2644 u123 123),Z3839⟩,⟨(R u18 Z981 18),Z2013,(R (R Z2884 u55 55) u64 64),Z4044⟩⟩,⟨⟨(R u1 Z206 1),Z1262,Z2229,Z3317⟩,⟨(R u75 (R u65 Z447 65) 75),(R Z1473 u61 61),Z2377,Z3718⟩,⟨Z719,Z1855,Z2681,Z3880⟩,⟨Z1037,Z2042,Z2947,(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z277,(R u18 Z1303 18),Z2269,Z3445⟩,⟨(R u79 (R u75 Z550 75) 79),Z1532,(R Z2458 u64 64),Z3762⟩,⟨(R u79 Z807 79),(R Z1900 u97 97),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u18 Z1087 18),Z2074,(R Z2989 u50 50),Z4118⟩⟩,⟨⟨Z333,(R (R Z1364 u11 11) u59 59),(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨Z625,Z1751,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨(R Z941 u17 17),(R u98 Z1948 98),Z2781,Z3945⟩,⟨Z1146,(R Z2115 u97 97),(R (R Z3093 u59 59) u64 64),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1214,Z2172,(R u128 Z3218 128)⟩,⟨Z401,(R Z1442 u96 96),Z2362,Z3635⟩,⟨Z664,(R u34 Z1815 34),Z2652,Z3849⟩,⟨(R u82 Z998 82),Z2018,(R u128 Z2903 128),Z4053⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2236,Z3324⟩,⟨Z460,(R Z1494 u95 95),Z2381,Z3724⟩,⟨(R u79 (R u75 Z751 75) 79),(R Z1875 u33 33),(R Z2697 u114 114),Z3884⟩,⟨Z1052,Z2046,(R (R Z2960 u123 123) u125 125),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1319 82),Z2276,Z3473⟩,⟨(R u79 (R u75 Z556 75) 79),Z1536,(R u128 Z2475 128),Z3773⟩,⟨(R Z829 u96 96),(R u34 Z1910 34),Z2753,Z3923⟩,⟨(R u82 Z1103 82),Z2091,Z2995,Z4123⟩⟩,⟨⟨(R u79 Z340 79),(R u75 Z1375 75),Z2330,Z3572⟩,⟨Z638,Z1766,Z2598,Z3816⟩,⟨Z952,(R Z1979 u55 55),Z2788,Z3951⟩,⟨(R Z1155 u55 55),(R u34 Z2125 34),(R u128 Z3110 128),Z4160⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z1234 u96 96),(R (R Z2196 u11 11) u59 59),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z406,Z1447,Z2367,Z3661⟩,⟨Z675,(R u98 Z1829 98),Z2664,Z3861⟩,⟨(R u82 Z1008 82),Z2025,Z2912,Z4060⟩⟩,⟨⟨(R u65 Z231 65),Z1277,Z2250,Z3331⟩,⟨(R Z506 u66 66),(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3738⟩,⟨Z777,Z1882,Z2707,Z3896⟩,⟨Z1063,Z2054,(R (R Z2964 u123 123) u125 125),Z4105⟩⟩,⟨⟨Z316,(R u82 Z1328 82),(R Z2299 u61 61),Z3493⟩,⟨Z565,(R u63 Z1568 63),(R Z2483 u111 111),Z3789⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z2761,Z3929⟩,⟨(R u82 Z1113 82),Z2097,(R Z3012 u114 114),Z4129⟩⟩,⟨⟨(R u79 Z344 79),Z1398,Z2336,Z3578⟩,⟨(R u79 Z648 79),Z1780,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z962,Z1985,(R Z2805 u114 114),Z3959⟩,⟨(R Z1176 u95 95),(R u34 Z2137 34),Z3194,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,(R u98 Z2154 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z357,Z1423,Z2348,Z3591⟩,⟨Z654,(R Z1794 u97 97),Z2636,Z3833⟩,⟨(R Z969 u81 81),(R (R Z2009 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),Z4039⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2223,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u65 Z441 65),(R Z1469 u61 61),Z2374,Z3684⟩,⟨Z712,(R u98 Z1841 98),Z2678,Z3875⟩,⟨Z1025,Z2039,(R (R Z2934 u59 59) u61 61),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),Z2257,Z3341⟩,⟨(R u79 (R u75 Z544 75) 79),Z1509,Z2448,Z3759⟩,⟨(R (R Z798 u15 15) u32 32),Z1894,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨(R Z1072 u81 81),Z2063,Z2972,Z4113⟩⟩,⟨⟨Z330,Z1341,(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨Z617,(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3801⟩,⟨Z934,(R u98 Z1942 98),(R Z2776 u50 50),Z3936⟩,⟨(R u82 Z1121 82),Z2109,Z3085,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1201,(R u98 Z2161 98),(R u128 Z3215 128)⟩,⟨Z373,Z1430,Z2358,Z3620⟩,⟨(R u79 Z659 79),(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨(R u18 Z983 18),Z2014,(R u128 Z2899 128),Z4046⟩⟩,⟨⟨(R u1 Z207 1),Z1264,Z2230,Z3318⟩,⟨(R u65 Z449 65),Z1478,Z2378,Z3719⟩,⟨Z720,Z1860,Z2682,Z3881⟩,⟨Z1038,Z2043,Z2948,(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z282,(R u18 Z1306 18),Z2271,Z3469⟩,⟨(R u79 (R u75 Z551 75) 79),Z1533,(R Z2459 u64 64),Z3763⟩,⟨(R u79 Z808 79),(R Z1901 u97 97),(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨(R u18 Z1089 18),Z2076,(R Z2990 u50 50),Z4119⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1366 u11 11) u59 59),(R Z2327 u125 125),Z3542⟩,⟨Z626,Z1754,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩,⟨Z948,(R u98 Z1949 98),Z2782,(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z1151 u55 55),(R Z2116 u97 97),(R (R Z3094 u59 59) u64 64),Z4156⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1215,(R Z2191 u59 59),Z3222⟩,⟨Z402,(R Z1443 u96 96),Z2363,Z3637⟩,⟨Z669,(R u98 Z1826 98),Z2653,Z3854⟩,⟨(R u82 Z999 82),Z2019,Z2904,Z4055⟩⟩,⟨⟨(R u65 Z225 65),Z1271,Z2240,Z3325⟩,⟨Z472,(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3733⟩,⟨(R u79 (R u75 Z755 75) 79),(R Z1877 u33 33),(R Z2699 u114 114),Z3885⟩,⟨Z1053,Z2047,(R (R Z2961 u123 123) u125 125),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2283,Z3488⟩,⟨(R u79 (R u75 Z557 75) 79),(R Z1548 u96 96),Z2476,Z3774⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),Z2755,Z3924⟩,⟨(R u82 Z1107 82),Z2093,Z2997,Z4124⟩⟩,⟨⟨(R u79 Z341 79),(R u75 Z1381 75),Z2331,Z3574⟩,⟨(R Z639 u15 15),Z1777,Z2604,Z3817⟩,⟨Z953,(R Z1982 u55 55),Z2789,Z3952⟩,⟨Z1156,(R u34 Z2128 34),(R u128 Z3114 128),Z4161⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1235,(R u75 Z2200 75),(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u1 Z423 1),Z1452,Z2368,Z3665⟩,⟨Z681,(R u98 Z1836 98),Z2665,Z3866⟩,⟨(R u82 Z1009 82),Z2026,Z2920,Z4061⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2252,Z3333⟩,⟨(R Z509 u66 66),Z1500,(R u63 Z2396 63),Z3739⟩,⟨Z788,Z1886,Z2710,Z3901⟩,⟨Z1064,Z2055,Z2965,Z4108⟩⟩,⟨⟨Z319,(R u82 Z1329 82),(R Z2300 u61 61),Z3495⟩,⟨Z584,(R u63 Z1571 63),Z2488,Z3791⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),Z2762,Z3930⟩,⟨(R u82 Z1114 82),Z2100,(R Z3015 u114 114),Z4131⟩⟩,⟨⟨Z345,Z1402,Z2339,Z3579⟩,⟨Z650,Z1789,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z963,Z1997,Z2859,Z3960⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3195,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1186,(R u98 Z2157 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z361,Z1424,Z2354,Z3595⟩,⟨(R u79 Z656 79),(R Z1795 u97 97),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z4040⟩⟩,⟨⟨Z194,Z1248,Z2224,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u75 (R u65 Z443 65) 75),(R Z1470 u61 61),Z2375,Z3686⟩,⟨Z713,Z1850,Z2679,Z3876⟩,⟨Z1027,Z2040,(R (R Z2935 u59 59) u61 61),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z244,(R u18 Z1297 18),Z2259,Z3384⟩,⟨(R u79 (R u75 Z545 75) 79),Z1510,Z2450,Z3760⟩,⟨(R u79 Z804 79),Z1898,Z2736,Z3909⟩,⟨(R Z1074 u81 81),Z2064,Z2977,Z4114⟩⟩,⟨⟨(R u79 Z331 79),Z1343,(R Z2324 u111 111),Z3538⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3803⟩,⟨Z935,(R u98 Z1943 98),(R Z2778 u50 50),Z3938⟩,⟨Z1129,(R Z2112 u97 97),Z3086,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1211,Z2166,(R u128 Z3216 128)⟩,⟨Z393,Z1436,Z2359,Z3632⟩,⟨(R u79 Z660 79),(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨(R u18 Z985 18),Z2015,(R u128 Z2900 128),Z4048⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2233,Z3319⟩,⟨(R u65 Z450 65),Z1481,Z2379,Z3721⟩,⟨Z721,Z1866,Z2683,Z3882⟩,⟨Z1039,Z2044,Z2958,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1308 18),Z2273,Z3470⟩,⟨(R u75 Z554 75),Z1534,(R Z2460 u64 64),Z3765⟩,⟨(R u79 Z810 79),(R Z1903 u97 97),(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨(R u18 Z1094 18),Z2077,Z2992,Z4120⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1367 u11 11) u59 59),(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨Z628,Z1763,Z2594,Z3810⟩,⟨Z949,Z1958,Z2783,Z3949⟩,⟨(R Z1153 u55 55),Z2117,(R (R Z3096 u59 59) u64 64),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1218,(R (R Z2193 u11 11) u59 59),(R Z3228 u125 125)⟩,⟨Z403,(R Z1445 u96 96),Z2364,Z3639⟩,⟨Z671,(R u98 Z1827 98),Z2655,Z3858⟩,⟨(R u82 Z1000 82),Z2020,(R u128 Z2905 128),Z4056⟩⟩,⟨⟨(R u65 Z226 65),Z1273,Z2241,Z3327⟩,⟨Z486,(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3735⟩,⟨(R u79 (R u75 Z761 75) 79),Z1880,Z2700,Z3886⟩,⟨Z1057,Z2052,(R Z2962 u123 123),Z4103⟩⟩,⟨⟨Z307,(R u82 Z1323 82),Z2285,Z3489⟩,⟨(R u75 Z558 75),(R Z1552 u96 96),(R u128 Z2477 128),Z3784⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z2756,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1108 82),Z2094,Z2998,Z4127⟩⟩,⟨⟨Z342,(R (R Z1389 u95 95) u123 123),Z2332,Z3575⟩,⟨(R u79 Z646 79),Z1778,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z960,(R Z1983 u55 55),(R Z2802 u114 114),Z3956⟩,⟨Z1158,(R u34 Z2131 34),(R Z3121 u123 123),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1236,(R u75 Z2205 75),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u1 Z424 1),Z1453,Z2369,Z3680⟩,⟨Z687,(R u98 Z1837 98),(R Z2670 u50 50),Z3868⟩,⟨(R u82 Z1011 82),Z2028,Z2922,Z4063⟩⟩,⟨⟨(R u65 Z233 65),(R Z1282 u81 81),Z2254,Z3335⟩,⟨(R u79 (R u75 Z539 75) 79),Z1506,(R u63 Z2399 63),Z3745⟩,⟨Z790,Z1887,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z1065,Z2056,Z2966,Z4109⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1331 82),(R Z2302 u61 61),Z3496⟩,⟨(R Z588 u11 11),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3794⟩,⟨Z917,(R u98 Z1936 98),Z2767,Z3931⟩,⟨(R u82 Z1115 82),Z2102,(R Z3016 u114 114),Z4132⟩⟩,⟨⟨(R u79 Z346 79),Z1403,Z2341,Z3582⟩,⟨Z651,Z1790,Z2623,Z3830⟩,⟨(R Z964 u81 81),(R (R Z2005 u111 111) u119 119),Z2871,(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3196,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1189,(R u98 Z2158 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z362,Z1428,Z2356,Z3596⟩,⟨(R u79 Z657 79),(R Z1796 u97 97),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u18 Z972 18),Z2011,(R (R Z2883 u55 55) u64 64),Z4041⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u17 17),Z2228,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R u75 (R u65 Z446 65) 75),(R Z1471 u61 61),Z2376,Z3716⟩,⟨Z718,Z1852,Z2680,Z3878⟩,⟨Z1032,Z2041,(R (R Z2938 u59 59) u61 61),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z275,(R u18 Z1299 18),Z2265,Z3439⟩,⟨(R u75 Z548 75),Z1519,(R Z2456 u64 64),Z3761⟩,⟨(R u79 Z805 79),(R Z1899 u97 97),Z2745,Z3912⟩,⟨(R u18 Z1081 18),Z2065,Z2978,Z4115⟩⟩,⟨⟨Z332,(R Z1363 u59 59),(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨Z624,Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨Z937,(R u98 Z1944 98),(R Z2779 u50 50),Z3939⟩,⟨Z1135,(R Z2114 u97 97),(R (R Z3092 u59 59) u64 64),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1212,Z2170,(R u128 Z3217 128)⟩,⟨Z399,Z1440,Z2361,Z3633⟩,⟨Z663,(R u34 Z1811 34),Z2647,Z3848⟩,⟨(R u82 Z997 82),Z2016,(R u128 Z2902 128),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1267,Z2235,Z3321⟩,⟨(R u65 Z452 65),Z1490,Z2380,Z3722⟩,⟨Z722,Z1867,Z2692,Z3883⟩,⟨Z1051,Z2045,(R (R Z2959 u123 123) u125 125),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1316 82),Z2275,Z3471⟩,⟨(R u79 (R u75 Z555 75) 79),Z1535,(R u128 Z2473 128),Z3771⟩,⟨(R u79 Z812 79),(R u34 Z1906 34),(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨Z1100,Z2080,Z2994,Z4122⟩⟩,⟨⟨Z336,(R u75 Z1370 75),Z2329,Z3559⟩,⟨Z637,Z1765,Z2597,Z3813⟩,⟨Z950,Z1971,Z2787,Z3950⟩,⟨(R Z1154 u55 55),(R u34 Z2122 34),(R u128 Z3109 128),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1227,(R (R Z2195 u11 11) u59 59),(R u63 Z3246 63)⟩,⟨Z404,(R Z1446 u96 96),Z2365,Z3641⟩,⟨Z674,(R u98 Z1828 98),Z2656,Z3860⟩,⟨(R u82 Z1007 82),Z2021,(R Z2908 u119 119),Z4059⟩⟩,⟨⟨(R u65 Z227 65),Z1274,Z2242,Z3328⟩,⟨Z498,(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3737⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1881,Z2706,Z3895⟩,⟨Z1058,Z2053,(R Z2963 u125 125),Z4104⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R Z2297 u61 61),Z3491⟩,⟨(R u75 Z562 75),(R u63 Z1566 63),(R u128 Z2481 128),Z3787⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z2757,Z3928⟩,⟨(R u82 Z1109 82),Z2096,Z3001,Z4128⟩⟩,⟨⟨(R u79 Z343 79),Z1394,Z2333,Z3577⟩,⟨(R u79 Z647 79),Z1779,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z961,(R Z1984 u55 55),(R Z2804 u114 114),Z3957⟩,⟨Z1167,(R u34 Z2134 34),Z3177,Z4164⟩⟩⟩,⟨⟨⟨Z146,Z1242,(R u75 Z2211 75),(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u1 Z426 1),Z1455,Z2370,Z3682⟩,⟨Z701,(R u98 Z1839 98),(R Z2671 u50 50),Z3873⟩,⟨(R u82 Z1012 82),Z2029,Z2932,Z4064⟩⟩,⟨⟨(R u65 Z237 65),(R Z1285 u81 81),Z2255,Z3337⟩,⟨(R u75 Z541 75),Z1507,Z2435,Z3756⟩,⟨Z792,Z1892,(R (R Z2722 u55 55) u61 61),(R (R Z3903 u32 32) u96 96)⟩,⟨Z1069,Z2057,Z2968,Z4110⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1332 82),Z2307,Z3500⟩,⟨(R Z590 u11 11),(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨Z922,(R u98 Z1937 98),Z2768,Z3934⟩,⟨(R u82 Z1119 82),Z2103,(R Z3017 u114 114),Z4135⟩⟩,⟨⟨Z349,Z1404,Z2343,Z3585⟩,⟨Z652,Z1791,Z2624,Z3831⟩,⟨(R Z966 u81 81),(R Z2006 u111 111),Z2872,(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3197,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
