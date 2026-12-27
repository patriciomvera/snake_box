import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1908709 : Store4 := (node (node (node (node (node (lf 1138823) (lf 106115557105825) (lf 1153054011597390000) (lf 136354877866086)) (node (lf 7969714099905612644488) (lf 12322848423588720623686) (lf 3350935) (lf 7969714099905612644488)) (node (lf 129204361732267) (lf 999917878962077846) (lf 95667175669776) (lf 129204361732267)) (node (lf 1396149973103861782) (lf 1859683) (lf 117660227125306) (lf 1396149973103861782))) (node (node (lf 900812294115631238) (lf 11953940565911115726914) (lf 139104664576213) (lf 900812294115631238)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 3547567) (lf 8117414155484147122316)) (node (lf 11142112670088899674150) (lf 12765696389844770185298) (lf 119856968712216) (lf 11142112670088899674150)) (node (lf 136902151184567) (lf 1612345298024710182) (lf 15369502784) (lf 136902151184567))) (node (node (lf 113811198697611) (lf 127008023109831) (lf 141303956054201) (lf 113811198697611)) (node (lf 1876137) (lf 120410953375891) (lf 3539297) (lf 1876137)) (node (lf 106114751783085) (lf 1810525) (lf 100067235512366) (lf 106114751783085)) (node (lf 1414197357364871227) (lf 9150634525732254580904) (lf 16643981379) (lf 1414197357364871227))) (node (node (lf 954862087250813074) (lf 120410416455883) (lf 1153060609204125884) (lf 954862087250813074)) (node (lf 819750800968704134) (lf 48934106587159) (lf 3424627) (lf 819750800968704134)) (node (lf 16308986037) (lf 794719) (lf 105565330604086) (lf 16308986037)) (node (lf 139101174472861) (lf 132507057873101) (lf 131956025983066) (lf 139101174472861)))) (node (node (node (lf 1597579) (lf 141300197695665) (lf 1666398940121948258) (lf 16913350762)) (node (lf 7969822190145161560200) (lf 113813078204559) (lf 3326245) (lf 7969822190145161560200)) (node (lf 129205167055019) (lf 66526963769431) (lf 13087408144) (lf 129205167055019)) (node (lf 101167352037526) (lf 1089997568963535042) (lf 126456320278586) (lf 101167352037526))) (node (node (lf 11476787339) (lf 1679561) (lf 9298276040563618513076) (lf 11476787339)) (node (lf 770110) (lf 132505178595473) (lf 3490127) (lf 770110)) (node (lf 97318524510351) (lf 122610379350171) (lf 136349643374616) (lf 97318524510351)) (node (lf 106115288703129) (lf 127558852591782) (lf 133053792796736) (lf 106115288703129))) (node (node (lf 7674638247921714299016) (lf 8486430125394151096454) (lf 1153058409375531192) (lf 7674638247921714299016)) (node (lf 125356406571176) (lf 8929188018558074372242) (lf 3457383) (lf 125356406571176)) (node (lf 97318524493969) (lf 121510733455517) (lf 113261375242286) (lf 97318524493969)) (node (lf 1548349) (lf 13355992207350703931434) (lf 13825212494) (lf 1548349))) (node (node (lf 5838675991) (lf 129207314768011) (lf 1007679) (lf 5838675991)) (node (lf 12416524455) (lf 122610110882003) (lf 3252619) (lf 12416524455)) (node (lf 16308986003) (lf 778327) (lf 119858981978166) (lf 16308986003)) (node (lf 4362592311) (lf 139104396091565) (lf 1876064) (lf 4362592311)))) (node (node (node (lf 13355786375) (lf 1153027620096901296) (lf 16443662547) (lf 136355683172466)) (node (lf 120407060603019) (lf 999913480378695822) (lf 3473719) (lf 120407060603019)) (node (lf 11879686315) (lf 136903762043093) (lf 136349106503696) (lf 11879686315)) (node (lf 66524279136281) (lf 1908965) (lf 16912957498) (lf 66524279136281))) (node (node (lf 13624500363) (lf 1876173) (lf 2039929) (lf 13624500363)) (node (lf 106113677893777) (lf 1080978823225868432) (lf 3440987) (lf 106113677893777)) (node (lf 96768768688270) (lf 122610245001371) (lf 102265050841116) (lf 96768768688270)) (node (lf 136902151184537) (lf 62129454243913) (lf 14631329882) (lf 136902151184537))) (node (node (lf 1220755) (lf 15638012103) (lf 8255266907) (lf 1220755)) (node (lf 96218610196615) (lf 14832804051) (lf 3457387) (lf 96218610196615)) (node (lf 106114751766673) (lf 139103053717661) (lf 15369355310) (lf 106114751766673)) (node (lf 106115557187741) (lf 129758144512202) (lf 136353267253326) (lf 106115557187741))) (node (node (lf 118207768879239) (lf 14027432139) (lf 2097374) (lf 118207768879239)) (node (lf 11879653513) (lf 122610110881943) (lf 3416479) (lf 11879653513)) (node (lf 7852204085) (lf 14967038159) (lf 128655075131446) (lf 7852204085)) (node (lf 516151) (lf 1974385) (lf 16241279072) (lf 516151)))) (node (node (node (lf 11208417415) (lf 1630403) (lf 66528306159701) (lf 11208417415)) (node (lf 121506840682651) (lf 53331750412305) (lf 3440961) (lf 121506840682651)) (node (lf 15906250925) (lf 136903762043033) (lf 102264782405656) (lf 15906250925)) (node (lf 101717107974297) (lf 56631493189671) (lf 117660629778496) (lf 101717107974297))) (node (node (lf 113809185431691) (lf 56630151028807) (lf 1693419987324829752) (lf 113809185431691)) (node (lf 105563922038928) (lf 133605092925651) (lf 3440993) (lf 105563922038928)) (node (lf 35737416622097) (lf 999920078253867162) (lf 16912711708) (lf 35737416622097)) (node (lf 9150418326558640242840) (lf 136904835915945) (lf 15436636262) (lf 9150418326558640242840))) (node (node (lf 1269907) (lf 15638143177) (lf 139104664527037) (lf 1269907)) (node (lf 100617059360903) (lf 16443449557) (lf 3506545) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 1826911) (lf 133052584837166) (lf 8855234388183685070992)) (node (lf 139100906021037) (lf 1941613) (lf 15369683030) (lf 139100906021037))) (node (node (lf 819738705199775878) (lf 15906513101) (lf 17249018097) (lf 819738705199775878)) (node (lf 58827026571307) (lf 122609976533143) (lf 3441023) (lf 58827026571307)) (node (lf 2007221) (lf 1585320401457348696) (lf 16912924726) (lf 2007221)) (node (lf 1441187619047702584) (lf 1657386792259289136) (lf 16242221170) (lf 1441187619047702584))))) (node (node (node (node (lf 1204359) (lf 141300197728433) (lf 1153054011328954544) (lf 16913317990)) (node (lf 7969822190145161576596) (lf 1504253957957607498) (lf 3482023) (lf 7969822190145161576596)) (node (lf 102815948431499) (lf 999917328870719638) (lf 100065222246416) (lf 102815948431499)) (node (lf 12416639143) (lf 63229100089443) (lf 119859250413626) (lf 12416639143))) (node (node (lf 9597722763) (lf 1646787) (lf 139104664576181) (lf 9597722763)) (node (lf 507926) (lf 132505178595533) (lf 3227973) (lf 507926)) (node (lf 1360121175547961386) (lf 12765696389844770185290) (lf 10201333784) (lf 1360121175547961386)) (node (lf 101717107875993) (lf 127008828350631) (lf 126456722931776) (lf 101717107875993))) (node (node (lf 113811198697607) (lf 118211393151111) (lf 1153058410180968664) (lf 113811198697607)) (node (lf 1482925) (lf 133605092909203) (lf 3359079) (lf 1482925)) (node (lf 97318524526737) (lf 53332555816989) (lf 102266258800686) (lf 97318524526737)) (node (lf 12685107371) (lf 9150666052578913616040) (lf 16644595832) (lf 12685107371))) (node (node (lf 954862087519248530) (lf 129207314800843) (lf 1153060608667254972) (lf 954862087519248530)) (node (lf 1035927981128999046) (lf 12617996333166656897094) (lf 3473779) (lf 1035927981128999046)) (node (lf 12550856851) (lf 6376087631) (lf 13087719478) (lf 12550856851)) (node (lf 9298010295745849426076) (lf 139104127639757) (lf 136354072559706) (lf 9298010295745849426076)))) (node (node (node (lf 1597587) (lf 141300197695649) (lf 1666398940121948242) (lf 133057014022256)) (node (lf 102814874558611) (lf 999913480378728646) (lf 3408175) (lf 102814874558611)) (node (lf 129204361715851) (lf 53332287348761) (lf 113259361976336) (lf 129204361715851)) (node (lf 1515577) (lf 1089999767986790594) (lf 128655343566906) (lf 1515577))) (node (node (lf 13624270987) (lf 1745097) (lf 9150688575524852891828) (lf 13624270987)) (node (lf 6308741142) (lf 132505178579089) (lf 3359063) (lf 6308741142)) (node (lf 97318524477583) (lf 121510733439179) (lf 16912678936) (lf 97318524477583)) (node (lf 136902151184565) (lf 127008761233574) (lf 136352327729216) (lf 136902151184565))) (node (node (lf 7674638256168252850316) (lf 8486466154191170060422) (lf 8255332459) (lf 7674638256168252850316)) (node (lf 1368103) (lf 8929206032956583854226) (lf 3539303) (lf 1368103)) (node (lf 132503030849705) (lf 139103053766861) (lf 117659421818926) (lf 132503030849705)) (node (lf 35738222026781) (lf 130307900334283) (lf 15369617486) (lf 35738222026781))) (node (node (lf 5838921751) (lf 8043708269824413548682) (lf 778303) (lf 5838921751)) (node (lf 11342766217) (lf 119311441748167) (lf 3375481) (lf 11342766217)) (node (lf 133053122248850) (lf 778319) (lf 12214599734) (lf 133053122248850)) (node (lf 4362592303) (lf 8855504637150434525356) (lf 15435874400) (lf 4362592303)))) (node (node (node (lf 10134610055) (lf 1153027620096901280) (lf 16309313747) (lf 16913416306)) (node (lf 120409073868947) (lf 999912930287337614) (lf 3522871) (lf 120409073868947)) (node (lf 12684992683) (lf 119311441764505) (lf 16912613392) (lf 12684992683)) (node (lf 66524816023577) (lf 1941733) (lf 12885450816) (lf 66524816023577))) (node (node (lf 918828891648401546) (lf 1876181) (lf 1693419988130267224) (lf 918828891648401546)) (node (lf 106113677861009) (lf 1728595) (lf 3490139) (lf 106113677861009)) (node (lf 96768768655502) (lf 120410684874907) (lf 105563585773596) (lf 96768768655502)) (node (lf 7084382990303170461848) (lf 136905372803303) (lf 786499) (lf 7084382990303170461848))) (node (node (lf 10403111059) (lf 13490512009) (lf 8255266875) (lf 10403111059)) (node (lf 127005338443943) (lf 16443416787) (lf 3375473) (lf 127005338443943)) (node (lf 132504104607917) (lf 139103053652125) (lf 126455514972206) (lf 132504104607917)) (node (lf 139101174472891) (lf 129758144512170) (lf 16913121358) (lf 139101174472891))) (node (node (lf 118209782161559) (lf 14832738507) (lf 17249050873) (lf 118209782161559)) (node (lf 15637815465) (lf 122609976631495) (lf 3359103) (lf 15637815465)) (node (lf 1515701) (lf 122610177982670) (lf 131953610063926) (lf 1515701)) (node (lf 516143) (lf 1657386792527921232) (lf 16643981408) (lf 516143)))) (node (node (node (lf 13355901063) (lf 1663171) (lf 66528306159669) (lf 13355901063)) (node (lf 6936696433977169445004) (lf 62127843434513) (lf 3473729) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 977398781112287384) (lf 105563317338136) (lf 15906349229)) (node (lf 136901614297269) (lf 1612345848116297798) (lf 119859653066816) (lf 136901614297269))) (node (node (lf 96216999387271) (lf 56630687948871) (lf 136905641238745) (lf 96216999387271)) (node (lf 10773348927599370633250) (lf 118211795902611) (lf 3473761) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 999920078253801626) (lf 12885426211) (lf 62126769446959)) (node (lf 9150449853405433495704) (lf 136905372803241) (lf 15705071722) (lf 9150449853405433495704))) (node (node (lf 14161240211) (lf 14564270217) (lf 139104664395965) (lf 14161240211)) (node (lf 127005875364007) (lf 16443482325) (lf 3539313) (lf 127005875364007)) (node (lf 12550856885) (lf 6510338139) (lf 136351119769646) (lf 12550856885)) (node (lf 139100906021021) (lf 62129722712141) (lf 136353804124246) (lf 139100906021021))) (node (node (lf 963853893275631750) (lf 15906611405) (lf 17249018049) (lf 963853893275631750)) (node (lf 58827831894059) (lf 999917878962176198) (lf 3473791) (lf 58827831894059)) (node (lf 12685090997) (lf 1585320401457348688) (lf 105565599039546) (lf 12685090997)) (node (lf 1441187619047702576) (lf 1153054011597586640) (lf 16643981413) (lf 1441187619047702576))))) (node (node (node (node (lf 1597575) (lf 141300197728417) (lf 1990771) (lf 131957099724906)) (node (lf 7969822186296669536392) (lf 1504253957957607494) (lf 3547567) (lf 7969822186296669536392)) (node (lf 129205167038635) (lf 1777753) (lf 102264245534736) (lf 129205167038635)) (node (lf 12416639127) (lf 133606435250403) (lf 12483035194) (lf 12416639127))) (node (node (lf 11476770955) (lf 1679555) (lf 139104933028053) (lf 11476770955)) (node (lf 770070) (lf 114912858316945) (lf 3342661) (lf 770070)) (node (lf 1360121175547961382) (lf 12765696389844703002698) (lf 128653061865496) (lf 1360121175547961382)) (node (lf 136901614297257) (lf 127558852821190) (lf 128655746220096) (lf 136901614297257))) (node (node (lf 927820697673220230) (lf 127008023044231) (lf 1153058410180968632) (lf 927820697673220230)) (node (lf 1876141) (lf 133605361344659) (lf 3408231) (lf 1876141)) (node (lf 132503030849709) (lf 12839352759550854397980) (lf 105564793733166) (lf 132503030849709)) (node (lf 12550758555) (lf 13355992207901063921738) (lf 2064579) (lf 12550758555))) (node (node (lf 1237015) (lf 120410416439435) (lf 1139544861982818492) (lf 1237015)) (node (lf 1384489) (lf 12617996333166656897046) (lf 3539315) (lf 1384489)) (node (lf 16308986039) (lf 778331) (lf 113261912113206) (lf 16308986039)) (node (lf 9298023808193998979228) (lf 139104127639725) (lf 16913219674) (lf 9298023808193998979228)))) (node (node (node (lf 106662426919046) (lf 141300197630113) (lf 1666398940054700114) (lf 136355548954736)) (node (lf 120407060603027) (lf 936862535504150670) (lf 3522863) (lf 120407060603027)) (node (lf 129205167022219) (lf 66526426882073) (lf 9664462864) (lf 129205167022219)) (node (lf 35737953558553) (lf 958565) (lf 131953878499386) (lf 35737953558553))) (node (node (lf 11476885643) (lf 1876169) (lf 9298262528114529304756) (lf 11476885643)) (node (lf 88521223381137) (lf 132505178546321) (lf 3490135) (lf 88521223381137)) (node (lf 792729753094504590) (lf 121510733439131) (lf 95667980976156) (lf 792729753094504590)) (node (lf 106115288604825) (lf 1908841) (lf 16913006656) (lf 106115288604825))) (node (node (lf 7674638256168252850312) (lf 14027399367) (lf 8255332443) (lf 7674638256168252850312)) (node (lf 56628540203047) (lf 7852433491) (lf 3391851) (lf 56628540203047)) (node (lf 106114751783057) (lf 121510733389981) (lf 119858445107246) (lf 106114751783057)) (node (lf 106115557187765) (lf 130307900334251) (lf 126457662455886) (lf 106115557187765))) (node (node (lf 100615582834835) (lf 8634004080183119200394) (lf 210014908956734) (lf 100615582834835)) (node (lf 15637749927) (lf 119311441748119) (lf 3424633) (lf 15637749927)) (node (lf 133053390684306) (lf 14967070935) (lf 15369420854) (lf 133053390684306)) (node (lf 532543) (lf 9298226494919463764140) (lf 15704342624) (lf 532543)))) (node (node (node (lf 11208351879) (lf 1153027620096835744) (lf 134156727894226) (lf 16913465464)) (node (lf 120409073868939) (lf 1712209) (lf 3522875) (lf 120409073868939)) (node (lf 15906218155) (lf 136903762043081) (lf 95667712540696) (lf 15906218155)) (node (lf 66524279021593) (lf 2007269) (lf 13087801408) (lf 66524279021593))) (node (node (lf 918828892453707914) (lf 1026937276964864194) (lf 1693419988130267192) (lf 918828892453707914)) (node (lf 88521156264080) (lf 63228026216531) (lf 3244381) (lf 88521156264080)) (node (lf 96218677297294) (lf 999920078253867210) (lf 10469769244) (lf 96218677297294)) (node (lf 9150449853405433594024) (lf 132506789404873) (lf 1597536) (lf 9150449853405433594024))) (node (node (lf 1237139) (lf 14564335817) (lf 8255135803) (lf 1237139)) (node (lf 100616656707719) (lf 14295916693) (lf 3457393) (lf 100616656707719)) (node (lf 106114751733905) (lf 1135028616763703500) (lf 128654538260526) (lf 106114751733905)) (node (lf 139100906021045) (lf 129758144315562) (lf 119861129461846) (lf 139100906021045))) (node (node (lf 118209782145171) (lf 15906480331) (lf 17249050865) (lf 118209782145171)) (node (lf 15637881001) (lf 122609976631447) (lf 3383707) (lf 15637881001)) (node (lf 1548469) (lf 53332555800657) (lf 133053121708086) (lf 1548469)) (node (lf 1581121) (lf 1657386792527921200) (lf 2064480) (lf 1581121)))) (node (node (node (lf 13356032135) (lf 1728707) (lf 13724918087123332661300) (lf 13356032135)) (node (lf 8117414157133615939732) (lf 62127843418129) (lf 3506497) (lf 8117414157133615939732)) (node (lf 8707709976289488486540) (lf 1117012018828214424) (lf 113259898847256) (lf 8707709976289488486540)) (node (lf 106115288719529) (lf 1612345848116297766) (lf 12885688384) (lf 106115288719529))) (node (node (lf 113809185431687) (lf 118211393167559) (lf 136905641238713) (lf 113809185431687)) (node (lf 1417385) (lf 120410819158163) (lf 3490145) (lf 1417385)) (node (lf 62125695688721) (lf 990912328639266970) (lf 786467) (lf 62125695688721)) (node (lf 9150449853405299277976) (lf 132506789159081) (lf 16107724912) (lf 9150449853405299277976))) (node (node (lf 1728659) (lf 1663051) (lf 1153060609204256988) (lf 1728659)) (node (lf 127005338427527) (lf 14832803989) (lf 3359091) (lf 127005338427527)) (node (lf 12282405011) (lf 6510338135) (lf 16912859182) (lf 12282405011)) (node (lf 139101174472885) (lf 62129722712109) (lf 16913186902) (lf 139101174472885))) (node (node (lf 119307817394327) (lf 15906480269) (lf 17248952513) (lf 119307817394327)) (node (lf 102816082665643) (lf 999917878962176150) (lf 3506559) (lf 102816082665643)) (node (lf 16443187381) (lf 1585320401457315920) (lf 13087752250) (lf 16443187381)) (node (lf 1441187619047669808) (lf 1153054011597586608) (lf 16644874360) (lf 1441187619047669808))))) (node (node (node (node (lf 1204363) (lf 106115288670369) (lf 13651140117479000129618) (lf 136355146301546)) (node (lf 7969822190145161576584) (lf 114912858267791) (lf 3383707) (lf 7969822190145161576584)) (node (lf 102816082649227) (lf 53332287348821) (lf 105562780467216) (lf 102816082649227)) (node (lf 12282290327) (lf 1053968771944571074) (lf 15369453626) (lf 12282290327))) (node (node (lf 10403045515) (lf 1745091) (lf 139104933028021) (lf 10403045515)) (node (lf 6308741142) (lf 132505178595529) (lf 3359055) (lf 6308741142)) (node (lf 97318524510375) (lf 122610379350227) (lf 133051108442136) (lf 97318524510375)) (node (lf 136901614297241) (lf 127558852821158) (lf 131954281152576) (lf 136901614297241))) (node (node (lf 114909770817679) (lf 7896134315035445444742) (lf 1153058410180837560) (lf 114909770817679)) (node (lf 1876149) (lf 8043744303020015894674) (lf 3424615) (lf 1876149)) (node (lf 106114751783081) (lf 139103053766869) (lf 13087653934) (lf 106114751783081)) (node (lf 103366643761306) (lf 13355992207901063921706) (lf 119860592590926) (lf 103366643761306))) (node (node (lf 3691192343) (lf 129206509461643) (lf 1007711) (lf 3691192343)) (node (lf 11879653543) (lf 12617996333166656798742) (lf 3342709) (lf 11879653543)) (node (lf 16308953235) (lf 6376054863) (lf 117659958689846) (lf 16308953235)) (node (lf 4362592315) (lf 139104396091597) (lf 827488) (lf 4362592315)))) (node (node (node (lf 9597689991) (lf 869298094524989600) (lf 16443662563) (lf 16913399920)) (node (lf 102814874558603) (lf 999913480378728590) (lf 3359031) (lf 102814874558603)) (node (lf 1053944578930204810) (lf 66526963769369) (lf 131951059927056) (lf 1053944578930204810)) (node (lf 66524816023607) (lf 1876195) (lf 136351925076026) (lf 66524816023607))) (node (node (lf 13624369291) (lf 1745101) (lf 9298276040562678857908) (lf 13624369291)) (node (lf 106113677893785) (lf 941365585509941392) (lf 3359067) (lf 106113677893785)) (node (lf 96768768688294) (lf 121510733373595) (lf 100066027552796) (lf 96768768688294)) (node (lf 136902151184553) (lf 66528037642343) (lf 13826023502) (lf 136902151184553))) (node (node (lf 10134659219) (lf 14564270279) (lf 8255332411) (lf 10134659219)) (node (lf 100617059377319) (lf 14564368595) (lf 3441003) (lf 100617059377319)) (node (lf 132504104607919) (lf 139103053766813) (lf 11677728814) (lf 132504104607919)) (node (lf 106115557187757) (lf 129207851638955) (lf 131955220676686) (lf 106115557187757))) (node (node (lf 100615582834823) (lf 7315628109) (lf 2105567) (lf 100615582834823)) (node (lf 12416589993) (lf 122610110881991) (lf 3449251) (lf 12416589993)) (node (lf 4094107701) (lf 14967070927) (lf 126456051843126) (lf 4094107701)) (node (lf 516155) (lf 9298240007367613317292) (lf 16107044960) (lf 516155)))) (node (node (node (lf 13355835527) (lf 1153027619828400288) (lf 2007157) (lf 13355835527)) (node (lf 981870491076804746) (lf 62128917192783) (lf 3375425) (lf 981870491076804746)) (node (lf 12685025453) (lf 119311441666201) (lf 100065759117336) (lf 12685025453)) (node (lf 106115288719541) (lf 1892455) (lf 113262583201856) (lf 106115288719541))) (node (node (lf 96216999387275) (lf 1630279) (lf 1693419988130136120) (lf 96216999387275)) (node (lf 105563922071696) (lf 120410953392339) (lf 3375457) (lf 105563922071696)) (node (lf 1450033) (lf 8191345281055680184474) (lf 136349911810076) (lf 1450033)) (node (lf 9150449853405433594008) (lf 136904835915977) (lf 1876163) (lf 9150449853405433594008))) (node (node (lf 14161207443) (lf 15638077641) (lf 139104664527069) (lf 14161207443)) (node (lf 127005875314855) (lf 14832836821) (lf 3482023) (lf 127005875314855)) (node (lf 132504104607913) (lf 995415378645057692) (lf 131953073193006) (lf 132504104607913)) (node (lf 103916399599773) (lf 129207784521898) (lf 14362083414) (lf 103916399599773))) (node (node (lf 118209782145159) (lf 14832771277) (lf 17249050817) (lf 118209782145159)) (node (lf 1400875) (lf 118211661586583) (lf 3408255) (lf 1400875)) (node (lf 1482901) (lf 12986944728738600517712) (lf 136351656640566) (lf 1482901)) (node (lf 11806208975238779568176) (lf 1657386792527724592) (lf 16108003440) (lf 11806208975238779568176)))) (node (node (node (lf 7305658333200028598407) (lf 1859779) (lf 139104933028083) (lf 7305658333200028598407)) (node (lf 8117414157133615939724) (lf 62127843385361) (lf 3522881) (lf 8117414157133615939724)) (node (lf 1433647) (lf 1794139) (lf 117657945423896) (lf 1433647)) (node (lf 106115288719513) (lf 1612345848116068390) (lf 12885729344) (lf 106115288719513))) (node (node (lf 113811198713999) (lf 127008023060679) (lf 141303956185273) (lf 113811198713999)) (node (lf 1482921) (lf 133605361377491) (lf 3514795) (lf 1482921)) (node (lf 62126769446929) (lf 999919527894007962) (lf 16643981347) (lf 62126769446929)) (node (lf 1531963) (lf 8855486620552901755048) (lf 16241942642) (lf 1531963))) (node (node (lf 86321931657363) (lf 58829979639883) (lf 1153060609204256956) (lf 86321931657363)) (node (lf 127005875298439) (lf 16443416725) (lf 3391859) (lf 127005875298439)) (node (lf 16308953269) (lf 6510338127) (lf 102266795671606) (lf 16308953269)) (node (lf 139101174472877) (lf 139104396091627) (lf 14630518874) (lf 139101174472877))) (node (node (lf 6789122479188201341064) (lf 1695823) (lf 1157563659344281792) (lf 6789122479188201341064)) (node (lf 96218878664843) (lf 972895731106496662) (lf 3539327) (lf 96218878664843)) (node (lf 16443220149) (lf 1585320401323098192) (lf 113262180548666) (lf 16443220149)) (node (lf 141300197728441) (lf 1085497268139327664) (lf 2064613) (lf 141300197728441))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185e286813d0a9d 0x4f609e813f0a89 0x4f4280813b0a0d 0xa5c1af8280827b) (w 0x186e12a82348c33 0x11bc149824d051d 0x187e09e83f88c3b 0x17ca261c4f50985)) (q (w 0x125a310c5eb075e 0x121424f462389ea 0x189627784ec893f 0x95418e44998932) (w 0x18a61c283a48c4f 0x2aa18bc3170469 0x13bc25c462b80ce 0x18b61be84ed89da))) (q (q (w 0xd841be462f886e 0x18ce1d784328c63 0x18d602a80130019 0x121e24384f308d9) (w 0x13ca31bc4f5096d 0x18e623684b709ea 0x121c275463b86fa 0x120c264463d886e)) (q (w 0x59c00644c98742 0x190613183348c7f 0x190e10d821f07a1 0xa42322c0ed0785) (w 0x9c430d46478026 0x42409a46498522 0x1bc06c81888c97 0x193e09d81fc8c9b)))) (q (q (q (w 0x29a27ec4fd08d9 0xa841be465180d6 0x19560f885608ca7 0x166428d82fd00e6) (w 0x11bc1828309061e 0x196603883008caf 0x11bc324c6490525 0x1976013833a8cb7)) (q (w 0x197e23782650526 0x177a30fc3af0c3d 0x32330c36106ca 0x954180466382d2) (w 0xac1ea4665849a 0x45422f46678262 0x36c1d346698226 0x19b60d480c88cd7))) (q (q (w 0x12f20f3c1e703f5 0xdec24e866f897e 0x12a625f84a88ce3 0x12dc257c4f5095d) (w 0x19d62d8800c8ce7 0x32338c67103f5 0x165400646778b8a 0x19ee2da800c8cf3)) (q (w 0xa2a33ec57d0019 0x13e4236467f8482 0x19b60d6866c89f3 0x1a061a582610675) (w 0x4ba18bc313062d 0x13d4247468381b6 0x79e24f81e6891f 0x1172342c48f092d))))) (q (q (q (q (w 0x12aa343c393072a 0x121426d44ab89ea 0x158c006468987f2 0x1a36242848c8d17) (w 0x8d2347c0ff0261 0xc242bb434b8696 0x12da348c56b0ace 0x63c2f944ab8956)) (q (w 0x322349c56b0b3a 0x15b42a081cd028e 0x19b234ac1170abe 0x1a5e0e781d30bfe) (w 0x157434cc1410191 0x51c2ae469b8bfe 0x1764064469b8d36 0xe4c1ca845e8bb3))) (q (q (w 0x322336c66d0d3b 0x6b433685ff8bfe 0x7c42a0466d8352 0x1222350c1f30d3f) (w 0x4d205dc0bb0902 0x122608384818082 0x34351c0270269 0x3f40e380590306)) (q (w 0x1a9e20f84468d4b 0x4ba34cc1470d31 0x87418146a98212 0x4241ea46ab8432) (w 0x1abe0a782108d5b 0xf4a358c47708e1 0x13d425346b3870a 0xa1435ac4b7094f)))) (q (q (q (w 0x92e10c824a8d6f 0x1ae60f981ef0a85 0x13ca35dc0db0751 0x188e23681fb0c46) (w 0x15160f681f30a89 0x1af610c821f0755 0x71a35fc3af073d 0x32351c1070d46)) (q (w 0xd842eb46c18a8e 0xd842f546c386d2 0x17c41c185ec8d8b 0x5dc03146c786c2) (w 0x1b2e1b085e88d93 0x1b361c783950829 0x104367c1070261 0x1b4e0f980aa8da3))) (q (q (w 0x10041fe82570781 0x33c0a381328783 0xe441ca84448dab 0x95412c84028daf) (w 0x120e24184d48db3 0xc242ad46db87f2 0x9e41f746dd8a96 0x2fc0db46df8726)) (q (w 0x30c0dc41b78376 0x13bc27041bb817a 0x137627a84dc89c3 0xfb2370c4eb0871) (w 0xd842f643ed8726 0x137e27884de8dc7 0x1024372c4dd09d5 0xa3c126824a8dcf)))))) (q (q (q (q (q (w 0x44408746e98526 0x122e278848a8dd7 0x6360c6818f0a51 0x3ee2c780fb0ab5) (w 0x1252376c0650145 0xe3c1c44485890a 0xb401783d68713 0x1bbe1b585c8892b)) (q (w 0x1bc6014802b07ad 0xdfe1bf84ed0871 0x1bba379c3af0871 0x198413186ef86c2) (w 0x1bde15083f88deb 0x15aa37cc3610a45 0x63c2e146fb86c2 0xd1c1a546fd8b2a))) (q (q (w 0x19ea1a5c335068f 0x1a140c046ff86c2 0x5e4230468583f2 0x1c0e1b0854e8e03) (w 0x4c2268c4d709a1 0x4c2382c113022e 0x774230470781ce 0x13c627884cc8e13)) (q (w 0xf24091848b0999 0x118a245c46b08ce 0xebc1bf44cd85b6 0xeb421c437f8542) (w 0x1c360e984608e17 0x143a387c4030b4d 0x4e609e85570272 0x16b2388c1910b55)))) (q (q (q (w 0xd842ce471388c6 0x1c5e15f833e8e2b 0xa3a263c4ef098d 0x7418144ef804e) (w 0xb5c11a47198032 0x1c7611e828a8e37 0x62c0c881890ac1 0x1c8612183028e3f)) (q (w 0x1692391c0bd0379 0x1a2424647258706 0x1a260e781c6891b 0x702393c2d908b9) (w 0xe3c1c341c1890a 0x121625f84d8870f 0x1962394c2bf05f9 0xb6c20a4659862e))) (q (q (w 0x1a1623486848e57 0x111a396c2630515 0xce2397c44301ea 0x29a398c33f04e6) (w 0x1cd61b4873380d2 0xde239bc1ef0151 0x9341d446398c72 0xe1420a473984ae)) (q (w 0x1cf608d80c88e77 0xb9e17384ab06f9 0x84a39fc1ef014d 0x97c1914741815e) (w 0x18b421c474388a2 0xebc3a2c30f0c5b 0x17d423985f28e8f 0xdc412083028e93))))) (q (q (q (q (w 0x1c1e38381348e97 0xde2277c02f09dd 0x12f23a6c3210ce6 0x7c43284485890a) (w 0x19460d780c8897b 0x2a23a7c1f1014d 0xc3c1bc47518d72 0x13de27b846c8ea7)) (q (w 0x35606a81a30311 0x8823aac1d10e81 0x7843a044a5894a 0x1d5e25b837a8e83) (w 0xdde279863706ed 0x153a256c4bf0959 0x128424946378dba 0x11b40c084ff0927))) (q (q (w 0x150e39b85428943 0x1b7614780170515 0x1c8412180130525 0x11b40e084fe8e43) (w 0x1d6614b837a8383 0x15023adc0690e7d 0x1d7635c81f102ca 0xdea3afc2a106f5)) (q (w 0x12ec1be46738ce6 0x13561f984d509ae 0x112226bc0ef0311 0x1d861dc83a701d2) (w 0xe9a3b1c1730191 0x57c064476581ae 0x88625182208ecf 0x128e1d286450755)))) (q (q (q (w 0x1172322c1a10311 0x1d5a3b4c473083e 0x13ce23684f309ea 0xefa27ac23b0509) (w 0x1cc18e43bf81da 0x10ba3abc2fb0606 0x10ca3b5c41502f2 0xddc236443389da)) (q (w 0x1db623a847086ef 0x1dbe14186b506f5 0x1adc1be47718532 0x12ce25f84b28d6f) (w 0x9aa25fc095067d 0x1dce1e983d10062 0x323bac23b0c31 0x90417d477780aa))) (q (q (w 0x1dee065839c8ef3 0x8dc18080650e7d 0x1dfe11b82848efb 0xe223c0c1a1088d) (w 0x1443644389843e 0xb1e10e82c68d93 0x10b2215c3950855 0x864123442d872a)) (q (w 0xb2e10e82ca848f 0xb22135c21b04d5 0x86412442c9843a 0x10a61ca84288493) (w 0xfaa217c395085d 0x86c13643eb8726 0xf0e1c883c284db 0x1a021f7c39307dd))))))) (q (q (q (q (q (q (w 0xdb438b468186de 0x19fe1b8867e8e2f 0x107209cc1f50271 0xd9439f41f5871a) (w 0x35603780d4871b 0x19b220ec36f0c81 0xd8405446418d2e 0x1a5e0c9871e8cdb)) (q (w 0x2a2173c35d05cd 0xd6c3a6436b86d6 0x13fe27f846c86b7 0x882236c4fb08d9) (w 0x87c1c3422189d2 0xe2e1c7838a89d3 0x32227dc21f0019 0x16e400645b78b6e))) (q (q (w 0x1c7e2e1800c8b73 0x323a6c5bb0019 0xda425e45098a12 0x12f60f7866c86d3) (w 0x125a1b2c3650151 0xb44395466d890e 0x1e0e03280a48e57 0xb1a3c2c057058d)) (q (w 0x19b40fe42c780ba 0x7f424c84388f0f 0xb8617080a68933 0xc0a3c4c1d308c5) (w 0xad4190478b848a 0x19460d586508f1b 0xfba0fcc66d03f1 0x62c108466d822a)))) (q (q (q (w 0x54006478f826e 0x1e4e2a280a88f23 0x85c109811702b1 0x1e5e15982fc8f2b) (w 0x12c23ccc17f0855 0x8dc181479b89c2 0x1e7e00b83028f3b 0x1e6622e879908c5)) (q (w 0xdda2a8c5510191 0xd4c11a4377852e 0x129c141435186a2 0x1c9e16b87268f43) (w 0x15c16547998f32 0xe923d1c30105f6 0x95c1fe423f847e 0x1e8425b47a58802))) (q (q (w 0x1e9e1c283d08f43 0x10523d4c2970c75 0xdf2210c4210572 0x35c0c447a18f42) (w 0x88425a834481af 0xd1603b878a8443 0xcea25ac2370601 0x2123c5c09504d2)) (q (w 0x9441d347ab8d92 0x74c0e342518756 0x1e9c13987728f5b 0x23c0e34773870a) (w 0x73c08281c68f4f 0x1dfe3bf87a28f5f 0x18a3d1c44f090d 0x13e0438089009e))))) (q (q (q (q (w 0x8d2031c0bb09cd 0x19b21a4c34d0692 0xd361e883d704f6 0x139e0d0847b0421) (w 0x19b60c4817302d9 0xc5618a83110469 0x186a11fc3b7047d 0x11221dbc2d704ee)) (q (w 0xce20d8c47b0362 0x764231408d811a 0x1640b5461b87ca 0x66c223416b838e) (w 0x5fe0bf842c8f63 0xc8a3d9c1a50891 0xbbc1d243238ce6 0x1ed613b82348ce7))) (q (q (w 0x842163c2c70829 0x191c18047b7839e 0xe436046478486 0x12141fb46c1807a) (w 0xf5c014828e8f73 0x13b41bc47bb84ce 0x1ef6115835689db 0x84a3dfc2370735)) (q (w 0xa9c38e47c18162 0x12cc17083208e3b 0xb1404642e189fa 0xe9412c84a2811b) (w 0x10ce219837c8f87 0x8d2205c4170815 0x8bc1f547c584f2 0x121624283f8845f)))) (q (q (q (w 0x111a3e3c2a10ca6 0x1d742ac47c9884e 0xa843dc86528ebb 0x1a7e0cf869e8f97) (w 0x32349c6930869 0x15c202bc01900ae 0x41c0e347cd88a2 0x64e0c985768f9f)) (q (w 0x4d23e8c25f0ad1 0xf3e06e83ab079e 0xd6a3e9c56d0191 0xb3c20a47d58686) (w 0x4240e347d785b2 0x1fe05b807e8fb3 0x4d23edc1450261 0xcd2375c1330dd6))) (q (q (w 0xe9a02dc33b00b6 0xb3c3c247dd81a6 0xf4c13a826a8f0b 0x6b410b47df87ae) (w 0xebc24c47e182aa 0x3b407144998276 0x73c0e687d28fc7 0x1f9e02c81c68fcb)) (q (w 0x11ac02182830ac9 0xedc37683008507 0x1b0c2da85e90cbe 0x1bbc237828b0cc2) (w 0x14c01386fe8cbf 0x198423782f7067e 0x1bbc14486c30486 0x10341b085f085ef)))))) (q (q (q (q (q (w 0x4e40fb849709ba 0x8404081bd08f2 0x1c5405b81e5017a 0x5b40e381c903fe) (w 0x6240c581730d92 0x3341eb86fb0d8e 0xd1c1a482b305d6 0xcfc381838905a2)) (q (w 0x9c02087170676 0x11bc37f80290072 0x1984365846708d6 0x8f412182190196) (w 0x1bbc12086c50512 0x1f12066c2f70d86 0x4e639683d10cca 0x134c0fbc4dd0819))) (q (q (w 0x14c37f41ff88ce 0xd1c19c4053866e 0x1d403b86fe8513 0x131c1ce42f78d86) (w 0x1c840294349899e 0x198437786c306b2 0xedc013833680a7 0xcde132828b0526)) (q (w 0x1bfa029c3b700a5 0x1eea23cc0410086 0x8f437f823504f2 0x1b0c36583590486) (w 0x133e37a86ef07a2 0x9e436f871d0469 0xf5c08a84cf0e5a 0xafc15b838907a2)))) (q (q (q (w 0x1b0c36583590582 0x1b7e37a86610dde 0x107439683b705f5 0xedc11e834a876f) (w 0x4c01486fe883b 0xf5c26781390526 0xb0415f82b70712 0x1b2c1ac86f5083a)) (q (w 0x107633086ef0d86 0x15e17d80570601 0x123c1d484eb0e15 0x15400681810e32) (w 0xc4437c85f30322 0xc14032846b0626 0x1de419b82f70df6 0x19841b085b50482))) (q (q (w 0x1b0c3a583590d96 0x15437f43118dde 0xc44189c6490026 0x16d41208779066e) (w 0xd64365866106c2 0xc4637786c30e96 0xcdc18180530515 0xd842da86c305f6)) (q (w 0xd6436586ef0cc2 0x194235818080a7 0x1bec18a85f30322 0x1be4181833705ee) (w 0x1bbc0298261062e 0xd842da86cb0cc2 0x1bb6361835905f6 0x17bc2fa84750e4d))))) (q (q (q (q (w 0x13ac1e286f307b2 0x119c248848f09a2 0x1b8c376830506c2 0xc542f9819104ba) (w 0xc0c19b82f70df6 0x14c13083170df2 0x16d41db86c705f6 0x1b0c377866106c2)) (q (w 0xc4436283590d96 0x1bbc18183370626 0x1b0c1ac82fb0cc2 0x14e1b085b50d96) (w 0x14c3eb86350c91 0xbec1818387066e 0x1b0c3658359076e 0xd842da86610dde))) (q (q (w 0x16437f40538622 0x1cc419a827709de 0xbee121835904c2 0x16417e82d70671) (w 0x1bfc330835900aa 0x1bbc36180530486 0x2f40a283c080b3 0x9941a585f48623)) (q (w 0x1984365835900b2 0x1bbc029823d0b6a 0x8d202cc3610d86 0x14c11e805905f6) (w 0xd842da86cb0d86 0x1bfa029c6ef0cc2 0x1e642fa40598072 0x1b9420342fb87b2)))) (q (q (q (w 0x1d22189c4670c66 0x1ac423881ff0c3e 0x17c415983590bea 0x14c33086c3057e) (w 0xe2409c86c706c2 0xa5417682bf072e 0x10c01e83330516 0x192416080270dfe)) (q (w 0x1b2c1ac8661056e 0x14c36182eb0b6a 0x48a09cc3610dde 0xf5426d80f70d1a) (w 0xeac1d6838b07f2 0x185c09c85eb0752 0x5401e82790e06 0x95437f82350086))) (q (q (w 0x19241458027052a 0x1b2c23583590666 0xb041b085b50dde 0xbac33082b7057e) (w 0xcea091c0530d86 0x4e633083590dea 0x185c235848d0249 0x1043814333823e)) (q (w 0xa2c15282950666 0x5418a86ff04c2 0xeac3e183ad0196 0x1b2c1ac8649074a) (w 0xb041b085b50dde 0x1b0c1758661056e 0x1922199c3f100a6 0x1bbc365835908f2)))))))) (q (q (q (q (q (q (q (w 0xadc16083610b6a 0x14c36182eb0cc2 0xd64132833a866b 0xcde09186610dde) (w 0x95415886810be9 0x48c33083f10dde 0x7fc1fc425586c2 0xa2c13083150c42)) (q (w 0x1bbc365835904aa 0x1b1c17585f10566 0x16d41c583330d8a 0x1b0c3308053057e) (w 0xcd430b81230272 0x126438a41ff86c2 0x17d405d86b1032a 0xc4c20c841b094a))) (q (q (w 0xc5407c86f90be6 0x974130848b062e 0xa5414e829f0516 0xf4286861703fe) (w 0x11ac1ac83370dfe 0x179c2d986ef0d96 0x17c416082b30a7a 0xcd438182eb060a)) (q (w 0xccc36286c70dc6 0xafc1b085b50716 0x4e4361866100a6 0x32c1a440f98246) (w 0x188417d801f078a 0x8d418a86ff04b6 0xcec12e826104ca 0x1b1436380f90cb6)))) (q (q (q (w 0x4e4371838b0666 0x1b2c23383590246 0xb041b085b50dde 0xbac33082b7057e) (w 0x7e02986c305da 0x17bc1ac876d0be9 0x1bfa00fc361003e 0xa4c00980f98cba)) (q (w 0xb041ac81238602 0x7c361866100a6 0xd6423841398dde 0x4fc0f384ca832b) (w 0x188438a839b0396 0x17d40ca847308ee 0x25404885850a6a 0x1bfc26786c70676))) (q (q (w 0x90412186c50712 0x17bc2868139046e 0x1bbc1ac82a3054a 0xadc11a82bf0582) (w 0x1b2c33086c300a6 0xa3a048c3610b6a 0xd64048864701f2 0x198402982c10dde)) (q (w 0x48a048c01f0d86 0x1bbc1ac8091047a 0x198436180530582 0x6443a44091803e) (w 0x103427284930302 0x17c4159846708d6 0xb0437f86590df2 0xc0417b86fb00ca))))) (q (q (q (q (w 0x15c39c86c50d8e 0xadc1308235047a 0x7c37782650d96 0xafc1ac83610b6a) (w 0x1bd4361866100a6 0x1bfc32381950122 0xd6400f809104ca 0x198402982c10dde)) (q (w 0x107436f401f8d86 0x131426f840c80af 0x17c41598467073a 0xd842da80570d8e) (w 0x1b0c3308053057e 0xf402c40918d8a 0x198402982c10dde 0xffc2f7403d8d86))) (q (q (w 0xeb409281370c2e 0x9ec26580910d1a 0x10411a83a10e06 0x8dc11e803d019a) (w 0x1b74145828f0dfe 0x1b1402b86c7032a 0x1b2c23583590cfe 0xb041b085b50dde)) (q (w 0xcac36182b7057e 0xf63308053003e 0x1bfc11e846b0cbd 0x1bbc195861d0026) (w 0x7c13b82350cca 0xd6401e86cb056e 0x14c36186610582 0xd6423883610b6a)))) (q (q (q (w 0xf613882ae803f 0x14e08b817503c9 0xcfc19d82d10f69 0x166127824880af) (w 0x622048c30305fa 0x3b407040cd81b6 0x100a070c3a50756 0x1b6c27140f988fa)) (q (w 0xa3c12680568247 0x9ec1ab40578526 0x17f2092c46108be 0x1a3409041398dae) (w 0x60622d817e8243 0xc0c17e801700b1 0x5400b83aa80b3 0xb24168833a8323))) (q (q (w 0x4740644195897e 0xf4c13a83d6823b 0x15ac315852283cb 0x7fe14d83f883cf) (w 0x1e82120c29709a9 0x7cc0544243852e 0x177439a852a84ab 0x986085813484b7)) (q (w 0x11ac23483430645 0x9d60f9875c84e3 0x32213bc4770f11 0x44c087428b8bf2) (w 0xa762c380c88527 0xd6a14fc1f10fa5 0x9c3c842a38612 0x3f4152c131025e)))))) (q (q (q (q (q (w 0x3f43f381f10ac6 0xa7c0e780fd038e 0xade0d681a9033e 0xade15b81f30d3d) (w 0xb260f881ef0abd 0x9c215bc19f056e 0x50414f42eb84be 0xadc0d681a9033e)) (q (w 0xa920d4c19f0d42 0x3f40d6c1c70fce 0xbde0f68654856f 0xb2e19682d10595) (w 0xb4622f82db0855 0x76435242fb88c6 0xc8e37384348627 0x1684195c0fd0191))) (q (q (w 0x10241e98724865b 0x137415283890232 0xe5c1d7843509d6 0x1f9c06481c708d2) (w 0x5942d485950b42 0xeb40914333865a 0xe041d4829b0812 0x64400b85070b2e)) (q (w 0xc4c09b81430086 0xccc2d182a5026a 0x69c2d5818b08d2 0x1f9c0648183038e) (w 0x5942d485950b42 0x15140cc81a3065a 0x7b417b81ef0af6 0x195c12141238352)))) (q (q (q (w 0xb2c356859d04ba 0x117c23285970716 0xc4c08c80430322 0x151423582a5026a) (w 0x5940e387e70b2a 0xbdc0f7857b0306 0x167432b837e8323 0x119428383410596)) (q (w 0x151408c814308be 0x105c0c885a3025e 0x5940c180c90246 0x16840c587e7038e) (w 0x68c19681a70b56 0x15ec2a282f70332 0x48e0d481ef03da 0xa920c8c5a10191))) (q (q (w 0x71c2d38145828a 0x16540ec81230fce 0x15140f7857b065a 0x6640d181ed0322) (w 0x6a42d681a905ee 0x60c097412383da 0x100c13c83ec8333 0x13b421b41a987fa)) (q (w 0x5cc0c181b48537 0x97c3b741b581d2 0x1662165c46b0532 0x4ba189c5a30476) (w 0x186a199c0ef01d2 0xb460ec83e505a2 0xa8a19ac4c30739 0x5aa151c469056a))))) (q (q (q (q (w 0x1334215433783b2 0xb2e1a182ca8693 0xd2e23a83e90621 0xdfe07e8705038d) (w 0x173a1a4c3490851 0x14e21c3c2990542 0xd1402c43978686 0xe8623487d480b3)) (q (w 0xea62f1830f0a41 0xede23582990d6d 0x17921e2c2a10e8d 0x107c22f4397872e) (w 0xfb6015871687cb 0x85a1f8c27b07d5 0x15e21ffc2130d2a 0x16da1ffc3ff08ee))) (q (q (w 0x7c43454407828e 0x10760f885788837 0xf5a214c1090fbd 0xe5c2fa44358212) (w 0x11960f8856a886f 0x85a233c1f10ae5 0x118223cc47b035e 0xffa1f8c45f07e2)) (q (w 0xbdc350811f037e 0x6a20dfc17303e2 0x8521ffc12f0212 0xbdc2bc847703a6) (w 0x51c14f448b83e2 0x1a840df848b0282 0x5cc10941bf85ee 0x4ca245c1cd08ee)))) (q (q (q (w 0x1ddc246c0130032 0xefa248c189091f 0xefe222844704b2 0x124e08a8119025d) (w 0x8421fac3af07e9 0x75422f449983a6 0x6bc24c44c5884e 0xaa615480b48997)) (q (w 0x56c0b986af0d41 0x133e1568234899b 0x8d221fc43f0311 0x118a1dac3e1076a) (w 0x98c14743e18682 0x62401d877689a3 0x9401a44d58266 0x94c02680490162))) (q (q (w 0x6843db40358452 0xe0c264846c8093 0x95c1e1404d8896 0x11260d0844884af) (w 0xc36184830d0a45 0xc34294830b0be5 0x175c187851e861b 0x51c0ce82168993)) (q (w 0x138e02e816c89b7 0xc3618684c90bb5 0x13260a081df0421 0x5b2272c029025d) (w 0x199a276c18900aa 0x139409944ef8216 0x9f613e803289cb 0x143607980ed0265))))))) (q (q (q (q (q (q (w 0x110a291c23b05cd 0xe5411983910636 0x41c3bb422d845a 0x94c0104443838e) (w 0x21e1808087003a 0x19c229ac3af0add 0x87c1c545398396 0xbb617687848717)) (q (w 0xb220c0c2db0301 0xfc36042db837e 0x112623d84488a7b 0x131224cc4770931) (w 0x11cc1f244c588e6 0xd2e062834a87cb 0x13222b7c47d0d5d 0xd8c3a144c988ee))) (q (q (w 0x9061af824086c7 0xed2168c0c305a1 0x1b343b543b58726 0xefe36b83be8b67) (w 0x162266c47d0999 0xdbc02b40598026 0xf4c018826a80af 0x11ec3c0426b87a2)) (q (w 0x175e0f783648b6f 0x90a2f3c35f0eb1 0x314188424386be 0x13360ba84cc8623) (w 0x188a1afc35f06ed 0x11a43c643778396 0x734217461788d6 0x6ec3db461b83a6)))) (q (q (q (w 0x1876009879e8377 0x144a30fc2b50741 0x842315c5d30532 0x65c0644633832e) (w 0xeb40d44635833a 0x19260ba82108c8f 0x9aa32ac6350192 0x196611886578726)) (q (w 0x65c2a8465b871e 0xe4c1fe465d833a 0xa1c1d5465f8722 0x4540b384010716) (w 0xa1e06d812f0202 0x46c08986830621 0x36c06783c08227 0xf0600981888237))) (q (q (w 0x1ba21dfc0db077d 0xefc0c446618062 0xe9c12883c2877f 0xeb411b86ba84a3) (w 0x148e14b8522874f 0x199630183af0c29 0xfba333c4130711 0x322338c3d303ca)) (q (w 0x99c374467f8bfa 0x41c0d646818002 0x3f40a281c68d07 0x282346c0050006) (w 0xcc05a82a706a2 0x4cc1f38047008a 0x2c02883fd0806 0x6e420d80f501d2))))) (q (q (q (q (w 0x197c0e38173020e 0x11ac05240338246 0x12642bc40a180ca 0x44a2bcc14f054f) (w 0x85416d86350342 0x11f40a7865f042e 0xb2409182a68227 0x2d210bc14f03e2)) (q (w 0xb2410b811303a2 0xa0c1a787d0854f 0x12dc20b84a708c2 0x2d4187837d0c5e) (w 0x100c1ff82950ad6 0x62c32880f50aee 0x15c42b282a70ade 0x4cc08480430076))) (q (q (w 0x11ac05e80d1025e 0x44c23e814f0cbe 0x7c410b85170592 0x11ac14c87448507) (w 0x19440b981b8854f 0x11f40a7865f0d1a 0xa0c3f2856f042e 0x15a20dcc1f10592)) (q (w 0xab423082eb068e 0x197c20181a9052a 0x322141c1f10ae2 0x11f40a7865f099a) (w 0x6a216dc2c901fa 0x15bc07a81af0066 0x53c23e81d10116 0x41c20d80fd0226)))) (q (q (q (w 0x15e21a3c1b90592 0xd1c154840301ea 0x44c0a7847d05b6 0xaa616481f1042e) (w 0x197c2bc80f50ec5 0x7c4164847d029e 0x24c15e833c85b7 0xab42b48457046a)) (q (w 0x15ac05a82eb0506 0x14bc00585710cbe 0x100c13c829503e2 0x9b416481a907fa) (w 0x100c0d4827903a6 0x53c23e82db07fa 0x106c07e82170226 0x15940dc82c9020e))) (q (q (w 0xa9a049c1f10552 0x6ac2bb80330c8e 0x140c2b580c90316 0x2c404583470ade) (w 0xaa42b2809303a2 0x197c08380fd0836 0xb24089847d029e 0x6e40f882170a2e)) (q (w 0xb2401381c68067 0x22c3f3841a8117 0x4c40dc82c903a2 0xfc05a4093829e) (w 0x73c07681a883a3 0x9c04587ad0fca 0x4bc16481f108fa 0x22e0a780330262)))))) (q (q (q (q (q (w 0xb6c3f183b30375 0x22c02280470806 0x4bc098809303a2 0x44c0a7847d0066) (w 0xce0dc82170592 0x100c3f380ed0fc9 0x11f401b80470836 0x4bc0dc811303e2)) (q (w 0xb2401981090262 0x42404980b5029e 0x85c08982c90066 0x4bc0c1856e8067) (w 0x322045c14f0066 0x22c049c1cf039a 0x53c32f812f019e 0x15ba045c03308fa))) (q (q (w 0x22c07e86350386 0xcc23e814f0cbe 0x53c32f86548117 0x6a601980cf08fa) (w 0x6a40dcc4c90b21 0xcc0c1808b03de 0xa1c08a83108353 0x11f40a7865f0c6a)) (q (w 0x7bc021867d0312 0x53c2728133025e 0xcc0d481888377 0xa9c2c241d18142) (w 0x10041d680470a0a 0x18d428c811507fa 0x15fc0e8818b0246 0x197c0f7858f0376)))) (q (q (q (w 0xcc050811308fa 0x6a4099812f0116 0xcc0d48645029e 0x54c02440338142) (w 0xb640bf404788fa 0xeec2738449088a 0x59406481570996 0x68423e86d7099a)) (q (w 0xcc35c86a1008e 0x1260f98550808f 0x22e01984cd0d71 0x122050c1f30ab9) (w 0x22c019815302ae 0x1a840f9865c8227 0xfa42ae41158066 0xff20d4c40102ff))) (q (q (w 0x189421c83ad02fe 0x6a414a837d0972 0x11f4235854f061e 0x7cc28a855b0316) (w 0x44c02380330246 0xfa42314047822a 0x11c3db8048822b 0x22c01986b908fa)) (q (w 0x126405040478226 0x1ae4023819d0093 0xce08980330d42 0x622023c36d08e1) (w 0x18d2045c46b0f06 0xe3c0644113871e 0x6a606d825082ff 0x1eda0ddc15b0191))))) (q (q (q (q (w 0xb4c21641d18282 0x4bc0678092842f 0x51c10881c30422 0x7c42b840938182) (w 0x9e60f8852e84db 0x842141c1f10ad1 0x6be0d78287828e 0x1f9c0e3802f012d)) (q (w 0xa9e0f88564812f 0xb2414f80fd02d5 0x4240d642a98d42 0x119c14b8464855b) (w 0x15d215ec2f70066 0x11ac3af42d383e2 0x71c0eb81ba85b3 0x5440aa81ba85b7))) (q (q (w 0x6be23d81ae82a3 0x1d4a175c4690645 0x93c38d431188d6 0xc8e17e83030d56) (w 0xfc417d822f0855 0xc3c150862e845f 0xece0be822e868f 0x25a1a3c46b068d)) (q (w 0xb5c223432f865e 0xfaa1ddc473084a 0x541e043e987ae 0xffe06c81348783) (w 0x192a200c11709c9 0x46417d44258de2 0x4641e9442b845e 0xbc403d442d8ce2)))) (q (q (q (w 0x39c224818900fa 0x139c10981bb01e6 0xdc4238444988f6 0xb4018871688d7) (w 0x68c0678188805b 0x133607e87e68973 0x139e00f80330151 0x147a297c1d308bd)) (q (w 0x159a035c06b00ce 0x1ae035851700d2 0x13fa28fc5e90191 0xc8c19c41218242) (w 0xc8e1b682bf0e62 0xf5a0e0c1ef0381 0x11bc25f810d0cce 0x13fe1b4856a897f))) (q (q (w 0x4722bcc3650bbd 0x1e1a014c0290046 0x53410a411d831e 0x87411385b2842b) (w 0x11dc29745e9843e 0x17402a82fc8a5f 0x11bc394462f88de 0x191606187228c6b)) (q (w 0x124a268c36f09a1 0x344099464781b6 0x197600f84868cab 0x199e23b81ed0b31) (w 0x37e06f806f0311 0x139406680170eed 0x94407980f50a1a 0x143633580db0756))))))))) (q (q (q (q (q (q (q (q (w 0x4c2240c10b0901 0x19f6378866b8216 0x1352346c0370d9d 0xdc34744d589ca) (w 0xe9e1d382848d1f 0x2a225fc269097d 0x3640994695803e 0x8340d6469f8782)) (q (w 0x199c34a46a5840a 0xd840fc46678bba 0x1aae07380e283f3 0x28a2c0c7370b01) (w 0x7c2c040a383de 0xd861b0873e8b03 0x1abe0ba81730add 0xfdc1bd83d907c1))) (q (q (w 0x126c24e84830cde 0x7d616681f487c3 0x1182166c1750e01 0xa5c3a3449b883e) (w 0x10240fa840c893b 0x44408c83d483eb 0xaae15584ce8813 0x36c06684e5091d)) (q (w 0x5f40bd845e891f 0x1246272849082f7 0x1d92267c3830819 0x13c41e446b781ea) (w 0xe6a360c38309ee 0x7bc1b542398472 0x1b1606784ec8d87 0x1e9a1b4c3690d15)))) (q (q (q (w 0x7b42d646c7820e 0x13430346cb8152 0x194369423b8476 0x1b6e02087068d9f) (w 0x12c422384e10815 0xad41ad8321060a 0x10c09a435b88de 0x142c14b850e8817)) (q (w 0x10740544387870e 0x1edc08886888963 0x13860bc80c88223 0x174a088c46f0221) (w 0xc24306450f86d6 0x1a261bd83790542 0x56c2ff846f0125 0x7cc2ae846f03a2))) (q (q (w 0x1b2c258819f0152 0xb5c12c831a8127 0x4c216bc447088a 0x145a18dc0fd0286) (w 0x146a0c9c18d0326 0x4ca0c6c18d0e22 0x188a222c0cf09ae 0xcd425b44d78276)) (q (w 0x43413383d4866b 0xb8617086388d97 0x75436ec17908bd 0x17b622885ec83ab) (w 0x45623781d90229 0x8c411983570d0d 0x8ec300423188de 0x112c30342338c22))))) (q (q (q (q (w 0x434117423b8c22 0x179a36fc46f038e 0x1b22242c297090a 0xd942c142df85be) (w 0x87c10c83a48dc7 0x1b9e08181c68dcb 0x75c37346ed83b2 0x2400583688dcf)) (q (w 0x11542f24369800a 0x1bce2eb85e28ddf 0x163a07dc0fb0c0d 0x68c06b46f58bae) (w 0x146028808281af 0x68e23786dd05f5 0x17962f284510c11 0x178630284510bc1))) (q (q (w 0x16e6004800b0b71 0x14ca025c2950095 0xd0c1b146058686 0x8ce11985d086c7) (w 0x1d0237cc46f0ea9 0x114c30346fb88de 0x11bc3f046ff8b1e 0x77c0ee867e8e03)) (q (w 0x30c0ee83f08e07 0x181c22885e28e0f 0xbd417480828e17 0x114e22985908e23) (w 0x1eaa38ac30505fd 0x30c0ac471980e6 0x1bb4224471b817e 0x1a740378777012a)))) (q (q (q (w 0x67c0b181d308de 0x46419482768893 0x48c02443298222 0x84c0e980a08093) (w 0x28635c812308de 0x62407383290aa1 0xb2c215854d0892 0x14042ae871b02ca)) (q (w 0x151c2a485550a5a 0x8040f980330a9e 0x1be402480a10166 0x2a409186a10d72) (w 0x2a2024c79308de 0x1bbc2c840a18d42 0x10ae22786128653 0x196406444498b22))) (q (q (w 0x2cc380454782fe 0xe4c0e183d28aa3 0x7340e780c902fe 0x41404b84088c27) (w 0x24a04bc15b0a8e 0x41623781bb0d3a 0x4143d783310811 0x1be43098211012e)) (q (w 0x67c024846f0ea2 0x1c6204bc7930142 0x86c18b803d0456 0x19c41eb81e501f2) (w 0xe2424c82110386 0x59407380ed01d6 0x11bc039818901ae 0x1be42a880c1017a)))))) (q (q (q (q (q (w 0x74c049403d833e 0x155c31b87ca8127 0x1b7a060c6d30a02 0xf64060867b012a) (w 0x1572060c3730346 0x1f40d880c10d9e 0x39c0b2818900ca 0x84409b815701e6)) (q (w 0x58c01e80930426 0x2f406a85510ea2 0x2840cf8097017e 0xf63c9846f0092) (w 0xfc2024c6f30b1d 0x24e23780c30846 0x152c2ea81f306c9 0x187c1ad8636812f))) (q (q (w 0x1534234834304ea 0xdc412a80a90a5a 0x2840cf86fb06de 0xdc404b803d0f26) (w 0x15e204bc03d06de 0x25c2a781f306de 0x12f42c6403d807a 0x30612a855c812f)) (q (w 0xb5c230403d807a 0x11bc339876081af 0x3e6187858e81db 0x168a082c19b0f91) (w 0xc3c30a419b875e 0x3e428c41a38a56 0x68c315837c81f3 0x554058847883cb)))) (q (q (q (w 0x8ae0ba84ec82ab 0x142c2e783c50b99 0x18216bc51d0ba2 0x18604d809f05ba) (w 0x32433f847b0271 0x15fc1c685c6813f 0x11dc0f087c085bb 0xcfc209834c862f)) (q (w 0x114c30443318676 0xc0c00e8090869b 0x1dc27d435b8312 0x12f42c7438d80ea) (w 0x114e39b858e8813 0x11e61be82970ba5 0x18342e8842b0f51 0x56c2ff442b8b1e))) (q (q (w 0x140624386e089f7 0x107c35382ed0829 0x16341e2850485db 0x6ea1e2c58f0b12) (w 0x1a7424c818901ce 0x562285c47703a6 0x1cc04341598232 0x20c16a86c8810f)) (q (w 0x1622041c07305fa 0x12f414e42d5897a 0x12dc23c860e897b 0xa843074479890e) (w 0x177228ec63b0a26 0xe1a296c51d0612 0x14622a3c2950522 0x17a400643c5878a))))) (q (q (q (q (w 0x7bc2c845518342 0xf61ac803c8af3 0x1a3a1acc4730935 0x23c37341438286) (w 0x132e23984ca8937 0x13821b3c36709e9 0xee407644e1872a 0xee60f787a281db)) (q (w 0x47201ac24d0069 0xd74344411d83d2 0xcbe19781c686bb 0xbb227ac1eb0c9d) (w 0x7bc29c42ed88e6 0x7e60f681f88a73 0x144a2e3c44b0d81 0xebc3e345cd8542))) (q (q (w 0x138e271835a8b9f 0x14022eac21d0829 0x33c35445018cca 0x56c0a085fe8bbb) (w 0x14142e785848c13 0x184e0f7858d0b12 0x734315c1cf0bfd 0x14aa31bc1ef0b22)) (q (w 0x8cc2ed464f8eb6 0x1406280860e8467 0x19662c286530a09 0x19c610c82270ead) (w 0x61c02e879d073d 0x5d4276816d0196 0x16440f784f9098e 0xd3430786030cca)))) (q (q (q (w 0x2fe05f86c482db 0x13b60ce8147091d 0x12dc24284a7074d 0x7960f2838705ba) (w 0x7942c286c30b91 0x16341b085ee83cb 0x1e5a0f2c1e505bb 0x67405f4361860a)) (q (w 0x12160ee8632874f 0x163c2c685cf0b11 0x196632c858c8b9f 0x176433f83090a3d) (w 0xa74227828a8bb3 0x1844227858e8517 0x4dc0a686128ce7 0x19ee19185e28c27))) (q (q (w 0xe0c03284b50735 0xc1429385250e7e 0x8dc06586be8737 0x1cc0cf83010312) (w 0xc3c18283af0736 0xe6e0f784f9098e 0x12d617e82b30819 0x302293c4c90191)) (q (w 0x32060c47108ee 0x82c34f86a5020e 0x17140b1820b841a 0x51c27d45c588ee) (w 0x1a2624684fb8282 0x1a26344816300f5 0x1392347c4fb041d 0x1a3c1018677030e))))))) (q (q (q (q (q (q (w 0x1714344816300de 0x1a2623884770182 0x56c304862b041d 0x17143448189019e) (w 0x171623884770182 0x6740cc80fd0bfd 0x1714304c1970412 0x1716060847108ee)) (q (w 0x19c227dc47709f5 0x83a315c223043a 0x33c2ff44fb89f6 0x73c34f800d09ca) (w 0x82c27d8203039a 0x1714315847702c6 0x18220e6c4710182 0x30423881cd08ee))) (q (q (w 0x66607e8198839b 0x185418486530a25 0x15e427e866f0c1e 0xebc37b85128417) (w 0x120c30786150c06 0x4dc224857908da 0x11c40e6847d08ee 0x173a236c0c1029a)) (q (w 0x1a6a27dc50501f2 0x11dc236811f02be 0x199a236c0c108e2 0x11dc224847d0416) (w 0x171623b85908417 0x180a2e6c5cd0c75 0x11f430785cd0736 0x11dc22481ef0416)))) (q (q (q (w 0x14721cdc1cd08e2 0x19f4006862f060a 0xe2434f847d0736 0x82c2e281ef0c56) (w 0x11dc22480c108da 0x12d21cdc1cd08e2 0x19f40c386070706 0xc14317800d09ca)) (q (w 0x183430086110b9a 0x7bc27b84df0736 0x30434f847d0b8a 0x18ac1c484770892) (w 0x11c40e6846d0416 0x199c32785908417 0x189c29e82908737 0xc14167805d08f2))) (q (q (w 0xe7c11b83010606 0x61c2bc84f9098e 0xe6c31584d50196 0x102416a8097075e) (w 0x47c23e820b0166 0x1124236820f0182 0x1760e6847108ee 0x4c41f983d90051)) (q (w 0xa8425d80ff0906 0x141432c829d075e 0xa62c3858d0b12 0x42c13482a50661) (w 0x147204bc34d0652 0x1854184802903de 0x2ce23e84770cce 0x92415c82530e31))))) (q (q (q (q (w 0xc0417e80af0082 0x3fc18280f90262 0x2cc0c3829d0052 0x1394067847d012e) (w 0x17a434f8167001a 0x83c02e815f08ee 0x11c406081cd08da 0xa3c01881308053)) (q (w 0xc614a83870082 0x18d421b80af0345 0x11dc31d84f3060a 0x2cc0c3802903de) (w 0x57c27280cf012e 0x3401881cd041e 0x1742f4869f02ce 0x11f4060846d08ee))) (q (q (w 0xc8c379402988e2 0x163c33f80ff054a 0x25c05980290bfa 0x3427280cf030e) (w 0x73423e816702be 0x17a423680c10d3e 0xa6238847700ba 0x12f204bc2690e2d)) (q (w 0x59c0af800d0286 0x17a401484d5019e 0x11dc236869f00ba 0xa60e680c108e2) (w 0x112423e86370a59 0x73422983a708ee 0x17623880c10052 0x1a7c31d80310c7d)))) (q (q (q (w 0x199c18481cd0af2 0xa4101805d0bd2 0x11c423b847d0182 0x341ec84ee8167) (w 0x12ec241816707e6 0x144c33282a10ca6 0x183c1a685e90d3e 0x11f423b83090166)) (q (w 0xa410181cd0182 0x17602e84710cce 0x1852059c0cf09c9 0x176238847700ba) (w 0xc1418780870a55 0x3fe23b8578810f 0xfb2107c471039a 0xb60168131054a))) (q (q (w 0x21c152c3290c75 0x8140e68477041e 0x1394067847d0062 0x59c34f800d005a) (w 0x80c02e862b0416 0x185423880c10052 0x12a016c47108ee 0xdc098863b004a)) (q (w 0xa4401a824a804b 0xc601f81310e0a 0x112431d829508f2 0xc201ac3090c6e) (w 0x1124215863b052a 0x8ca018c58f03de 0xdc33e81310cc2 0x1b4028404b8712)))))) (q (q (q (q (q (w 0xc4182804b001a 0x163c0f787330a52 0x8ac06580350b86 0x73423e8477074e) (w 0xa4101869f040a 0x11c4333802d0182 0x814012863e8063 0x199c18482030d3e)) (q (w 0xd601b866a804b 0x17a434f834d0c7e 0x17a407f80248097 0x80c01680310096) (w 0x11dc06081cd0052 0x50c3b3402588e2 0x942fe8167001a 0xc42f484d5019e))) (q (q (w 0xa4101869f08ee 0x9601680c108e2 0x11c423e847702d9 0x1c142ff4031839a) (w 0x1d40ba84e3007e 0x1a7c0188035001a 0x9431584d5019e 0x3040148203005a)) (q (w 0xc60e6847108ee 0x340a1815f0bfd 0x1354067803102ce 0x1a7c23b80250c56) (w 0x30423880290406 0x11c423b85f5005a 0x91c03981e4804b 0xf0c19d86bb072e)))) (q (q (q (w 0xf541f7822904f6 0x8c013802b0136 0x34130810b0902 0x13b403281cd08ee) (w 0x5340a0820d026e 0x57c1c581770406 0x33402a838f0d32 0x36c35e850d091e)) (q (w 0x11c4012847d0182 0x144c0ff860e8047 0x174c1be84bb0906 0x151c1d68257051e) (w 0x6c18686bb079e 0x8c06f83c100ee 0x53409b84ed08ee 0xe3c34c815f0716))) (q (q (w 0x1af4286848f019a 0x9423e80c101b6 0x11c423b85f508e2 0x15440c184e48037) (w 0x15e40d185008047 0x73423e84770892 0x11c400d819f0316 0x30423b8022804b)) (q (w 0x94238801b0412 0x11dc30a802502ce 0xa5c1b3402388e2 0x7bc12d40258ba2) (w 0xafc18282a48053 0x11dc01480590602 0x5c001848d0cda 0xf140f78043070e))))) (q (q (q (q (w 0x82406c81330076 0x62c0e680230182 0x6c0cf847108fa 0x4040b3838a8007) (w 0x82406d812f0226 0x67406080030352 0x8e238847d0036 0xeb41a2830d0c59)) (q (w 0x5c1c386bb0826 0x8c2a8803b0086 0x13940cf818b08ee 0x44c080838b0266) (w 0x6a410480db025e 0x6c0ce80c10006 0x11dc30a847108fa 0x11c423b85f508e2))) (q (q (w 0x11c200dc5450007 0x15ea011c00308fe 0xb60f7802983da 0x1a02018c1ed0b4d) (w 0x8e425240398072 0x5c420c80bb0986 0x10cc1ed83dd096e 0xa5c120837d0e8e)) (q (w 0x1b6c2d285970706 0x61c0dd842501ca 0x16842c9844303b2 0xebc29d859f0b2a) (w 0x1dec09a404b820e 0xc441c184b70986 0x166c1eb83430b4a 0x254013802f0a66)))) (q (q (q (w 0xebc083804b011e 0x165a025c5950eee 0x33c36d8697093a 0x71c0ec81ba80a3) (w 0xc0c26187be80ab 0x16641598383096e 0x187c1d085a50622 0x14cc2cd83d70686)) (q (w 0x1540478095005e 0xebc2d0810700a2 0x1660b1867880a3 0xc28d804b00a2) (w 0x1ba401780548097 0x1462cb80410db6 0x12e001804b0b45 0x19e4291810700a1))) (q (q (w 0x194039806d0b32 0xcd2028c5a30b42 0xd0c2d283790706 0xbc299859b07ae) (w 0x33c02a808f012a 0x62408385a10196 0x48c2d1805100b2 0x76c363805880a3)) (q (w 0xebc028804a80b3 0x322025c0030b46 0x3406780b70286 0x6240b1808302b6) (w 0x166428d80730246 0x16841828309061e 0x16a402580590b2a 0x7b40b283890006)))))))) (q (q (q (q (q (q (q (w 0xc01480230036 0x6e001803103de 0x6ea011c4510b35 0x2a2014c0550206) (w 0x58c006401b8036 0x12e302859a8063 0xf1c0fa83dd00c5 0x43430886070706)) (q (w 0x71c0b7816501ee 0x13c426f81c909ea 0x121c27b84d7092e 0x3940f585fb0a7e) (w 0x18042fe86150052 0x170c018860d0ab6 0xf241cc812080a3 0x174430380fb0c32))) (q (q (w 0xcec12e826504d2 0x13c429b8049069e 0x13f427b83770952 0x18342ad813b03d6) (w 0x18542c780030b56 0xc2d580510c02 0x3ec2e340558036 0x1dd42e882630c0e)) (q (w 0x97416086110bb6 0xd3c02d8339011a 0x14dc30a86f50bc6 0x7ac27e83770952) (w 0xc2d5855b0276 0x14402a871f0b1e 0x6c2d586010c1a 0xa430a40518006)))) (q (q (q (w 0x144401b812d019e 0x7b43118137027e 0x16ac2fe81c70392 0x41c00d860d0006) (w 0x58c38f405580a2 0x15600d805500b3 0x15a024c01b0092 0x170c2fe804104ca)) (q (w 0x15e024801b00a2 0x1dd4140877d0b01 0xa5c2c7833b04ba 0xec4110405b8682) (w 0x1761fb83f904de 0x1ea42f3830500b5 0x12a402480570ba2 0x180424384fd096e))) (q (q (w 0x1542c781ef0c1a 0x59c30840578036 0x1bac11b80cb009a 0xfc26882910c0e) (w 0x13cc1ae82950a22 0x7bc3008487096e 0xacc19c404d8b1e 0xfc148823705c6)) (q (w 0xa5415083750a22 0x72c0e0405b8682 0x274131829280c7 0xfc05686e90262) (w 0x17c09b813f0a22 0xc1c031853700ba 0xd0402d863b061a 0x16ac2fd85c1009a))))) (q (q (q (q (w 0x15c38f80510006 0x12b424384d30bb6 0x1542c781ef09fa 0xc7c00d860d0c02) (w 0x13f425480250092 0x7bc30686010bb6 0x9600d80550b1e 0x12cc31c83610641)) (q (w 0xa2430a404989fa 0x178c1608303047a 0x1d42e185fd0bae 0xaec182877e809b) (w 0x24414b87a90582 0x13f4254804d0ba2 0x1c7c012807502ce 0x1542c781ef00ae))) (q (q (w 0x1842012c01b0c1a 0x1154226858f02ca 0x112c1348606809b 0x1c0b28611032a) (w 0x14e2028c04d0bc6 0x104288813d0542 0xe62d586810072 0x4ec28880350ab5)) (q (w 0xa5c29c8137027e 0xd3c29b80390ba2 0x9a430a833b0682 0x178c028858f0dfe) (w 0x163a01ac5ab009a 0x170c2f184550062 0x9401a80588073 0x14600d860d0006)))) (q (q (q (w 0x17442f386b50ee9 0xcfc1a0825d04c6 0x1bfc33982c50672 0xd438f803900a2) (w 0x6c300860d0bb6 0x178a01ac0250006 0x12fc2384039809a 0x1c5c308844b0c0e)) (q (w 0x43411d404d84ca 0x1842028c1c702ca 0xce430382bf0896 0x1a342ad40558f16) (w 0x4dc09f813b0a22 0x179c260849f03f6 0x1440e480550682 0xe4234804d0ba2))) (q (q (w 0x1bfc04b8672809b 0x19ea01cc039009a 0x58c2c7867308aa 0xd401c871f00ea) (w 0x16ac30685fd004a 0x176a012c0030036 0x194024403585c2 0x7b41a18035014e)) (q (w 0x23c04a85370bc6 0x9400d80030b56 0x6c02c801b08a6 0x2a200dc01b0812) (w 0x20200dc01b08d2 0x52c0594025816e 0xe6067812e806b 0x16b2024c7cf0061)))))) (q (q (q (q (q (w 0x1db405481ed0006 0x94c042404d8036 0xc4c2cb4051849e 0x4d4077832a80ab) (w 0x2540ca40578266 0xf42003c265000e 0x158202cc27304f6 0x7c39b405b831a)) (q (w 0x5c009830080bb 0x18e00f80aa80bf 0x1dc203ac38f0cad 0x7c12a4081803e) (w 0x177c1d486388107 0xbcc1d24087803e 0x2361c783910d9a 0x23e23a83df0f49))) (q (q (w 0xe1413d842106ad 0x8a43de40918ee6 0x26e211817e812f 0x26a04ec4770e0d) (w 0x9ac22f815702a6 0x23e23b83df011e 0x67c0af84b90a4d 0x23c1a8409b80e6)) (q (w 0x1d60f0835300ea 0x6a2047c0b10429 0xde2053c38509da 0x89c1aa40a9803e) (w 0xb41b540ab844a 0x107434a40ad8afe 0x2ee12f80808167 0x1d42060c2f70d29)))) (q (q (q (w 0x7c0f340df803e 0x91406e83aa81cb 0x3ee24d80c881ef 0x28207fc01f0141) (w 0x28606f801f02ca 0x12c2080c0830ab9 0x7c02e859102ca 0x48602e85908207)) (q (w 0x1742c182c906c9 0x4ee2728662825b 0x4f600f82d70b91 0x4fe29284510a41) (w 0xa120a1c7cd0ad1 0x58434c4153803e 0x11dc34e8109035a 0x1641ab415783a6))) (q (q (w 0x97c13640598842 0x11940ab82bd04e2 0x9e414186a1054e 0x4b434a80c10206) (w 0x15c405d850282af 0x11943d681f10212 0x2c414186a1054e 0x1a540df81570132)) (q (w 0x4b408183410182 0x59402e80ac8163 0xb437140ad8162 0x7c001402d80ba) (w 0x14c40f0808e8007 0xde425b84af06c6 0x150c282809b01f2 0x97c2c282550102))))) (q (q (q (q (w 0x15fc2c384770682 0x44c24840bb803e 0xf7c0a7834b0236 0x32c24840c188ee) (w 0xfe41ce818b026e 0x163414b83af0e8e 0x2441c085890182 0x12dc261857f00b2)) (q (w 0x3e41bc84bb0906 0x9542a1809b0a32 0x162c2c285870b1e 0x2b408185830176) (w 0x7c1a0805d0162 0x13ec3c783c480b3 0x1d40f080a7011e 0x9542a1809b00b2))) (q (q (w 0x160c05d858b0b0a 0x40c23b805d0b0e 0x16600f80b1015a 0x16203ac31d05fd) (w 0x13a202cc0b102ca 0x51c176838d09de 0x150c14e83bf09da 0xf9412a81dd03be)) (q (w 0x139c2db831504f6 0x5942c3802d0342 0x2c402c8473083e 0xb600f805d0206) (w 0x128431e80650e29 0x16ea02cc01f08a2 0x7a402c808f87a2 0x86c10c85950dfa)))) (q (q (q (w 0x2400581650d16 0x87420a8417000a 0xc5a048c5c3043e 0x20402c85090316) (w 0xd5c20d808f04be 0x107c2e180910b6a 0x1054345841708ae 0x16bc2be80ab02ca)) (q (w 0x2c10d82250b62 0x87410c82270012 0x174016821f000a 0x7c14d402d8682) (w 0x24600f80a4811f 0xdea04dc01f0ca5 0x7c17240a5803e 0x2ae00f8324814f))) (q (q (w 0x1d1a056c01f0e9d 0x7c27c40b1803e 0x30600f83b88177 0x13ca065c01f0f95) (w 0x7c2a140f9803e 0x44e00f87c68207 0xf8208dc01f0239 0x7c026411d803e)) (q (w 0x6e00f801a809b 0x62200fc01f0c25 0x4b60dd80cf0666 0x11bc27087b10191) (w 0x1ecc07984e482af 0x55e2378157019e 0x61c00680130269 0x4c1ff416782c6))))))) (q (q (q (q (q (q (w 0x5be20086a282db 0x27a0b8c21f0ba9 0x1a4048409f82be 0x636035809080d3) (w 0x5aa00ac01501c5 0x38e24c81d30356 0x38c0d5869d0655 0x38e24c81d30996)) (q (w 0x54e25b84a702a5 0x3bc35b85dd0715 0x65606686450376 0x1a5208ec11d03f9) (w 0x54c31841a388d2 0x11dc3864153852e 0x48c034851a8353 0x70606c803080d3))) (q (q (w 0x7bc2bd81cb8b2a 0xe220e6c2f70a8a 0x4b41eb864702ca 0x97c2d281090d5a) (w 0xff20f2c5a104ba 0x2e42d3806104fa 0x3d4077803b0486 0x56c0e180c900ae)) (q (w 0x58c0c4800d038a 0x16840968107039a 0x15140f7857b0b2a 0x169a030c46f05ee) (w 0xb6c26681450486 0x18405e80fd03ae 0x15ec2ca85a103ca 0x18617b854503de)))) (q (q (q (w 0x133400680d90815 0x2e607e849b03ae 0x340ad804300ad 0x10e08381630312) (w 0x516067815b0321 0x168405c812d0086 0x15140f7857b0b2a 0x5142bd40b985ee)) (q (w 0x51617b854503de 0x169c35d819b0225 0x644187803501e6 0xdc0ba85ab0a0e) (w 0x19e428d86a302ae 0xbc417c8073026e 0x4b409a812f0026 0x5140b185450b42))) (q (q (w 0xd60f7857b05ee 0xc3c16580610a65 0xec28d85ab0a0e 0x62402b80d5034a) (w 0x169403b815b0192 0xd40848107001a 0x16542d0814502c6 0xbdc2a281ef0af6)) (q (w 0x1c4a01ac3710b2e 0x141c0f280810682 0x19e401d811700ee 0x124c0b78135025e) (w 0x165c23782f702c6 0x151401a80fd06e2 0xc6a01dc1ef0af6 0x2042838061806e))))) (q (q (q (q (w 0x73424d85330686 0x15140f7857b03ca 0xd41b8859705ee 0xbdc01d81870076) (w 0xee0c382f6806b 0xad425b838303ed 0x1b2c2d482d90b4a 0x4642d381650a0e)) (q (w 0x1b4409687db0636 0x11a42d081070082 0xbdc2a281ef0af6 0x14cc1a180350b32) (w 0x168c01d80310172 0x15ec2ca80d901b6 0xdcc17b854503de 0xc62ce859b006a))) (q (q (w 0xee20580410019 0x58c021815b00ae 0x12ac04d40438312 0xc2c2d38507014e) (w 0x146c0a58149056a 0x193424885a9065a 0x1ddc0b2815b02ce 0x7bc2bd8595030a)) (q (w 0xd42cc82f70a8a 0xbdc021859b00ca 0x16540f7857b0a8a 0xdcc01884890b42) (w 0x7bc2bd859b006a 0x242018c59d0a8a 0x11140dd403580ca 0x168409a80fd006a)))) (q (q (q (w 0xbdc2a281ef0af6 0xbdc03481888087 0x1ce018836d0b32 0x165407e816f02cd) (w 0xbdc2a281ef0af6 0x8dc35d83128103 0xc240ab85aa8123 0x3cc04882e7060a)) (q (w 0x5d428380c90532 0x58c33c86a3006e 0x7bc2bd85a1025e 0x16642ce82f70a8a) (w 0x1941b7859706da 0x1cc02180130102 0xa54387409b8062 0x3d404882e702a6))) (q (q (w 0x146c0b9830b0192 0x4a4006849100da 0x4c040809b020e 0x1684021807300ca) (w 0x15140f7857b0b2a 0x16642ce846f05ee 0xc41b7859706da 0x141c03086788087)) (q (w 0x16841db81630376 0x165c2ce81ef0af6 0x36c02a80cf01b2 0xdb417b85450086) (w 0xcf202ac03106de 0x5940c0802b042e 0x1384024837f0dda 0x111c33c8179012a)))))) (q (w 0x146c2d5812302c6 0x1654182830b0612 0x167423781ef0af6 0x364018836d0b32) (w 0xbdc2a28043019e 0x2b80aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136354341593271),(3,73148203427459772142018699),(10,1035927981128999055),(13,74962256289212361784475745),(15,4868347815632005959108420971462719),(17,981890280138301504),(18,534848131166699065170480726152),(20,76472970648196653763477643),(21,122608431923263),(22,1094496220117393614),(25,16174817343),(26,151),(28,824255500577489065),(29,62569069289981063516536975),(30,14966702233),(35,17181663447),(36,58639839069354977142194310),(37,8043645193034236928064),(38,9150621010532305518689),(39,534854176828936409132123234440),(40,7416487435122425118868),(41,1135012671898656924),(43,68915671633582329186009230),(44,35727262182997210778259335353077268535),(45,9150449851754151936057),(46,59),(47,999917878961627271),(48,842269349196734603),(49,507926),(52,864792839119700031),(53,117659959230487),(58,614083247070718255807155339414),(63,475424591429361582716973351048),(65,47),(67,74961444281137365940650046),(69,101167352037439),(70,1094501718413795543),(71,4464634536726975152184),(73,76473524289237686538436789),(75,121510666248348),(78,9335151511563211907253),(79,73449364813564122544537720),(80,1990830),(81,483350),(82,193520556802128),(84,193520556802136),(85,1558312547387064394),(86,450582),(88,36574175471427284195803161),(89,2064566),(93,28186722366),(95,8929061902373466005673),(96,27716902971),(101,4169450602750334599185),(102,1040432681274695830),(107,633901773859782870720449020056),(111,1523886),(112,8523413684433464967302),(113,5192923331459267395389481469477039),(114,100065759461438),(118,9187519004481060266153),(123,1040455773166362759),(124,549492487027818558),(125,8412557569709195894923),(127,1491118),(128,2064558),(129,12483674158),(130,9445872513348709834933),(136,8228117154419229171866),(137,4169432588351825117201),(138,9335137991417541386413),(141,549505679355207728),(142,42540427780246642310274855227934310448),(144,2064570),(145,12416393279),(146,77380587606835734288760988),(156,140752857792632),(157,73449401720559220756365446),(158,614090803521155593102628077624),(159,1053962169773678616),(161,1053962171786944566),(168,8412584595156257611921),(170,1121502421430018193),(172,8855504605810728960144),(181,8929070911221921120426),(182,824254950485975175),(183,842269349196906635),(184,16376553667),(189,1153060608666968245),(191,124806650757288),(198,14362787992),(201,1116992773347090489),(202,41210976784453689770216333021700882582),(204,6899915550115562381485),(209,123),(212,1139544860908855483),(214,7158183480145401471146),(215,1121502422705234089),(216,1121523865061171353),(218,136352328261799),(219,1116998273120780440),(220,7121280983149393059898),(221,1026923531660001448),(223,102816552321087),(224,7158178974346683670666),(229,58035339248040718042742848),(232,9445602263284059594925),(234,1153060608666984629),(252,549492485215715384),(278,1153058409174188184),(279,5192923331157036152180845588152492),(280,1139536614773178524),(287,1121523315976626377),(288,4169450606599229603919),(292,1035941177416278150),(296,9150666051479267508390),(304,1058442130840731787),(314,11677876287),(315,1139540462862344379),(323,9445602263833815408809),(325,8929061900173704495227),(334,837768498281513018),(335,819754099772031039),(337,36574249231379233229168703),(340,8929070908473007734847),(341,8892357580805304238225),(342,8670843516337842946223),(347,7158183480145401471149),(350,100060994592831),(355,9003105606939157643476),(356,12483739711),(358,140754468700341),(360,77380587624863328481271981),(361,133053121708095),(365,68915671624569631903293594),(366,131953878499350),(367,16442949781),(373,36574286205938771480272952),(379,12886392895),(381,77380587624863328548389044),(390,136353804386393),(394,9187505488733838868674),(407,8154375214670621786268),(409,101716571013289),(411,76473487157030168680571050),(419,299616552525231895232242720785),(420,77380403143911792570761396),(428,1139547611231649980),(429,569519521387309359251695526038),(431,36876406899306595483246654),(434,745534),(436,13087719511),(437,647230),(451,1080977169931051089),(452,16242229475),(453,16242262243),(473,42540427928839346926844221211933089964),(474,72846525446946367144100034),(477,1139547609755197624),(479,633900564749477784462659281046),(500,72544293951494368339001514),(501,1080994218401956012),(504,77380587606847830393061548),(506,13577348635934797389872),(515,7195099482442733838508),(517,932341341542989959),(525,819735405792378943),(526,16912924735),(528,1139544311555875029),(532,71032730812578761746538634),(534,9298240006267967250602),(535,1135043461982617780),(538,1058470170803527855),(539,138553096110173),(543,9482747978299311702166),(562,12214599743),(563,131953610063935),(565,17181630671),(578,9445872482560169648304),(581,1139516821147656352),(582,96768768532615),(584,7158165463547868733606),(585,130303873360038),(586,129207784136843),(588,1139516821147680944),(593,74962256293719262832951494),(599,3383643),(610,1139547610761617589),(612,1139516820946280621),(615,13651140116928707485778),(621,9445602261084432310432),(622,3383667),(626,96768768655499),(627,1974465),(639,12214599767),(645,76471679376112044857458838),(647,16913121342),(655,98967590600800),(659,76472970675218802088992936),(663,1139544861982597307),(666,8486321995566612815926),(674,12886327359),(695,1085473625686343855),(700,16912957503),(729,9298276039463033012434),(732,126456924520550),(748,9150548929847785488473),(750,8670811988390934077609),(752,1080992568060108912),(754,138554170359931),(756,138555110088899),(758,128651115626587),(767,138550546104488),(779,12765664863547799822399),(781,9150688559029829476539),(782,999917328870269063),(784,1117019159009239136),(786,3449209),(787,1117012018828288152),(788,1094503917638443206),(793,9445602263833748349104),(800,9445602263284126679193),(801,15839617219),(804,1153027619828441264),(805,1058448728514674830),(808,1121521664494346412),(810,792729753027199111),(813,129207985979598),(814,27716960318),(815,140753663467696),(817,1094481374629412998),(820,1153060609203740843),(823,3514721),(826,981864992377716826),(827,138548264124550),(831,1116991675178483832),(833,7158183480145401471115),(834,4538191809097436160022),(835,140754468774108),(837,819735405792378934),(840,1117010367546597430),(841,931005870027791519697861410912),(842,62),(844,1026926829993599151),(845,1135013221050490926),(846,140754468774076),(847,828762948562706567),(848,12215238719),(849,846779546028261515),(853,1035927981732978822),(855,132504104640687),(856,16980361409),(857,1094504467595583658),(860,12483674175),(861,1044962120432017583),(862,15503745190),(865,647227),(868,14228357269),(874,869295345141883022),(875,140754200338616),(876,1153054010322264240),(878,1153060608666992821),(882,15571148995),(888,129207784038539),(894,1116999922856960055),(897,9335169500120178032760),(900,9445872510600199282869),(901,1117021365079072888),(904,67405547493827958780666004),(911,1116972981198831736),(917,133605831188693),(919,1153058410180837545),(922,5838979097),(925,1099011915513651410),(926,1067478468697424040),(934,1053922586415644778),(948,1139547611231781084),(950,16980517086),(955,106662762463366),(970,633897842784563548950944284816),(973,3039579),(982,1139516821147566234),(987,9445602263284059603117),(988,1589832798117167152),(996,9445872513348709843125),(1004,1058449279075868826),(1005,1085463729074946190),(1006,1044962122311000233),(1007,8670987648019868237962),(1011,103366643761299)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1908709,get4 s1908709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1908709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbdc2a280cf0115 0xad41ad85988063 0x1e6c05540438566 0xe0c12f8043081a) (w 0xbc2cd83d70b4a 0x9fc0158469012a 0xd406683890b46 0x7bc2bd81070b52)) (q (w 0x16b2017c2f70a8a 0x168417b802f0052 0x5940f7857b0062 0xbe17b81ef0af6) (w 0xbc0e5818905ed 0xbdc2a281ef0af6 0x3f40dd402f806a 0xc42d080d90816))) (q (q (w 0x151417b802f0b2e 0x1672021c1ef0af6 0x10c3bb404d809a 0x61c09a40438b2a) (w 0x15ec02181070082 0x165c17b854503de 0xac2384043805e 0x11cc00d859c80ab)) (q (w 0x1540dd87db0b5a 0x168400081070082 0xc401581ef0af6 0x10c066802f0b2e) (w 0x62200dc2f70a8a 0x1654021801b0382 0xbdc2a281ef0af6 0x1aea017c0690037)))) (q (q (q (w 0x11c402b843f002e 0x1db42d64031832a 0xac21c83af0b4e 0x15a021c01b0316) (w 0xbdc00d815b0306 0x16840f7857b0a8a 0xac220847080ab 0x133c2d240698036)) (q (w 0x3bc27585dd09ba 0x1a42d581bd0086 0x17c30e83050566 0x168c017859900aa) (w 0x60c00685a90062 0x16840b2815b02c6 0x7bc2bd84690b2a 0x48c01582f70a8a))) (q (q (w 0x654026402f8036 0xbdc0f7857b0b42 0xbc2a280010056 0x1392015c01b0246) (w 0x12416d818300a6 0x69401480010b2a 0x151408381650056 0x9c2d082f70036)) (q (w 0x9e0f7857b005e 0x6c17b81830269 0x7bc2bd802f020e 0x6e01a80270a8a) (w 0x16a013c17302d5 0x7b400d40298326 0x412015c6950037 0x1a64099402f88e6))))) (q (q (q (q (w 0x11bc0ce82868063 0x33c27280448087 0x5040d640458daa 0x159a024c0fd039e) (w 0x4ba026c69503e2 0x29200ac131002a 0x37420540538542 0x30c21383f080ab)) (q (w 0x17e0bd82fa80b7 0x1a60f781bf0abd 0x1b6237866907e1 0xe237847b0005) (w 0x66202ec05d0b09 0x1ce23781d10282 0x206133810b07ad 0x42409880e70c95))) (q (q (w 0x11840bc816a8117 0x26e3dc80a48123 0x118a053c2970161 0x1e540ac80b50132) (w 0x11bc27381110932 0x69c11640ab83b2 0x1cc08040b18dae 0x152c1a086168173)) (q (w 0xdc425781a90a9a 0x1524275841706de 0xebc120843905d6 0x15542a9830f0706) (w 0x153c2ac85150aae 0x20c01e855b0d2a 0xb441ec838b04a2 0x62c0c181a100be)))) (q (q (q (w 0x1cc0e780bd08de 0x2aa02fc16509ce 0x11bc02f87b702a2 0x1cc01e80c5017a) (w 0xd4285405f8172 0x74c34e80c9033a 0xd602f815b08de 0xd40ad80830d35)) (q (w 0xe2039c46f0422 0x4040ad85ff028e 0xd402f80730386 0xe40ce85fe8073) (w 0xd601a805f02b6 0xe6237814f0cbd 0xb202fc46f0db9 0x11e237804708d6))) (q (q (w 0x149c0c58417011d 0x149c0cf8047061a 0x118c1a0805f0692 0x11bc34e804308be) (w 0x105419382c680e7 0x67424840838e56 0x5fc055c147019e 0x77c22d81710106)) (q (w 0x190c087408383ba 0x674272812f0922 0xd7a05cc147019e 0xa740f780830516) (w 0x1a1c1a080390bee 0x11bc0ef81dd0192 0xdbc2e5836d0bb2 0x77405c80c90462)))))) (q (q (q (q (q (w 0xd403981df03c2 0x2fc0b884908073 0x3240a380cf033a 0xe4c0ef845903ba) (w 0x12dc00f865c80e7 0xf340d180a904a2 0x1bc03b816d061a 0x2740c484850086)) (q (w 0xe4039856f02f2 0x65c1668341006a 0xe1c04d401f88de 0x34130804100df) (w 0x53409b83d9003e 0x5e404e815d090a 0xd401c80730ade 0x11bc0cb82cd0682))) (q (q (w 0x15bc0c4806505ba 0x65c01a803900e6 0xfd406084d2803f 0x16e42de85bf0083) (w 0x7c002857d0d7a 0x65c2b783d902be 0x4dc01a803900e6 0xfa2002c46f090a)) (q (w 0x7e10f821b044a 0xb3203bc15d0019 0x10c064846f04f6 0xe401a80730726) (w 0xd04040806e8107 0xfac0af82cd0712 0x1dc06d81370106 0x3642b78127003e)))) (q (q (q (w 0x11bc242814d000a 0xf6402180c9032e 0xe401a80730726 0x113c1c380f880df) (w 0xe2430583410102 0x7bc237815f059a 0x2040bc809c8103 0x7c03b806f0b1a)) (q (w 0x1406c80db024e 0x65c242856f029a 0x10c1c9846f0192 0x1601a803900e6) (w 0x1426481830925 0x1cd42ed40058072 0x7bc36185d106e2 0x67c29480350b1e))) (q (q (w 0x184200fc0050992 0x14c25b809f0182 0x15bc0a6860d0a22 0x10c33f8197090a) (w 0xd4002858f08de 0x1cc05c4039803e 0xd0416640538e06 0x10c33f846f0072)) (q (w 0x1401a801f00a6 0xd40818121000b 0xd40028590803f 0x6e2002c69503de) (w 0x1a540f780050342 0xe601a805d006a 0x147a029c0a30b09 0xe401a80b902ea))))) (q (q (q (q (w 0x17402f85f480bb 0xd401c80b90a3e 0x19401a805280bb 0x17cc09b804080a7) (w 0x17bc1df86330be2 0x5e40ba815f0bd6 0x65c02980cd0d5e 0x1741ec80ab0a3e)) (q (w 0xd423785b50b0a 0xefc00f40418072 0x47c23786af02f2 0x102029c1970082) (w 0x15e40314005800a 0x1760298065006a 0x109c178807d01ad 0x1402e846f005e))) (q (q (w 0x192402981970402 0x84a017c46f032e 0x11bc0cb802f02ea 0x11bc05880c8805f) (w 0x322029c02f0072 0x7c21881a10272 0xe408f846f09b6 0x11202ec02f0082)) (q (w 0x1cc0f1869f02aa 0x32402181470172 0x11bc21881a10272 0x47c01a801f06e2) (w 0x7e01780410072 0x62400580af00f5 0x2ac03981e30d3e 0x10c0a380cf0172)))) (q (q (q (w 0x7c00281a100a6 0xd401c802f00ba 0x2e01a80df000b 0xcba002c00508e1) (w 0x11dc3d682cd0132 0x1ac420e401f83a6 0xd1c2bb402f8036 0x62c09186510a2e)) (q (w 0xfc09485030422 0x14d408940398ada 0xe2c2bb869104a2 0x51c049805b0a06) (w 0x4cc0188137029a 0xfe2b584770ada 0x844074817d053d 0x105c01c803f024e))) (q (q (w 0xcc233810900da 0x107402481d308ee 0x158c0f7855f0036 0x15da01cc56b06e2) (w 0x26409282a30776 0x81c0bc85750682 0x6b434c8161059a 0x15a42b380390f5a)) (q (w 0xbc1b783710ad6 0x1594034847703a6 0x157c20e856d0ac6 0x7cc0f881ef0a82) (w 0xc002402f8036 0xc01a8470800b 0x11c201ac01b005e 0x1435c40038006))))))) (q (q (q (q (q (q (w 0x1600d802f006a 0x1a12017c0c3066d 0x17b42ef403580ce 0xce019801a8073) (w 0xaf4002403f88ce 0x10620f8414800b 0x1a021c4730f91 0x11cc02d400786de)) (q (w 0x14e23d80e2808b 0x169202dc46f0121 0x2dc04440238046 0xe005800280bb) (w 0xe4c2fc802d08b9 0x1a74064400b872a 0x504203402d83a6 0x19e001802a80bf))) (q (q (w 0xc16481a90839 0x1b634a80698036 0x1bc4045406f808e 0x10b416680c880e7) (w 0x1acc09883b50232 0x34069810b0de2 0xae407b86290756 0x1cec1c282c305e6)) (q (w 0xdb432d804708de 0x10a203bc17106e2 0x12540e3407380e6 0x15c042407b8fbe) (w 0xbfc0088017003a 0x1aac0d6401180e2 0x2ca03ec1070d46 0x20601580030842)))) (q (q (q (w 0x21a041c30f011d 0x3ec2f2843706ca 0xeac07080d300ee 0x10bc20e866305e6) (w 0x2041b685e90b66 0x4ea03bc165011a 0x34c3ee80f30d7a 0x74c34c8682810f)) (q (w 0x198c34a801b04ea 0x1de03b808d080a 0x88c10e821900e9 0x59403c808100ee) (w 0x10ec17f407582d2 0x864372817100ef 0x1dc20a4089843a 0xba4208844680ef))) (q (q (w 0x38402481b300ee 0x3b4064846f074a 0x59403c8089011a 0x104059407782d2) (w 0x59403a807705e6 0x96010802480eb 0xbe407d82df00c2 0x1b941d281b10cc6)) (q (w 0x32418c823f007a 0x17203bc08d01da 0x3ec03082df0042 0x32401e846f03a2) (w 0x10403b843d0cee 0xc6411f8169082a 0x8603a808d01da 0x3ec03086c90049))))) (q (q (q (q (w 0x87417a86630092 0x8fc18c80c90042 0xf4046808101da 0x46415b402180ea) (w 0x1c442d981d908c6 0x12436480b7036a 0x2407d816f00c2 0xf4040804708de)) (q (w 0x45425140258192 0x198c11182190bd2 0x23402380c9004a 0xf4043802100ea) (w 0x3dc050402180ea 0xb2434a40218042 0x86010802580ce 0x1da202ec0670165))) (q (q (w 0x1a4a030c3590e7a 0x1d62f785f30c42 0x10403082e90e5d 0x1740058047083e) (w 0x11bc1b8836d080a 0x4fc01a81428083 0x29c2d3403583f2 0x165c2d185ab0a36)) (q (w 0x104403740618b3a 0xaac12682ae80df 0x8641fe840307ce 0x6dc199803c80ef) (w 0x11bc23182770386 0xfac086807a810f 0x1ee00082490452 0x17400580570141)))) (q (q (q (w 0x11bc1b8836d080a 0x1ec3318017004a 0x84040821900ee 0xdc41b684050016) (w 0x17422c802508de 0x12340504057882a 0x1a2a044c05705fe 0x5940b48089015a)) (q (w 0x15c17f8065004a 0x1a8c01e807880cb 0x15c17f80650002 0x3a407a808708b2) (w 0x5a402e804701de 0x59420a80bd0082 0x13a000c02500de 0x74c0a480f1016e))) (q (q (w 0xf435184e503b6 0x17c30d821080af 0x106c3a680590dfa 0x198c38f86750d16) (w 0x5a4040836d08de 0x105c01281650082 0xdc05b4059882a 0x76c0e98131009e)) (q (w 0x15c03e80e701d6 0x1cc02c8009020e 0xdb41b8803d00e2 0x59402e80210102) (w 0xbe4000802500de 0x17424c802a8013 0x4f2027c0250002 0x6c014805786d6)))))) (q (q (q (q (q (w 0x284018814b0292 0x1e400c8013009e 0x101402e800b0012 0x5a4237837106da) (w 0x84020802502ca 0x19540a480568013 0x2f403d8663002e 0x6c23784630432)) (q (w 0xef403b40318052 0x8641f3814b046a 0x15e34c8210809f 0x11bc231804f0062) (w 0x146c02580828063 0xa407280350b56 0x7240ed81d30036 0x2c02380730062))) (q (q (w 0xdc41b6840500ba 0x59420a841708de 0x40108041004a 0x204037800905fe) (w 0x186c02b40318142 0x63c1c3811c8097 0xe438581430bc2 0x46c30640238046)) (q (w 0xe1c1fb85730b4e 0x197431284d300ea 0x4dc0a480230176 0x198c00e80170266) (w 0x118c1ec804f00f6 0x59420b80bd008e 0x12c00d80730042 0xbfc10c8031007a)))) (q (q (q (w 0x1bc20a80010012 0x17400580250082 0x2041b8836d080a 0x44124401788de) (w 0x5c0ed82df00a2 0x2417f8031007a 0x8403784150002 0xdb4202805d0016)) (q (w 0x6012846f06e2 0x4c4075803700fd 0x52403f4009825e 0x34402c401181e2) (w 0xbc4008812f0012 0x76c16f81d305de 0x116404381c307a6 0x41748165082a))) (q (q (w 0x11c02e80250082 0xfec01a80608013 0x189c01480e504b2 0xdb41b8846f063a) (w 0x2401e40118036 0x70c22c83d30022 0x8404081c903a6 0x59420a804100ba)) (q (w 0x2600082e9004a 0xac05e8641050d 0x46012846f0012 0x8a41f5814b0db1) (w 0xdc40398011063a 0x104012808106da 0x242318001017a 0x284023805d08de))))) (q (q (q (q (w 0x118c08c80148003 0x3240ec80fd02ca 0x2c01280010142 0x11bc202802100ba) (w 0x6023836d06e2 0x11c000840f00d9 0x6c001841c8003 0x2e00182c88013)) (q (w 0xc07f40118036 0x1a4384850e802b 0x4023837108de 0x108c20e850e802f) (w 0xac0008371002e 0xec09a400180ce 0x76001801a802f 0x1a5400d800305a5))) (q (q (w 0x5ac00f848a8043 0x7e0018109086a 0x4e00c80130c95 0xfc200cc03300c5) (w 0xc0c640238766 0x940008470804b 0x844024864108ee 0xda2012c1d308ee)) (q (w 0xc02680250006 0x5040b0802c804b 0x9623b8025028e 0xa610f821b0869) (w 0xac200fc1d3003d 0xe8c003828d012e 0x15400b800d0256 0x1e1c480290212)))) (q (q (q (w 0x11dc04a837308e1 0x140a00bc1d30fb2 0x1a5401f81f10196 0x2d404284ff060a) (w 0x4c06e864b001e 0xf2c0038017001a 0x5dc014801f0712 0x1f6408480990fce)) (q (w 0x6a41f883d907c6 0x74c001804d0a5e 0x81c0a68137004a 0x11dc0a3802d0916) (w 0x51c0168179029e 0x1ac00c400788ee 0x9c08480230c82 0x1c108800300a6))) (q (q (w 0x1e23b81d3004a 0x9400380fd005d 0x112003c0150006 0xc54021400d83ba) (w 0x34262800707c6 0xaa2007c1ab018e 0x10141174013880a 0x5e202816a802b)) (q (w 0x8200cc40500b5 0x1c00d40018002 0x74c0d78012800f 0x7e35080138036) (w 0x1e00880070839 0xfa008c0290559 0xc350401d803a 0xc006801e8043)))))))) (q (q (q (w 0x3a006c00b0066 0x3401980130052 0x1a84001800b0012 0x5e41f8400d8006) (w 0x340e98033002a 0x158c004804908ee 0xc005802103e2 0x19bc0528464801b)) (q (w 0xf641a083f709b2 0x4dc00b81d50032 0x11c400680110212 0x11dc010801d000a) (w 0xc005800903a6 0x11dc0008470800b 0x140018009000e 0x6950036))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h13 h15 h16 h55 h59 h62 h64 h89 h95 h112 h119 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u25 := (R u89 Z1235 89)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u89 (R u82 (R u65 Z864 65) 82) 89)
  have good : Claims4 f s1908709 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1646,(R Z2909 u119 119),Z4156⟩,⟨Z613,(R Z1979 u55 55),Z3328,Z613⟩,⟨Z1053,(R Z2221 u123 123),Z3900,Z1053⟩,⟨(R (R Z1364 u25 25) u59 59),Z2488,Z4054,(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R Z1729 u2 2) 34),Z2997,(R Z190 u66 66)⟩,⟨Z722,Z2031,Z3620,Z722⟩,⟨(R Z1151 u55 55),(R Z2299 u13 13),Z3930,(R Z1151 u55 55)⟩,⟨Z1427,(R (R Z2620 u55 55) u59 59),Z4072,Z1427⟩⟩,⟨⟨Z342,Z1789,Z3116,Z342⟩,⟨(R u82 Z909 82),Z2103,Z3764,(R u82 Z909 82)⟩,⟨Z1210,Z2329,Z4017,Z1210⟩,⟨(R (R Z1470 u13 13) u25 25),Z2697,Z4099,(R (R Z1470 u13 13) u25 25)⟩⟩,⟨⟨(R Z509 u66 66),Z1880,(R Z3226 u125 125),(R Z509 u66 66)⟩,⟨(R Z964 u81 81),Z2174,Z3837,(R Z964 u81 81)⟩,⟨(R u89 Z1268 89),(R u63 (R u15 Z2392 15) 63),Z4035,(R u89 Z1268 89)⟩,⟨Z1542,Z2782,Z4129,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1650,(R (R Z2934 u25 25) u59 59),(R Z4161 u62 62)⟩,⟨Z617,Z1997,Z3496,Z617⟩,⟨Z1064,Z2229,Z3905,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2538 u81 81),Z4059,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),Z3013,(R u65 Z232 65)⟩,⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u143 143),Z2047,Z3686,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u143 143)⟩,⟨Z1158,Z2306,Z3938,Z1158⟩,⟨Z1432,(R (R Z2645 u119 119) u123 123),Z4076,Z1432⟩⟩,⟨⟨Z402,Z1795,(R Z3122 u123 123),Z402⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2114,Z3789,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1214,Z2362,Z4022,Z1214⟩,⟨Z1500,(R Z2726 u55 55),(R Z4105 u112 112),Z1500⟩⟩,⟨⟨(R u15 Z519 15),Z1898,(R u63 Z3240 63),(R u15 Z519 15)⟩,⟨(R u82 Z998 82),Z2197,Z3854,(R u82 Z998 82)⟩,⟨(R u89 Z1280 89),(R u63 (R u15 Z2401 15) 63),Z4040,(R u89 Z1280 89)⟩,⟨(R u63 Z1560 63),Z2794,(R Z4134 u112 112),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1654 u95 95),(R u89 Z2948 89),Z4165⟩,⟨Z653,(R Z2009 u119 119),Z3577,Z653⟩,⟨(R u82 Z1103 82),Z2252,Z3916,(R u82 Z1103 82)⟩,⟨Z1404,(R u98 (R u82 Z2583 82) 98),(R Z4064 u62 62),Z1404⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1740 98),Z3071,(R u65 Z239 65)⟩,⟨Z817,(R Z2063 u112 112),Z3737,Z817⟩,⟨(R (R Z1179 u95 95) u119 119),Z2317,Z3945,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1439,Z2653,Z4084,Z1439⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R u98 Z1828 98),(R u63 Z3138 63),(R u89 (R u65 Z440 65) 89)⟩,⟨Z949,(R u98 Z2148 98),Z3806,Z949⟩,⟨Z1222,Z2374,Z4027,Z1222⟩,⟨Z1529,(R (R Z2747 u119 119) u125 125),Z4112,Z1529⟩⟩,⟨⟨Z547,(R u98 Z1932 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z547⟩,⟨(R u82 Z1008 82),Z2203,Z3875,(R u82 Z1008 82)⟩,⟨(R u18 Z1303 18),(R u127 Z2425 127),Z4045,(R u18 Z1303 18)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z2859,(R Z4138 u112 112),(R u63 (R u15 Z1572 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1689 65) 98),Z2968,(R u65 Z128 65)⟩,⟨Z701,Z2020,Z3616,Z701⟩,⟨(R u82 Z1115 82),Z2259,Z3924,(R u82 Z1115 82)⟩,⟨Z1423,Z2610,Z4068,Z1423⟩⟩,⟨⟨Z330,Z1752,(R (R Z3096 u59 59) u64 64),Z330⟩,⟨(R (R Z828 u79 79) u112 112),Z2093,Z3760,(R (R Z828 u79 79) u112 112)⟩,⟨Z1190,(R Z2325 u125 125),(R Z3960 u62 62),Z1190⟩,⟨Z1444,Z2682,Z4092,Z1444⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R u98 Z1839 98),Z3221,(R u89 (R u65 Z449 65) 89)⟩,⟨Z960,(R u98 Z2157 98),Z3831,Z960⟩,⟨Z1231,Z2382,Z4031,Z1231⟩,⟨Z1535,Z2753,Z4117,Z1535⟩⟩,⟨⟨(R Z559 u79 79),(R u98 Z1943 98),(R u127 Z3295 127),(R Z559 u79 79)⟩,⟨Z1027,Z2214,Z3883,Z1027⟩,⟨(R u89 (R u82 Z1323 82) 89),(R (R Z2458 u16 16) u64 64),(R Z4049 u62 62),(R u89 (R u82 Z1323 82) 89)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z2884 u55 55) u64 64),Z4148,(R (R Z1629 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1647,(R Z2910 u119 119),(R Z4157 u62 62)⟩,⟨Z614,(R (R Z1982 u7 7) u55 55),Z3335,Z614⟩,⟨Z1057,(R Z2222 u123 123),Z3901,Z1057⟩,⟨(R u89 Z1369 89),Z2499,Z4055,(R u89 Z1369 89)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1730 98),Z2998,(R u65 Z221 65)⟩,⟨(R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u143 143),Z2040,Z3635,(R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u143 143)⟩,⟨(R (R Z1153 u7 7) u55 55),(R Z2300 u13 13),(R Z3931 u112 112),(R (R Z1153 u7 7) u55 55)⟩,⟨Z1428,Z2636,Z4073,Z1428⟩⟩,⟨⟨Z345,Z1790,(R Z3118 u123 123),Z345⟩,⟨(R u82 Z910 82),Z2106,Z3784,(R u82 Z910 82)⟩,⟨Z1211,Z2333,Z4018,Z1211⟩,⟨(R u89 Z1478 89),Z2699,Z4100,(R u89 Z1478 89)⟩⟩,⟨⟨(R Z510 u66 66),Z1892,(R Z3227 u125 125),(R Z510 u66 66)⟩,⟨(R Z967 u81 81),(R Z2191 u59 59),Z3839,(R Z967 u81 81)⟩,⟨(R u89 Z1273 89),(R u63 Z2396 63),Z4037,(R u89 Z1273 89)⟩,⟨Z1551,Z2787,Z4131,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1651,(R (R Z2935 u25 25) u59 59),Z4162⟩,⟨Z650,(R Z2005 u119 119),Z3538,Z650⟩,⟨Z1065,Z2230,Z3906,Z1065⟩,⟨Z1394,(R Z2539 u81 81),Z4060,Z1394⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1736 98),Z3015,(R u65 Z233 65)⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u143 143),Z2053,Z3716,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u143 143)⟩,⟨Z1161,Z2307,(R Z3939 u62 62),Z1161⟩,⟨Z1433,(R (R Z2646 u119 119) u123 123),Z4077,Z1433⟩⟩,⟨⟨Z403,Z1796,(R u63 Z3135 63),Z403⟩,⟨Z917,Z2115,Z3792,Z917⟩,⟨Z1215,Z2363,Z4023,Z1215⟩,⟨Z1503,Z2732,Z4107,Z1503⟩⟩,⟨⟨(R u15 Z531 15),Z1900,(R u63 Z3246 63),(R u15 Z531 15)⟩,⟨(R u82 Z999 82),Z2198,Z3858,(R u82 Z999 82)⟩,⟨(R u89 (R Z1285 u81 81) 89),(R u63 (R u15 Z2402 15) 63),(R Z4041 u112 112),(R u89 (R Z1285 u81 81) 89)⟩,⟨(R u63 Z1562 63),Z2802,(R Z4135 u112 112),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1655 u95 95),(R u89 Z2958 89),(R Z4166 u62 62)⟩,⟨Z663,(R Z2010 u119 119),Z3579,Z663⟩,⟨(R u82 Z1107 82),Z2253,(R Z3917 u62 62),(R u82 Z1107 82)⟩,⟨Z1413,(R u98 (R u82 Z2586 82) 98),Z4065,Z1413⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1742 98),(R (R Z3092 u59 59) u64 64),(R Z296 u66 66)⟩,⟨Z820,Z2064,Z3739,Z820⟩,⟨(R (R Z1180 u95 95) u119 119),Z2320,Z3946,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1441,Z2678,(R Z4085 u112 112),Z1441⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1829 98),(R u63 Z3139 63),(R u65 Z443 65)⟩,⟨Z950,(R u98 Z2151 98),Z3826,Z950⟩,⟨Z1223,Z2375,Z4028,Z1223⟩,⟨Z1530,(R (R Z2748 u119 119) u125 125),(R Z4113 u62 62),Z1530⟩⟩,⟨⟨Z548,(R u98 Z1936 98),(R u127 Z3291 127),Z548⟩,⟨(R u82 Z1009 82),Z2207,Z3880,(R u82 Z1009 82)⟩,⟨(R u89 (R u82 Z1316 82) 89),(R (R Z2430 u79 79) u112 112),Z4046,(R u89 (R u82 Z1316 82) 89)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z2880 u55 55) u64 64),(R Z4139 u112 112),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1692 65) 98),Z2969,(R u65 Z129 65)⟩,⟨Z718,Z2021,Z3617,Z718⟩,⟨(R u82 Z1120 82),(R Z2271 u112 112),Z3925,(R u82 Z1120 82)⟩,⟨Z1424,(R (R Z2615 u55 55) u59 59),Z4069,Z1424⟩⟩,⟨⟨Z332,Z1763,Z3111,Z332⟩,⟨(R u18 (R Z900 u2 2) 18),Z2094,Z3761,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,(R Z2326 u125 125),Z3987,Z1191⟩,⟨Z1445,Z2691,Z4094,Z1445⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1840 98),Z3222,(R u65 Z450 65)⟩,⟨Z961,(R u98 Z2160 98),Z3832,Z961⟩,⟨(R u89 Z1262 89),(R u63 Z2385 63),Z4032,(R u89 Z1262 89)⟩,⟨Z1536,Z2756,Z4122,Z1536⟩⟩,⟨⟨(R Z560 u79 79),(R u98 Z1948 98),(R u127 Z3297 127),(R Z560 u79 79)⟩,⟨Z1038,(R Z2217 u123 123),Z3884,Z1038⟩,⟨(R u82 Z1325 82),(R (R Z2459 u16 16) u64 64),Z4050,(R u82 Z1325 82)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z2906 u119 119),Z4149,(R (R Z1630 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1648,Z2912,Z4158⟩,⟨Z615,(R (R Z1983 u7 7) u55 55),Z3339,Z615⟩,⟨Z1058,Z2223,Z3902,Z1058⟩,⟨(R u89 Z1370 89),Z2525,(R Z4056 u112 112),(R u89 Z1370 89)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1731 98),Z3003,(R u65 Z226 65)⟩,⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u143 143),Z2041,Z3641,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u143 143)⟩,⟨(R (R Z1154 u7 7) u55 55),(R Z2302 u13 13),Z3935,(R (R Z1154 u7 7) u55 55)⟩,⟨Z1429,(R (R Z2641 u119 119) u123 123),Z4074,Z1429⟩⟩,⟨⟨(R Z348 u79 79),Z1792,(R Z3119 u123 123),(R Z348 u79 79)⟩,⟨(R u82 Z912 82),Z2109,Z3786,(R u82 Z912 82)⟩,⟨Z1212,(R Z2354 u62 62),Z4019,Z1212⟩,⟨(R u89 Z1490 89),(R Z2721 u55 55),(R Z4102 u62 62),(R u89 Z1490 89)⟩⟩,⟨⟨Z512,Z1893,(R Z3228 u125 125),Z512⟩,⟨Z970,(R Z2193 u59 59),Z3841,Z970⟩,⟨(R u89 Z1274 89),(R u63 (R u15 Z2398 15) 63),Z4038,(R u89 Z1274 89)⟩,⟨Z1552,Z2788,(R Z4132 u62 62),Z1552⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1652,(R (R Z2938 u25 25) u59 59),Z4163⟩,⟨Z651,(R Z2007 u119 119),Z3543,Z651⟩,⟨Z1069,Z2233,(R Z3909 u112 112),Z1069⟩,⟨Z1400,(R u34 (R u18 Z2561 18) 34),Z4061,Z1400⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1737 98),Z3016,(R u65 Z237 65)⟩,⟨Z814,Z2056,Z3722,Z814⟩,⟨(R Z1176 u95 95),Z2309,Z3943,(R Z1176 u95 95)⟩,⟨Z1437,Z2647,(R Z4078 u62 62),Z1437⟩⟩,⟨⟨Z404,(R u98 Z1826 98),(R u63 Z3136 63),Z404⟩,⟨Z935,(R u34 Z2125 34),Z3803,Z935⟩,⟨Z1216,Z2364,Z4024,Z1216⟩,⟨Z1527,Z2733,Z4108,Z1527⟩⟩,⟨⟨Z541,Z1901,(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64),Z541⟩,⟨(R u82 Z1000 82),Z2200,Z3860,(R u82 Z1000 82)⟩,⟨(R u89 (R Z1286 u81 81) 89),(R u127 Z2420 127),Z4043,(R u89 (R Z1286 u81 81) 89)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z2804,(R Z4136 u112 112),(R u63 (R u15 Z1563 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1656 u95 95),(R (R Z2959 u123 123) u125 125),(R Z4167 u62 62)⟩,⟨Z664,Z2011,Z3596,Z664⟩,⟨(R u82 Z1109 82),Z2257,Z3922,(R u82 Z1109 82)⟩,⟨Z1414,(R u98 (R u82 Z2587 82) 98),Z4066,Z1414⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R Z1745 u66 66) 98),(R (R Z3093 u59 59) u64 64),(R Z298 u66 66)⟩,⟨(R (R Z825 u79 79) u112 112),Z2076,Z3745,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2323 u125 125),(R Z3952 u112 112),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1442,Z2679,(R Z4086 u112 112),Z1442⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R u98 Z1836 98),(R u63 Z3140 63),(R u89 (R u65 Z446 65) 89)⟩,⟨Z951,(R u98 Z2152 98),Z3829,Z951⟩,⟨Z1225,(R Z2376 u112 112),Z4029,Z1225⟩,⟨Z1533,(R (R Z2750 u119 119) u125 125),Z4114,Z1533⟩⟩,⟨⟨Z554,(R u98 Z1937 98),(R u127 Z3292 127),Z554⟩,⟨(R u82 Z1011 82),Z2209,Z3881,(R u82 Z1011 82)⟩,⟨(R u89 (R u82 Z1319 82) 89),Z2446,Z4047,(R u89 (R u82 Z1319 82) 89)⟩,⟨Z1606,(R (R Z2881 u55 55) u64 64),(R (R Z4140 u62 62) u112 112),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1694 65) 98),(R Z2991 u62 62),(R u65 Z130 65)⟩,⟨Z720,Z2027,Z3618,Z720⟩,⟨Z1126,(R Z2275 u112 112),Z3928,Z1126⟩,⟨Z1425,(R (R Z2616 u55 55) u59 59),(R Z4070 u112 112),Z1425⟩⟩,⟨⟨Z333,Z1777,Z3112,Z333⟩,⟨(R u82 Z906 82),Z2097,Z3762,(R u82 Z906 82)⟩,⟨Z1192,(R Z2327 u125 125),(R Z3999 u112 112),Z1192⟩,⟨Z1446,Z2692,Z4096,Z1446⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z1852,(R Z3224 u125 125),(R u89 (R u65 Z452 65) 89)⟩,⟨Z962,(R u98 Z2161 98),Z3833,Z962⟩,⟨(R u89 Z1264 89),(R u63 Z2388 63),(R Z4033 u62 62),(R u89 Z1264 89)⟩,⟨Z1539,Z2757,(R Z4123 u62 62),Z1539⟩⟩,⟨⟨Z598,(R u98 Z1950 98),(R u127 Z3299 127),Z598⟩,⟨Z1051,(R Z2219 u123 123),Z3885,Z1051⟩,⟨(R u82 Z1329 82),(R (R Z2460 u16 16) u64 64),Z4052,(R u82 Z1329 82)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z2907 u119 119),Z4150,(R (R Z1631 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1649,(R Z2933 u59 59),Z4160⟩,⟨Z616,Z1991,Z3341,Z616⟩,⟨Z1063,Z2224,Z3903,Z1063⟩,⟨(R u89 Z1381 89),(R Z2537 u81 81),Z4058,(R u89 Z1381 89)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1732 98),Z3004,(R u65 Z231 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u143 143),Z2043,Z3680,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u143 143)⟩,⟨Z1156,Z2303,Z3937,Z1156⟩,⟨Z1430,(R (R Z2642 u119 119) u123 123),Z4075,Z1430⟩⟩,⟨⟨Z388,Z1794,(R Z3120 u123 123),Z388⟩,⟨(R u82 Z914 82),Z2112,Z3787,(R u82 Z914 82)⟩,⟨Z1213,Z2361,Z4021,Z1213⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2722 u55 55),Z4104,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z518 15),Z1894,(R u63 Z3239 63),(R u15 Z518 15)⟩,⟨(R u82 Z997 82),(R Z2195 u59 59),Z3849,(R u82 Z997 82)⟩,⟨(R u89 Z1277 89),(R u63 Z2399 63),Z4039,(R u89 Z1277 89)⟩,⟨(R u63 Z1557 63),Z2793,(R Z4133 u112 112),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1653 u95 95),(R u89 Z2947 89),(R Z4164 u62 62)⟩,⟨Z652,(R Z2008 u119 119),Z3572,Z652⟩,⟨(R Z1074 u81 81),Z2242,Z3914,(R Z1074 u81 81)⟩,⟨Z1401,(R u98 (R u82 Z2577 82) 98),Z4063,Z1401⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),Z3017,(R u65 Z238 65)⟩,⟨Z815,(R Z2059 u112 112),Z3733,Z815⟩,⟨(R (R Z1177 u95 95) u119 119),Z2311,Z3944,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1438,Z2652,Z4080,Z1438⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1827 98),(R u63 Z3137 63),(R u65 Z434 65)⟩,⟨Z948,(R u98 Z2145 98),Z3805,Z948⟩,⟨Z1217,Z2365,(R Z4025 u112 112),Z1217⟩,⟨Z1528,Z2745,Z4110,Z1528⟩⟩,⟨⟨Z546,(R u34 Z1922 34),(R u127 Z3251 127),Z546⟩,⟨(R u82 Z1007 82),Z2201,Z3861,(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R u127 Z2422 127),Z4044,(R u18 Z1299 18)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z2805,(R Z4137 u112 112),(R u63 (R u15 Z1569 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1657 u95 95),Z2965,(R u65 Z127 65)⟩,⟨(R Z666 u79 79),Z2019,Z3614,(R Z666 u79 79)⟩,⟨(R u82 Z1113 82),Z2258,Z3923,(R u82 Z1113 82)⟩,⟨Z1421,Z2594,Z4067,Z1421⟩⟩,⟨⟨Z329,Z1746,(R (R Z3094 u59 59) u64 64),Z329⟩,⟨(R (R Z827 u79 79) u112 112),Z2091,Z3758,(R (R Z827 u79 79) u112 112)⟩,⟨Z1182,Z2324,Z3959,Z1182⟩,⟨Z1443,Z2681,Z4090,Z1443⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),Z3220,(R u65 Z447 65)⟩,⟨Z952,(R u98 Z2154 98),Z3830,Z952⟩,⟨Z1226,(R Z2377 u112 112),Z4030,Z1226⟩,⟨Z1534,(R (R Z2752 u119 119) u125 125),(R Z4115 u112 112),Z1534⟩⟩,⟨⟨Z558,(R u98 Z1942 98),(R u127 Z3294 127),Z558⟩,⟨Z1023,Z2211,Z3882,Z1023⟩,⟨(R u89 (R u82 Z1322 82) 89),(R Z2456 u64 64),Z4048,(R u89 (R u82 Z1322 82) 89)⟩,⟨(R Z1628 u64 64),(R (R Z2883 u55 55) u64 64),Z4146,(R Z1628 u64 64)⟩⟩⟩,⟨⟨⟨Z139,(R u98 (R u65 Z1695 65) 98),Z2992,Z139⟩,⟨Z721,Z2030,Z3619,Z721⟩,⟨Z1129,Z2276,Z3929,Z1129⟩,⟨Z1426,(R (R Z2619 u55 55) u59 59),Z4071,Z1426⟩⟩,⟨⟨Z336,Z1780,Z3115,Z336⟩,⟨(R u82 Z907 82),Z2102,Z3763,(R u82 Z907 82)⟩,⟨Z1202,(R Z2328 u125 125),Z4013,Z1202⟩,⟨Z1447,Z2696,Z4098,Z1447⟩⟩,⟨⟨Z486,Z1866,(R Z3225 u125 125),Z486⟩,⟨Z963,(R u98 Z2163 98),Z3835,Z963⟩,⟨(R u89 Z1265 89),(R u63 Z2390 63),Z4034,(R u89 Z1265 89)⟩,⟨Z1541,Z2781,(R Z4124 u112 112),Z1541⟩⟩,⟨⟨Z612,Z1958,(R Z3316 u112 112),Z612⟩,⟨Z1052,(R Z2220 u123 123),Z3886,Z1052⟩,⟨(R u82 Z1332 82),(R (R Z2461 u16 16) u64 64),Z4053,(R u82 Z1332 82)⟩,⟨Z1645,(R Z2908 u119 119),(R Z4152 u62 62),Z1645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
