import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568226 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 106113677893777) (lf 127007486173319) (lf 64329148424243)) (node (node (lf 43432789811215) (lf 131954281152576) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034123400) (lf 62128917192721) (lf 3211529)) (node (lf 17044108140551) (lf 132504104607913) (lf 66526426882073) (lf 3342663)) (node (lf 711654513434574986) (lf 136902151184567) (lf 131407143526567) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 13490512009) (lf 136905641320661)) (node (node (lf 113811198713999) (lf 126457662455886) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 133605092925651) (lf 3440927)) (node (lf 100615582834823) (lf 133603213598867) (lf 6241869899) (lf 3375457)) (node (lf 1302559) (lf 9150449853405299277976) (lf 132506789404873) (lf 126454038577176))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 88859811120682653817520134) (lf 6241755149) (lf 136904835801273)) (node (node (lf 7674566190327676371080) (lf 1876058) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96218744414351) (lf 14832836821) (lf 3506479)) (node (lf 84628054252200188107210772) (lf 16443187381) (lf 14967038159) (lf 3375473)) (node (lf 999887088878043286) (lf 1441187618913386528) (lf 7181262891) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 12483035194) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 131405532684431) (lf 16376496348)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 122610110881943) (lf 3350935)) (node (lf 1269787) (lf 100617260679318) (lf 860261) (lf 3219847)) (node (lf 53328528777241) (lf 1745101) (lf 1657386792527921232) (lf 10604027934)))) (node (node (node (node (lf 1335431) (lf 786467) (lf 1335431) (lf 1335431)) (lf 864779649745649808) (lf 1035941177416278150) (lf 134706483585203)) (node (node (lf 43433863536651) (lf 14362001475) (lf 43433863536651) (lf 43433863536651)) (lf 58827026554891) (lf 132505178595473) (lf 3490065)) (node (lf 30238650327059) (lf 8855234388183685070992) (lf 103972048106303450790821912) (lf 3539279)) (node (lf 51131384569877) (lf 106115288703129) (lf 1044962122311188646) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 113261375242286) (lf 10134610055) (lf 10134610055)) (lf 1482921) (lf 15638143177) (lf 16712114389)) (node (node (lf 96217938911367) (lf 136353267253326) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 1744981) (lf 3178789)) (node (lf 118208171532435) (lf 1482805) (lf 6107521051) (lf 3514795)) (node (lf 1288047087694561294) (lf 3959775259) (lf 128108608430249) (lf 136349643374616))) (node (node (node (lf 110512261177481) (lf 12214599734) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707719) (lf 14832771277) (lf 136904768684216)) (node (node (lf 7674638256168252833928) (lf 16241279066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1071953480082866342) (lf 14832803989) (lf 3277107)) (node (lf 101715631349911) (lf 31339772698647) (lf 53332555800657) (lf 3506545)) (node (lf 1318945) (lf 12953518240) (lf 132507057627309) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 7046832169) (lf 8781650092566125297806) (lf 3187075)) (node (node (lf 14161207443) (lf 15435907174) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 999917878962176198) (lf 3506497)) (node (lf 50029859676187) (lf 35737953558553) (lf 1941733) (lf 85771570872336)) (node (lf 35736342700049) (lf 1630279) (lf 132507192107185) (lf 131951999451166)))) (node (node (node (node (lf 89070240874630) (lf 15436374118) (lf 89070240874630) (lf 89070240874630)) (lf 417827) (lf 4899528713) (lf 134156727763122)) (node (node (lf 43433863667727) (lf 16107044931) (lf 43433863667727) (lf 43433863667727)) (lf 102815948431499) (lf 941365585509941392) (lf 3424537)) (node (lf 47832447049751) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3424599)) (node (lf 121506572230805) (lf 136902151184553) (lf 66528037642343) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 11677769774) (lf 13355901063) (lf 13355901063)) (lf 1876149) (lf 50033081294923) (lf 66527500640313)) (node (node (lf 7600842263877932630150) (lf 15369683030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1360113478899417102) (lf 6241853525) (lf 3309861)) (node (lf 118209782210711) (lf 7852171315) (lf 53332555816989) (lf 3342691)) (node (lf 122606352326811) (lf 12550750362) (lf 136904835670185) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 12214681654) (lf 1138699) (lf 1138699)) (lf 127005875364007) (lf 15906480269) (lf 876635)) (node (node (lf 5570207763) (lf 868448) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 1540279456911474758) (lf 3424567)) (node (lf 101715631349897) (lf 1396146674501730326) (lf 1585320401323032608) (lf 3252619)) (node (lf 53328528793629) (lf 614467) (lf 16175194319) (lf 95668115193886))) (node (node (node (lf 9887797121271134789642) (lf 113262583201856) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11342766217) (lf 53331750412365) (lf 3293443)) (node (node (lf 10182981059645553156114) (lf 16107044970) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030849705) (lf 999917328870719638) (lf 3195205)) (node (lf 85232590957988797898440714) (lf 66524816023593) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 88521357631641) (lf 98531217821732469624815622) (lf 1085498367919587536) (lf 11678277678)))) (node (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (lf 1466531) (lf 5973286921) (lf 66528306159701)) (node (node (lf 96216999387271) (lf 13825163342) (lf 96216999387271) (lf 96216999387271)) (lf 4094009387) (lf 63228026216531) (lf 3326235)) (node (lf 118207768879251) (lf 133603213615283) (lf 1117012018962530504) (lf 3211609)) (node (lf 990879889489084564) (lf 9150449853405433594024) (lf 66528037642281) (lf 117657945423896))) (node (node (node (lf 9740205152083120300038) (lf 133052584837166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 56628540153895) (lf 1679437) (lf 1693419987324829752)) (node (node (lf 82209907429036952849072136) (lf 133055269191766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524510351) (lf 7852433429) (lf 3309867)) (node (lf 7896026202252887867526) (lf 7852171285) (lf 12839352759550854397980) (lf 3539303)) (node (lf 122606218076303) (lf 11658617006051033448476) (lf 9150666052578913616040) (lf 113260167282716))) (node (node (node (lf 2885902347) (lf 105565599039546) (lf 2885902347) (lf 2885902347)) (lf 8486322024707362447522) (lf 1504246261309063182) (lf 16376496348)) (node (node (lf 3422773267) (lf 868453) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 122610110882003) (lf 3211577)) (node (lf 7969822190145161576596) (lf 101717107859607) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 16040714415) (lf 113260301500446))) (node (node (node (lf 918828891648401546) (lf 12885729344) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637815465) (lf 62127843434513) (lf 3482023)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751766673) (lf 53332287348809) (lf 3162439)) (node (lf 102814874558611) (lf 101717107974297) (lf 128108608643271) (lf 117657408552976)) (node (lf 106113677910169) (lf 127008023060679) (lf 1085497268139327664) (lf 12885426211))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362632278) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677861009) (lf 127008023044231) (lf 7718330419)) (node (node (lf 43433863553039) (lf 133053792796736) (lf 43433863553039) (lf 43433863553039)) (lf 1400875) (lf 132505178595533) (lf 3326217)) (node (lf 30238650343447) (lf 132503030800529) (lf 66526963769429) (lf 3359055)) (node (lf 1286173) (lf 101717107875993) (lf 127008828350631) (lf 9664544784))) (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 14564335817) (lf 136905641320629)) (node (node (lf 96217938911371) (lf 13825294414) (lf 96217938911371) (lf 96217938911371)) (lf 15906218155) (lf 133605092909203) (lf 3473695)) (node (lf 118207768879239) (lf 6863008549520194945170) (lf 6241869851) (lf 3440993)) (node (lf 10551681742394114621454) (lf 1531963) (lf 132506789404841) (lf 10201415704))) (node (node (node (lf 110512261111943) (lf 113261912113206) (lf 110512261111943) (lf 110512261111943)) (lf 100617059377319) (lf 14027432139) (lf 136905574121688)) (node (node (lf 7674638247921714299016) (lf 15435874394) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131403384971431) (lf 16443449557) (lf 3522863)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 14967038111) (lf 3441009)) (node (lf 999887088878043278) (lf 1441187618644951072) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 3825541159) (lf 8781650092566125297862) (lf 1958111)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 122609976631495) (lf 3375425)) (node (lf 17044376608787) (lf 1515577) (lf 958565) (lf 3416479)) (node (lf 35736342732817) (lf 1876173) (lf 1657386792527921200) (lf 15369224222)))) (node (node (node (node (lf 1204363) (lf 1335392) (lf 1204363) (lf 1204363)) (lf 864779649745617040) (lf 1035945575462789254) (lf 133605898215603)) (node (node (lf 25840603750407) (lf 737347) (lf 25840603750407) (lf 25840603750407)) (lf 90068884532266470469812234) (lf 132505178579089) (lf 3522833)) (node (lf 47830836371475) (lf 8855301943827497320592) (lf 136903762043093) (lf 3162451)) (node (lf 85835946946058649289785356) (lf 136902151184565) (lf 1071984270166769830) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 1876137) (lf 14564270217) (lf 16712114357)) (node (node (lf 113810124955783) (lf 14362034262) (lf 113810124955783) (lf 113810124955783)) (lf 26941189316623) (lf 6241820755) (lf 3195173)) (node (lf 118209782145171) (lf 3825639475) (lf 12765561280206010400794) (lf 3539297)) (node (lf 1288046537603203086) (lf 102816351084699) (lf 136905372803273) (lf 86871887822876))) (node (node (node (lf 900812294115631238) (lf 12214640694) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875314855) (lf 15906513101) (lf 942187)) (node (node (lf 1204243) (lf 16643981402) (lf 1204243) (lf 1204243)) (lf 1071953480082866318) (lf 16443416725) (lf 3309875)) (node (lf 119307817394327) (lf 11437233557518980268054) (lf 53332287299617) (lf 3539313)) (node (lf 18144022470681) (lf 12953452704) (lf 15906480301) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 3825541129) (lf 8781650092566125265038) (lf 3195139)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 999917878962176150) (lf 3522881)) (node (lf 50029859659795) (lf 66524816023607) (lf 2007269) (lf 86871082516496)) (node (lf 53328528744465) (lf 56630687899719) (lf 132507057856721) (lf 133051511095326)))) (node (node (node (node (lf 1105927) (lf 868387) (lf 1105927) (lf 1105927)) (lf 811043) (lf 7047094345) (lf 1099011914909499570)) (node (node (lf 87420906365067) (lf 16241279043) (lf 87420906365067) (lf 87420906365067)) (lf 102816082649227) (lf 1080978823225868432) (lf 3490073)) (node (lf 84023517546404981246148614) (lf 102816619602099) (lf 136903762043033) (lf 3473751)) (node (lf 121506572230797) (lf 136902151184537) (lf 66527500755017) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 15369355310) (lf 13356032135) (lf 13356032135)) (lf 1026919682631073954) (lf 58829174317131) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 1360113478899384334) (lf 7852466261) (lf 3326245)) (node (lf 118209782145159) (lf 4094107701) (lf 51133398229021) (lf 3359079)) (node (lf 122606352326807) (lf 102816283967642) (lf 9150666052579048063176) (lf 102265050841116))) (node (node (node (lf 1812062219) (lf 131953610063926) (lf 1812062219) (lf 1812062219)) (lf 127005338427527) (lf 1695823) (lf 876603)) (node (node (lf 1812127763) (lf 16107044960) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 1540279456911474710) (lf 3473719)) (node (lf 119309428072601) (lf 1396146124410372118) (lf 1585320401054597152) (lf 3375481)) (node (lf 18144022437905) (lf 680003) (lf 16175194287) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 53331750412361) (lf 3326211)) (node (node (lf 86321931657363) (lf 16241279082) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783057) (lf 1777753) (lf 3227973)) (node (lf 87421711769747) (lf 66524816023577) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 88521357631633) (lf 118211393167559) (lf 1085498367919587504) (lf 12214255651)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 14027399367) (lf 66528306159669)) (node (node (lf 113809185431687) (lf 13825212494) (lf 113809185431687) (lf 113809185431687)) (lf 3020251149) (lf 50033618214931) (lf 3391773)) (node (lf 87421443301511) (lf 102816619585683) (lf 977398781112287384) (lf 3539291)) (node (lf 990879889489084556) (lf 9150449853405433594008) (lf 108807456308923179341512744) (lf 10201284632))) (node (node (node (lf 9740205152083657170950) (lf 136351119769646) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 30239724199943) (lf 6241755211) (lf 136905641238745)) (node (node (lf 114908697059469) (lf 136353804124246) (lf 114908697059469) (lf 114908697059469)) (lf 131403519221931) (lf 14564368595) (lf 3359023)) (node (lf 7896026205551489900678) (lf 12416622771) (lf 14832803997) (lf 3211625)) (node (lf 122606218043535) (lf 1581121) (lf 7315742763) (lf 117658213859356))) (node (node (node (lf 5033385995) (lf 113262180548666) (lf 5033385995) (lf 5033385995)) (lf 8486285992611741450374) (lf 1504246261309030414) (lf 1999084)) (node (node (lf 5570256915) (lf 1876074) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 119311441748167) (lf 3309881)) (node (lf 7969822186296669536392) (lf 101167352135846) (lf 126459139874978) (lf 3506553)) (node (lf 53328528793617) (lf 1679561) (lf 1080995317645164718) (lf 117658348077086))) (node (node (node (lf 918828892453707914) (lf 15369502784) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524425) (lf 62128917192781) (lf 3514795)) (node (node (lf 954862087519248530) (lf 136355683172466) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 66526963769431) (lf 3211591)) (node (lf 102814874558603) (lf 136901614297269) (lf 131407277777063) (lf 9664413712)) (node (lf 106113677910161) (lf 118210990497927) (lf 1990771) (lf 12886237248))))) (node (node (node (node (node (lf 1138823) (lf 737315) (lf 1138823) (lf 1138823)) (lf 725166411895472272) (lf 1035945575865450695) (lf 134706483716307)) (node (node (lf 25840603750411) (lf 136352327729216) (lf 25840603750411) (lf 25840603750411)) (lf 58827026571307) (lf 114912858316945) (lf 3293453)) (node (lf 47830836387863) (lf 132504104607889) (lf 66526963769417) (lf 3457359)) (node (lf 33537051025421) (lf 136901614297257) (lf 1071984270166999238) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (lf 1482915) (lf 15638077641) (lf 16443662549)) (node (node (lf 113810124955787) (lf 131955220676686) (lf 113810124955787) (lf 113810124955787)) (lf 15906250925) (lf 117661972979858) (lf 3490079)) (node (lf 118209782161559) (lf 8929043885775664726162) (lf 6107586635) (lf 3473761)) (node (lf 1288047087694594070) (lf 4094124075) (lf 136904835915977) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 14832738507) (lf 136905574121656)) (node (node (lf 7674638256168252850316) (lf 868442) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 131403384971407) (lf 14564368533) (lf 3244337)) (node (lf 84122774184073) (lf 1499191) (lf 14966972575) (lf 3457393)) (node (lf 999887088878010510) (lf 106115288670369) (lf 16175177933) (lf 10469851164))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 2751782921) (lf 8191291231262545068174) (lf 1949918)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3440961)) (node (lf 17044376608779) (lf 35737953558581) (lf 1876195) (lf 3383707)) (node (lf 53328528777233) (lf 1876181) (lf 1657386792527724592) (lf 126454441230366)))) (node (node (node (node (lf 1335435) (lf 1876131) (lf 1335435) (lf 1335435)) (lf 319523) (lf 5973286983) (lf 134156727894226)) (node (node (lf 43432789794823) (lf 786499) (lf 43432789794823) (lf 43432789794823)) (lf 102816082665643) (lf 132505178546321) (lf 3178773)) (node (lf 30238650327047) (lf 8855301943827497287824) (lf 119311441764505) (lf 3342675)) (node (lf 121506840682651) (lf 136901614280857) (lf 1071983720075411622) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 11677679662) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 15638012041) (lf 9150688575524852891828)) (node (node (lf 113811198697607) (lf 14362083414) (lf 113811198697607) (lf 113811198697607)) (lf 11142049619144025096206) (lf 7852433491) (lf 3227941)) (node (lf 100615985488007) (lf 4094074931) (lf 1810525) (lf 3162467)) (node (lf 88521357615255) (lf 12550815914) (lf 136905372803241) (lf 10469269532))) (node (node (node (lf 900812294652502150) (lf 15369420854) (lf 900812294652502150) (lf 900812294652502150)) (lf 127004935774343) (lf 15906611405) (lf 942171)) (node (node (lf 1812111379) (lf 1876064) (lf 1812111379) (lf 1812111379)) (lf 1071953480082833550) (lf 9003002018649834406036) (lf 3326259)) (node (lf 101715631349909) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3309941)) (node (lf 18144022470673) (lf 106115221553312) (lf 1080994217999302828) (lf 10603487262))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 8781650092016033906830) (lf 3227907)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 972895731106496662) (lf 3547567)) (node (lf 50029859659787) (lf 66524279136281) (lf 1892455) (lf 10939924496)) (node (lf 53330676293657) (lf 56630687948871) (lf 132507057856689) (lf 136350046027806)))) (node (node (node (node (lf 1006706695) (lf 1335402) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 5436416009) (lf 133605831098546)) (node (node (lf 113809185431691) (lf 16643981379) (lf 113809185431691) (lf 113809185431691)) (lf 783720904639398026) (lf 1728595) (lf 3522841)) (node (lf 87421443301523) (lf 133602945179827) (lf 136903762026649) (lf 3490135)) (node (lf 720662262378037388) (lf 136901614182553) (lf 66527500754985) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 11677810734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 58829979639883) (lf 1693419988130267192)) (node (node (lf 82208726765350394861289480) (lf 14362165334) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1360112928808026126) (lf 7852499029) (lf 3211559)) (node (lf 6715326495144419672198) (lf 4094074901) (lf 53332555767837) (lf 3424615)) (node (lf 122606352326799) (lf 35738221977629) (lf 8855486620552901755048) (lf 105563585773596))) (node (node (node (lf 2885804043) (lf 133053121708086) (lf 2885804043) (lf 2885804043)) (lf 127005875298439) (lf 44535523106831) (lf 745531)) (node (node (lf 3422740499) (lf 16241279072) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 1540279456911376406) (lf 3506487)) (node (lf 6789122479188201341064) (lf 101717107957927) (lf 12986944727638820388896) (lf 3424633)) (node (lf 35736342749209) (lf 811075) (lf 16040911055) (lf 102265185058846))) (node (node (node (lf 95118293082253) (lf 12885639232) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 62128917192783) (lf 3350935)) (node (node (lf 99516339658901) (lf 16643981418) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607919) (lf 53332287348821) (lf 3293509)) (node (lf 87421711769739) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 105562780467216)) (node (lf 106113677910173) (lf 127007486189767) (lf 1085498367919390896) (lf 12215148598)))) (node (node (node (node (lf 2617368583) (lf 16241680498) (lf 2617368583) (lf 2617368583)) (lf 368681) (lf 14564270279) (lf 13724904574675183108148)) (node (node (lf 96217938927759) (lf 13825253454) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 63227757748243) (lf 3359007)) (node (lf 100615985504407) (lf 133603213631667) (lf 1117012018828214424) (lf 3244381)) (node (lf 990878240020267148) (lf 9150418326558640242840) (lf 108807751488355205353373736) (lf 10201333784))) (node (node (node (lf 84122371432583) (lf 102266795671606) (lf 84122371432583) (lf 84122371432583)) (lf 56628540203047) (lf 5167996941) (lf 136905641238713)) (node (node (lf 114909770817679) (lf 786522) (lf 114909770817679) (lf 114909770817679)) (lf 97318524477583) (lf 14832804051) (lf 3440943)) (node (lf 7896026205551422750854) (lf 12148170901) (lf 14832738461) (lf 3342697)) (node (lf 720663361889681550) (lf 35738222010417) (lf 7181459531) (lf 10469720092))) (node (node (node (lf 5033517067) (lf 117660227125306) (lf 5033517067) (lf 5033517067)) (lf 8486322021408760414342) (lf 1504245711217672206) (lf 1999068)) (node (node (lf 5570453523) (lf 16107044965) (lf 5570453523) (lf 5570453523)) (lf 62126769446957) (lf 119311441748119) (lf 3277117)) (node (lf 7969822190145161576584) (lf 101167352135830) (lf 133056209641634) (lf 3539321)) (node (lf 53330676293663) (lf 1745097) (lf 1974385) (lf 10603937822))) (node (node (node (lf 1171471) (lf 126456722931776) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 53331750395921) (lf 3547567)) (node (lf 1237015) (lf 132503030833297) (lf 53332287348761) (lf 3227975)) (node (lf 102815008776339) (lf 106115288719529) (lf 128108608413863) (lf 9664462864)) (node (lf 88521223381137) (lf 127008023109831) (lf 7852679251) (lf 13825064995))))) (node (node (node (node (node (lf 1204359) (lf 1335386) (lf 1204359) (lf 1204359)) (lf 864779649745649816) (lf 963883583378350214) (lf 134706483716275)) (node (node (lf 43432789794827) (lf 13825065027) (lf 43432789794827) (lf 43432789794827)) (lf 58827831894059) (lf 132505178595529) (lf 3457297)) (node (lf 47832447000599) (lf 8855301943827497320616) (lf 66526963769369) (lf 3490127)) (node (lf 51131384569883) (lf 136901614297241) (lf 1071984270166999206) (lf 133050571571216))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (lf 1417385) (lf 14027399305) (lf 16443662517)) (node (node (lf 113811198697611) (lf 133054732320846) (lf 113811198697611) (lf 113811198697611)) (lf 15906218125) (lf 133055135768722) (lf 3522847)) (node (lf 100615985488019) (lf 8929061900174174208146) (lf 6107586587) (lf 3490145)) (node (lf 1288047087694594062) (lf 4094124059) (lf 136904835915945) (lf 133051108442136))) (node (node (node (lf 110511187435657) (lf 12214550582) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 15906480331) (lf 136905573990584)) (node (node (lf 7674638256168252850312) (lf 16107044954) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 792729753094504590) (lf 16443482325) (lf 3162419)) (node (lf 101715094462613) (lf 31339772796967) (lf 122609909481630) (lf 3482023)) (node (lf 999886538786652302) (lf 12953518256) (lf 16175177901) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 12483117114) (lf 11476787339) (lf 11476787339)) (lf 3288670217) (lf 8781587041621250719886) (lf 3162371)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 122609976533143) (lf 3473729)) (node (lf 32437673631771) (lf 35737953558569) (lf 1908965) (lf 83572547584016)) (node (lf 53330676293661) (lf 125358554317000) (lf 1657386792259289136) (lf 10604068894)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 352291) (lf 7047028807) (lf 134156727894194)) (node (node (lf 43433863536647) (lf 868419) (lf 43433863536647) (lf 43433863536647)) (lf 96218878664843) (lf 1080978823360118984) (lf 3211543)) (node (lf 47830836371463) (lf 1466419) (lf 136903762043081) (lf 3359063)) (node (lf 86322065875085) (lf 106115288604825) (lf 1908841) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 11677728814) (lf 11208417415) (lf 11208417415)) (lf 1876141) (lf 8560262142083443769480) (lf 2039929)) (node (node (lf 113811198828687) (lf 14362124374) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417126) (lf 5704933397) (lf 3260709)) (node (lf 118208171532423) (lf 3557187605) (lf 53332555817045) (lf 3260771)) (node (lf 88521357615247) (lf 12550815898) (lf 132506789159081) (lf 10940022812))) (node (node (node (lf 900812294652559497) (lf 126456051843126) (lf 900812294652559497) (lf 900812294652559497)) (lf 100617059360903) (lf 14832738445) (lf 942139)) (node (node (lf 3422724115) (lf 15435874400) (lf 3422724115) (lf 3422724115)) (lf 1071952929991475342) (lf 1761367) (lf 3359031)) (node (lf 119309428007061) (lf 1396146674501828630) (lf 1585320401323098144) (lf 3342709)) (node (lf 35736342749213) (lf 581699) (lf 16175194343) (lf 10940039198))) (node (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (lf 12416524455) (lf 1712209) (lf 3285391)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 999917878962077846) (lf 3178821)) (node (lf 50031738740763) (lf 66524816023605) (lf 57731273252903) (lf 95667175669776)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 132507057660081) (lf 11677319203)))) (node (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 7047159881) (lf 2007157)) (node (node (lf 87420906365063) (lf 117661569302606) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 50033618231379) (lf 3244315)) (node (lf 100615582834835) (lf 102816485367955) (lf 136903761928345) (lf 3539287)) (node (lf 8117288054694580748428) (lf 7084382990303170461848) (lf 66528037642313) (lf 113259898847256))) (node (node (node (lf 40133852274697) (lf 131953073193006) (lf 40133852274697) (lf 40133852274697)) (lf 30239724216359) (lf 13691871370) (lf 1693419988130136120)) (node (node (lf 82209907429036952849072140) (lf 131955757547606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510375) (lf 6241820693) (lf 3244331)) (node (lf 7896026205551489900690) (lf 7852236853) (lf 53332555702301) (lf 3457383)) (node (lf 122606218076311) (lf 35738221912093) (lf 9150634525732254580904) (lf 10469531676))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 6715398561535624495238) (lf 1504246261309063238) (lf 16443613405)) (node (node (lf 5570224147) (lf 16643981408) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 1540278906820018198) (lf 3522871)) (node (lf 7969714099905612644488) (lf 101717107957911) (lf 1859683) (lf 3449251)) (node (lf 53328528793625) (lf 827465) (lf 16040911023) (lf 105563719991326))) (node (node (node (lf 112710479126669) (lf 12885688384) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 53331750412305) (lf 3449251)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849681) (lf 66526426882133) (lf 3342661)) (node (lf 102815008792731) (lf 106115288719541) (lf 131407277777123) (lf 113259361976336)) (node (lf 88521357598865) (lf 113812943986823) (lf 1085498367650955440) (lf 12483584058)))) (node (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 10773348927599370633250) (lf 15638012103) (lf 16712114419)) (node (node (lf 113810124972175) (lf 15369617486) (lf 113810124972175) (lf 113810124972175)) (lf 4094009357) (lf 102158438020455122562727954) (lf 3408159)) (node (lf 118208171548823) (lf 133602945163411) (lf 6241869907) (lf 3318163)) (node (lf 990879889489035404) (lf 9150449853405433495704) (lf 136905372803303) (lf 15369175064))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 88859811084653856798556166) (lf 6241787981) (lf 136905641107641)) (node (node (lf 6493974569610265067656) (lf 827482) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 131403519221903) (lf 16443416787) (lf 3457327)) (node (lf 1253401) (lf 16443154611) (lf 121510263619740) (lf 3285391)) (node (lf 8191075032088930599054) (lf 1441187618913452064) (lf 7181459499) (lf 10469769244))) (node (node (node (lf 9597722763) (lf 12482986042) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 122609439662223) (lf 1933532)) (node (node (lf 10403094675) (lf 16108003440) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 122610110881991) (lf 3309885)) (node (lf 7969822190145161560200) (lf 101167352037526) (lf 827491) (lf 3187075)) (node (lf 35736342732825) (lf 1876169) (lf 62129454063665) (lf 10603986974))) (node (node (node (lf 25840603766799) (lf 12885770304) (lf 25840603766799) (lf 25840603766799)) (lf 15637749897) (lf 53331750363153) (lf 3383707)) (node (lf 17044108140563) (lf 106114751733905) (lf 66526426882121) (lf 3293511)) (node (lf 102815008776331) (lf 106115288719513) (lf 131407143526599) (lf 15369109520)) (node (lf 106113677893785) (lf 118211393151111) (lf 7852679219) (lf 13825761358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23f63be82db105d 0x23fe16d82e31049 0x23fc3b782d90ee9 0x23fe23a84568edf) (w 0x11a2480c42307cd 0xac2481c46d0836 0x1d94399490580fe 0x241e3b2869c8e67)) (q (w 0x242e0d289098dc6 0x235a486c7570d79 0x1e82487c8cf0b22 0x244e2c889118a0e) (w 0x1e9248ac7650dc5 0x245e47c88d30a0e 0x1baa48cc0e5075d 0x244446746eb8cfa))) (q (q (w 0x19ec374491191de 0xeba48dc6a50786 0x1d5c3aa491d82c2 0x18d4490c6e5123f) (w 0x1d543ab87429247 0x2496211851c8e87 0x1aea493c51107cd 0x241c3a949298eca)) (q (w 0x1d543ab87229257 0x18dc496c5530eab 0x24c60ee8552925f 0x1c82319c5910c65) (w 0x24d60d48933920e 0x1c8249bc7650ea5 0x1ccc3a949398eca 0x23ac24087809277)))) (q (q (q (w 0x1fa4240876a927b 0x1bd438f86b0927f 0x1cda4a0c3d9043e 0x245435d47378cf2) (w 0x24de49b86ce922b 0x10da4a1c4431201 0x1d5431b494587b6 0x252633e86a6928f)) (q (w 0xaba344c7290d11 0xa0c1d8494b847a 0x69c1588161129b 0x1a7633f869d0d76) (w 0xec235dc9290e81 0xc741d6494f82c2 0x254e16c83c292a3 0x255646385310f8d))) (q (q (w 0x255e35f87470d45 0x256624081eb0aa5 0x217a4adc12309dd 0x69a4aec6510ca6) (w 0xa1c158495f82de 0x1df24b0c7d10faa 0x1eea0ecc1dd03b2 0x22ac3cc853103e2)) (q (w 0x154c2a884fb0a0e 0x18c42f349638392 0x1c843a083c30aa6 0xc8400846318dc6) (w 0x1d7c36349658432 0x259e09881c68d8f 0x13ba4b4c36b0699 0x96a4b5c41b0846))))) (q (q (q (q (w 0x69a4b6c03307f2 0x25c615a896f92ae 0x19e4351891d034d 0x40c0d449738d7e) (w 0xcec191497583ae 0x25de151865a8647 0x19224a1c4bb1285 0x187c30849798a26)) (q (w 0xf0448481a892f7 0x25fe1c4823292fb 0x424c0c11f0389 0x1ca439349839006) (w 0x15444c3c6e9130b 0x1c163a387049313 0x1c1a4c5c3010799 0x1b42383c6c10e52))) (q (q (w 0x24cc2a846778cee 0x201e4038010931b 0x263e42f817902f6 0x423fdc7fb0021) (w 0x1fdc008480b9016 0x26461fe84628fef 0x264e32f82a50795 0x249a4bfc38f12fd)) (q (w 0x261c1e049278a1a 0x1afe33c86be932b 0x196a4cbc6e70566 0x266e2b489998ad6) (w 0x20361f3880d0021 0x18da4cec7650d9d 0x2674371499f9242 0x1b524d1c3511343)))) (q (q (q (w 0x1a941a889a58cf6 0x15a42b58658934f 0x1c463ab87109353 0x26b626a89ab8d42) (w 0x1a824d7c7650e1d 0x26941a949b18cee 0x1fd400849b38d4a 0x19f633e86c2936b)) (q (w 0x22ea361c2e70795 0x26de439884506d6 0x212442284fb10ad 0x26ee4d787209373) (w 0x235a33dc67b0d49 0x1a96424887706d6 0x87c36c87610d55 0x5fc05281c28db3))) (q (q (w 0x68e4d681a2937b 0x1abc188866f0d91 0x22c440182328cdf 0x26fe37783d89007) (w 0x270610b82190759 0x25fe4e0899b12fd 0x19d610f86750d65 0x702359c065059d)) (q (w 0x270e0be89c1822a 0xeb24e2c61f0c8d 0x183a4e3c3c70542 0x272e2b289c98ad6) (w 0x27361d7806b0759 0xacc4e7c9290e41 0x270c00849d18aa2 0xd823fac83d0fea)))))) (q (q (q (q (q (w 0x201a4e9c2150432 0x71a4eac17f02fa 0xf1a4ebc0af0a8a 0x187c30749d985ea) (w 0x1c0e3b2870293b7 0x277e22d89dd8e42 0x187c32149e18aa2 0x279638286a293c7)) (q (w 0x17142fa49e788b6 0x91c2d1858a93d3 0x1b4648686d093d7 0x6a2486c2fb0795) (w 0x195446249ed935a 0x162a4aec95d10ce 0x15ca4f7c2510bae 0x246c0d449f18b22))) (q (q (w 0x1b6636c83749237 0x198c14986b30761 0x1fc63f880108d67 0x3ea4e9c9d30021) (w 0x27ce06f84c90322 0x3ea3ffc7ff0021 0x5a445e49f5867a 0x15ac30649f78f7e)) (q (w 0x255c0d449f98aca 0x85412d49fb8566 0x17cc21285b684b7 0xc4c1d649fd8bea) (w 0x159c2b5864493ff 0x45c18d835c9403 0x108c21485f69407 0x281e33c8744940b)))) (q (q (q (w 0x282641584fb1075 0xe6a505c40108d5 0xe721cdc39f0452 0xf0a1cfc227045a) (w 0x1aec2f14a0d85ae 0x47c0f881c0941f 0x211c11e88c29423 0xa0c18783ac9427)) (q (w 0x15563aa8554942b 0x199a50bc33b075d 0xc3548a198ebe 0xa141448a1b843e) (w 0x275404b877a850b 0x287628386368513 0x12a50fc4c501f5 0x24541e04a218856))) (q (q (w 0x199c00149158562 0x1b3c1a746678cd2 0x24dc31c46698cfe 0xdac3d4467f86a2) (w 0x85412c4a2386d2 0x289624383e684b3 0x18da513c23d0569 0xdb450e4a2986da)) (q (w 0x15562838555143b 0x712515c23d0ae9 0x10942484a2d8156 0x25a2517c5f30bea) (w 0xf0a518c3c31342 0xb6c2f34a3386d6 0x164431c4a358902 0x19e633c86e6946f))))) (q (q (q (q (w 0x1d1251cc4c70a7d 0x185c32e46798cf2 0x283e50782b08e8b 0xd3a51dc4c30c59) (w 0x14b43a24a3d9342 0x290613682ca947f 0x170c521c6170cb5 0x291e1be83c6948b)) (q (w 0x197a2f7c5ef0b99 0x16842f84a498b86 0x1aee35d82b09497 0x197a526c23d0699) (w 0x1d7c3854a4f898e 0x2946083879c8e17 0x1792529c6290cb9 0x17dc4404a5585a2))) (q (q (w 0x20dc16b878494af 0x296e15482d914b3 0x221252cc76f14b1 0x1d5c39a4a5d86da) (w 0x17541fe846c8e6b 0x26462ea899094bf 0x2986017803309e1 0x1192531c4c107cd)) (q (w 0x13ba532c02b0066 0x9e42db49439286 0x13c2533c5f10bea 0x1b441574a6987fe) (w 0x29b611383a094d7 0xc2a537c5010c6d 0xeca185c30d044e 0xcec1cb430d861e)))) (q (q (q (w 0x191c13e85b494e3 0x1aec2f24a738c86 0x1764057846c8d77 0x29de137825a94eb) (w 0x29ee1b08a7986ba 0xf2a3c7c78f0021 0x29f6114822d0612 0xf640018a190ddd)) (q (w 0x29fe2eb855a9433 0xf2a110c2210021 0x9d41ce42bf857e 0x70a540c3cb0792) (w 0x155c3074a838126 0x2a1e18e8360950b 0x156a535ca6b06a5 0x1241f3455b8aca))) (q (q (w 0x26542a740498456 0x265624085528457 0xeba544c7290e91 0x249c4ad4a8b863a) (w 0x2a36263860c92b7 0x190a547c4fd0a9d 0x191a548c5b10a1e 0xf0a549c64304fa)) (q (w 0x1dc254ac34f1342 0x87a54bc82300fe 0xcc42ff866f8cde 0x2a6e32888c69533) (w 0x2a76224844f0185 0x2a7e0d289ab09a5 0x694550c9330a9d 0x2a9608281a49547))))))) (q (q (q (q (q (q (w 0x6a2553c31d0c29 0x18b2554c34f1362 0xefa555c33f0c12 0xc042f94aad933e) (w 0x2ac62cf85f6955f 0x26ec2a94ab38cc6 0x7fc1e44ab589aa 0x2ae62c785f6956f)) (q (w 0xdcc1e1863905a2 0x2af619f83ac9577 0x69c55fc9330aa5 0x2b0e04084771583) (w 0x1644283892d0c71 0x15041fe84f0925b 0x290652082ce958b 0x1942344ac78bb2))) (q (q (w 0x7dc0e2446980da 0x1c9e54487269593 0x6f2544c31d0c1d 0x115a565c09303ee) (w 0x1c52566c55313ba 0x269626a834f134a 0x134a567c9b1069d 0x1a9c38781a50a4e)) (q (w 0x1cac39086ed0eca 0x6a2387c1110d4f 0x17823b2c4d31356 0x26b40d249ab88ea) (w 0x11cc2a949ad8222 0x2b4e17f83cc95a3 0x2b56124838306bd 0x153a56bc52d0cb9)))) (q (q (q (w 0x1bdc1ec470f8e1e 0x153c49c86ce8def 0x24e623785508d9f 0x1c5256cc5eb0c85) (w 0x1d0c2f047158e52 0x1b5e37686d695b7 0x13aa504ca09105d 0x55a56ec4e90062)) (q (w 0x8608d81c50042 0xd4a56fc301078d 0x10242744ae18dae 0x13cc2744ae395ba) (w 0x2b9e23a85e495cb 0xd6c1ae802f04b5 0x2bae08881a495d3 0xf64396875f0ddd))) (q (q (w 0x1bd438f874c8ddf 0x134a576c3d90c3a 0xd6a577c7230e22 0x9bc3244af186fa) (w 0xf62579c5a70b0e 0x167c32146f38de6 0x2bde30f865a95eb 0x16d257cc61f0cb1)) (q (w 0x26ec2a64afb84e6 0x1bd41ec49bb89aa 0x196c30383ac8deb 0x11644ee855095fb) (w 0x148422c4aff8102 0x277e4ef85529603 0x1332581c111069d 0x5dc1d744cd81ee))))) (q (q (q (q (w 0x2c1e13e83c6960b 0x23fa584c52d0a99 0xff427448ff87da 0x2c362cf85f09617) (w 0x116a587c081034d 0xda41e14b1187d2 0xd74017835a9627 0x2044f381a6962b)) (q (w 0x2c5e1c0864693cf 0x156a4fac0e113e9 0x864193455b8436 0x95e10a8256864f) (w 0x1572316c56b0c59 0x864192455d8436 0xa5610b8294864b 0x173212ec21504b9))) (q (q (w 0x159c2d945cd8ad2 0x16d62b385b48b67 0x16da2dcc5670b71 0x86419145b78ace) (w 0x26462a089908647 0x28ea52cc3bb14b1 0x151453a4a3b8ad6 0x29fe10d8a7e94eb)) (q (w 0x25b2555c56b1555 0x15842cd496d842a 0x18762b1861c8b37 0xa2a1f8c3cf07e1) (w 0x15842ce428b841e 0xc4610883108b3b 0x90224fc3d3093d 0x83411f4241841a)))) (q (q (q (w 0xfbe1e783ee847f 0x29a22acc2130ab1 0x15a42f74a698a82 0x2b560908ad48bdf) (w 0xa1254cc5631531 0x19c40014285841e 0x19ce33980028ce3 0xa335c66b0005)) (q (w 0x1aa410f40038cda 0x1aa6355821e8cdb 0x87a355c6ad043d 0x1ac410f46ad8d5e) (w 0xf6637883d8843f 0x1a4234dc7630d35 0x1d1c34346918eae 0x1a4e39486928d0f))) (q (q (w 0x1a52345c6ed0d15 0x1d7c39646958dda 0x1ac63af86f88d5f 0x1aa2335c7610cd5) (w 0x1d841ec46a98ec2 0x1bb63a886fc87b3 0x1aaa001c7510005 0x1d4437946ab8ea2)) (q (w 0x1bce39f872e8de3 0x1a12356c73f0d59 0x1c7c37f46858e3e 0x19c638f86708df3) (w 0x1a0a37ac71f0de9 0x1b8434c46838dc2 0x1b3637086cc8d33 0x42339c6e10ce5)))))) (q (q (q (q (q (w 0x8940084215842a 0x86e10d8010844b 0x4210bc2170021 0x88c00842198432) (w 0x1b863e780108447 0x4237ec8110021 0x206400846ff903a 0x1ca63d780108e3f)) (q (w 0x42396c8210021 0x1db4008472f902a 0x2600482328023 0x8ca006c00d0465) (w 0xf542ac400f801e 0x15942ae42338abe 0x15662b28a7e87ab 0x17ba2aec4bf1555))) (q (q (w 0x84454c455f8896 0x1cfe0ed8ac28bdf 0x1d1e27f84f70de9 0x1d4600680090431) (w 0x4e23abc44d0be9 0x1ac14a475f8052 0x1c0748a7a8ec3 0x1db607683ae8ec7)) (q (w 0xd3a365c6710d95 0x5a457547af8dae 0x20462e28a668f9f 0x185240ac4bd1519) (w 0x69a40cc60f097e 0x173c332481d93ca 0x118c03484369043 0x42c339406988d6)))) (q (q (q (w 0x2bd24f2c1a9021e 0x281c2f246218c42 0x29fe07484a494cf 0xa52546c0ef0949) (w 0x248431c4a9980ce 0x17c4168858f0786 0x243f849218bea 0xe82555c00d001e)) (q (w 0x2b0e543835d0496 0x11e440ec81d08b1 0xc3c5424b198102 0x2c6e0e98b18950b) (w 0x13c258ec105153d 0x170c52a4b1f8946 0x2c8608384d294ab 0x1d92591c02b0429))) (q (q (w 0x2c96280810503a6 0x1d4c593c7450c6d 0x166a595c9af1653 0x71239dc6a90e76) (w 0x2040d14b2d812e 0x92c02541a387da 0xdf4184424b82b6 0x1d8e0778762965f)) (q (w 0x2aaa598c02d09e1 0x14b432f48339066 0x150c08f84ea9557 0x14ec29e83e69667) (w 0x20d259bc65f166b 0x12842664b398ca2 0x7b41df44cd8c4a 0x13a407484a69677))))) (q (q (q (q (w 0x16842c24b3d89de 0x17ca59fc3f90b9e 0x17da5a0c5f5084a 0x17141f34b43860a) (w 0x2d1e18a835c968b 0x2d2631284a10c19 0x183a5a5c12509dd 0x2d3e18a8b4d8c4e)) (q (w 0x115c02b801b0ce5 0x35c24f401b88b6 0x1c3202bc4d109aa 0x135406b849f0036) (w 0x1c7429c401b89a2 0x261c2a740d78de2 0x25fc55b4539877e 0x163420f85868de3))) (q (q (w 0x251e4a3854c8e3b 0x2862577caef0a9d 0x2ce44164b51810e 0x2d4e20184ee9673) (w 0xd3a5aac98d0349 0x2d6636b8b57861e 0x2d6e31383190c1d 0xd725aec17b0761)) (q (w 0x98433a4b5f81d6 0x2d8e1f684d096c3 0x1d825b2c0ef0ed9 0x2da61d78b678542) (w 0x2dae1ee841b1679 0x1d3a5b6c31d06b5 0x4bc5a94b6f8cea 0x2dce1c083c696e3)))) (q (q (q (w 0x161c2c2803304ad 0xd7c19d832696eb 0x4b412a8b7786c2 0x127408584d696f3) (w 0x2dee2d583e68217 0xf9a5a8c47116a1 0x16125bec50f0a16 0x4cc5a94b7f8b4a)) (q (w 0x145c28a83e69703 0x2e161c983cc9707 0x240626084491201 0x19725c3c3930c91) (w 0x3ac1924b898c56 0x2e361d68b8b8762 0x13b25c7c31b06c1 0x191c1af84bf0afa))) (q (q (w 0x2e461c381250c92 0x197a5c9c313075d 0x137c2c24b958b96 0x2e664c38552972f) (w 0xf9a5cdc1030349 0xc643084b9d8892 0x1bbc1194b9f8c46 0x2e8603a80be8ddf)) (q (w 0x2be25d1c5c70cb5 0x183a5d2c3e70b8a 0x2ba2546c60d151a 0x9e42da4ae9863a) (w 0x2c8627e8b20974f 0x1992529ca5307cd 0x195c3214ba98baa 0x69c0b289e49757)))))))) (q (q (q (q (q (q (q (w 0x2eb639385e493cb 0x19925d7c7550a9d 0xf6437d4bb18ba2 0x2ed61ee853e9767) (w 0x8e62ca82390ae1 0xf222cac1110351 0x11bc2a64bb78702 0x2eee2c7858a9773)) (q (w 0xf241e582f912fd 0x2efe1b1834c977b 0x2f06251812b09d5 0x167c4c884470be1) (w 0x28925e1c4830ba2 0xf8428c44838906 0xfcc0344a2587b6 0x2f1e0fa83ca978b))) (q (q (w 0xeca557c5a3155d 0x1c9c2a94bc98642 0x13ec2a945e18bc2 0x2f3625d84a69797) (w 0x2b125e7c5410cc9 0x197a5e8c0ed01ca 0xe543244bd38b8a 0xfd45bf4bd58b4e)) (q (w 0x9b412b4b7f8baa 0x2f6614c867497af 0x173256bc61f15ad 0xcdc31a4bdb87c2) (w 0x2f7e4958a1c97bb 0x26545f0c7270bcd 0x12642694be38902 0x2efe36b8bbe97cb)))) (q (q (q (w 0x1d925f3c965075d 0x70224cc1050932 0x18ac3234765824e 0x2fae0818aa897d3) (w 0x196a5f6c6270cb9 0x2eb44ca4bef854a 0x4740e24bad8902 0x2fce2c785e697e3)) (q (w 0x2fd601780e90429 0x2fde16682530ab5 0x21425fcc3ff09dd 0x5cc4da4bfb8ca2) (w 0x2ffe0f3884897fb 0x1542600c37310ad 0xfa44f04c038e56 0x1c0c58884ee93c3))) (q (q (w 0x301603582169623 0x21225fec17517f9 0x140c4a04c0783ca 0xb4c16a866c9813) (w 0x5ac0b686709817 0x27a624589e8981b 0x303e16982d5043d 0x2134007800d1369)) (q (w 0x304e23b87709823 0xaf601582bd17ad 0x18325ebc0091821 0xb32608c4c30976) (w 0xbac1654c158132 0x306625d84a4982f 0x2b1e563825d059d 0x161a4f6c10513d9))))) (q (q (q (q (w 0x12ec53f4c1b848e 0x110e22184368977 0x11625b7cb6f0c39 0x21345eb4c1d93ba) (w 0x1f4c0eb884897af 0xbfc1c783cc983f 0x308e1c483c89843 0x20f2612c2f90795)) (q (w 0xeba41ec8470caa 0x24ec2b94c278642 0x37c0cf493b8c72 0xa9432f4c298336) (w 0xc64311860e9857 0x30be12382c8985b 0x30c61d880eb0759 0x30ce1c4838f17ad))) (q (q (w 0x187261ac169034d 0x1eba61bc3310e9a 0x7943d547af81fa 0x30ee11a82b29873) (w 0x170c2f24c3d8cfa 0x13a45fa84ee987f 0x39c01482189883 0x89c17589fc9887)) (q (w 0x268e4d183c293fb 0x8625e6cbcd09dd 0x110c2354c4581ce 0x11aa623ca750887) (w 0x29a453a846b9286 0x1074204494387fe 0x286a534c4f109d6 0x8541674a758532)))) (q (q (q (w 0x4bc4a14c49842e 0x268a4a1c5d9015e 0x9cc12b49a386d2 0x282a625c5850b1a) (w 0x4a40e04a0b8baa 0x3136214858a8253 0xd4a627c3fd0b19 0xc9c1ae4c518cee)) (q (w 0x2ddc12d822904de 0x3156226853e98a7 0xc3262bc65d0cb6 0x267415783530506) (w 0x28044734c599252 0x317633e82ae98b7 0x2b12589c2d91625 0x11ae1fe8a5f08d6))) (q (q (w 0x13ba52fc2fb078d 0xd3262fc429083e 0x2dda630c6e3133a 0x1632629cc530056) (w 0x2f12631c02b005a 0x4e25e2c3db12d6 0x18ca09cc0050016 0x8f44674c658c2e)) (q (w 0x31a62cf858698cf 0x201a55cc46f1571 0x282a635c1150236 0xfd46264c6d8156) (w 0x1ad412043f58baa 0x187c54442418cd6 0x283e16c8a0e989b 0x31be04180910ed5)))))) (q (q (q (q (q (w 0x31bc3ec807f0eed 0x31c61f6845a98df 0x21222f0c4750bc1 0x30742a94c6798ce) (w 0x4442694c1d88ea 0x1f5c0ed877498e7 0x293459c4c7590ee 0x31de0888aa8949b)) (q (w 0x1f5a63cc47508b1 0x1bfa63dc8710122 0x31f6471800d0012 0x22555c5c31555) (w 0x1d4263fc2ed05ce 0x1fda640c2ed05ce 0x1fde431800d0012 0x320e08d80a90389))) (q (q (w 0xb2c16385d704b9 0x85c10a82c8990b 0x2c8a643c00d0012 0x2c8e16582c900ca) (w 0x1fda588cb110e41 0x151451647f7801e 0x2c8e6188b22945b 0xec2643c00f190d)) (q (w 0x32261468b239646 0x1b82645c4bd094d 0x3c3f18009001a 0x131c3164c8d8fc6) (w 0x1fea647c65f0cb6 0x21ec004800d001e 0x93c09083609923 0x325605487fa9927)))) (q (q (q (w 0x325264bc5d30591 0x2a410b4c958146 0x325c2e982cd051e 0x54c0e2428f85d6) (w 0x2ebe5d78636992f 0x32660be817f0ff5 0x101a64dc4010069 0xfb44394c9d8e3a)) (q (w 0x187c1924c9f90fa 0x2cb60fb8b2c9943 0x12924eec9dd0aa5 0x32963088ca3897a) (w 0x18b2653c5430cba 0x174c2e64a4f949e 0x197432d8295089a 0x174c14a4ca992ee))) (q (q (w 0x131c32f82a30b9a 0xd82655cca907c2 0x14fc32c4cad81d6 0x15ac1f183e50ad2) (w 0x171c2e989fc87c7 0x32be14683b093fb 0x2292658c33b0759 0x202a659c4770902)) (q (w 0x32d6430817f02fa 0xcc0158c971881 0x5f41d5821706c2 0x325e08e854300d6) (w 0x32de3e585070f15 0x32e646585070f35 0x199265dcc5f0b6d 0x12044964cbd8bae))))) (q (q (q (q (w 0x33062e78a04997f 0x116265fc1eb197d 0x5f40944cc3886a 0x28c00841298a86) (w 0x2f32662c0a9013a 0x71a5e6ca610066 0x93c1b04cc78152 0xe2c1c88008849f)) (q (w 0x24c04b89d29993 0x2c40e34ccb8262 0xa441d84ccd988a 0x3346151865e999f) (w 0x5fc0e180670761 0x33562e7855a99a7 0x310e0e18c43075d 0x310a66bc2a315ed))) (q (q (w 0x287c0aa4c4399a6 0x46c01f8a1f82ba 0x196c22685cc99b3 0x33761a08cdb8cba) (w 0x337e0be81150379 0x338661380ed0c21 0x4d2671ccdd0791 0x3052672c4eb15ba)) (q (w 0x10d43f34ce7848a 0x10942f5848e99d3 0xbc16645eb8896 0x31143318ceb8052) (w 0x2e72676c35f06b6 0x10a457d4b9d898e 0xea57dc6450c8e 0xeba00bc419002e)))) (q (q (q (w 0x33be19f8abd00d6 0x198c15182a50591 0x33ce23a855099e3 0x55a67ac5910bc5) (w 0x29242f24cf7808e 0x154c3928a071493 0x1fac32687dc99f3 0x292e2e78a4a99f7)) (q (w 0x197a67ec4490a7d 0x17ca5cec65b173a 0x1f9a67fc59f0b9e 0x340e3ee8d018ca2) (w 0x1f563ea86550fb9 0x17d42fc85cf0b6d 0x3416315865a8b6f 0x1f72683c64b0fd5))) (q (q (w 0x12341f34d09886a 0x9f421485b89a17 0x1c1c15946418c82 0x34361ed85b88e0f) (w 0x1196232866308cd 0x13cc27d86490fd9 0x343e2e885f688cf 0x30c100806300f5)) (q (w 0x34461ed8421018e 0x1e42689c38106b5 0x16e268ac8570a02 0xe043244425884a) (w 0x13ec280879c9a2f 0x1ea427e88d69a33 0x141c3cc4d199a32 0xdf41e64d1b915a))))))) (q (q (q (q (q (q (w 0x49c6568764879b 0x346468d88ba995b 0x1e5c27e88969a33 0x347619f835a9a37) (w 0xb2268fc2e7078d 0x48c0ae4d2180ce 0x34841664d23807e 0x18422880789a43)) (q (w 0x34960cc819f0cbe 0x1f4463789610fcd 0xc0417d8c8c8fa3 0x9e413982cc92c3) (w 0x5fc0be89d29a4f 0x240a694c13112ce 0x2e6a481c3db086e 0x3c3974b9b8396))) (q (q (w 0xe2c46d8cc9001a 0x19344794cc98722 0x34b61f68ab49a57 0xebc1d882931889) (w 0x34be1c983c8988b 0x7643b581ef0fbd 0x34c62968a4883b3 0x34ce17c82ff17ad)) (q (w 0x26d2560c4751581 0x146a69ac1150236 0x157a1f0c3db07c2 0x137425d455f854a) (w 0x13760768c8a8977 0x259a586c5cf1619 0xdfc61949678a86 0x7660ec8c749867)))) (q (q (q (w 0x308263ac1ff1845 0x15146364c8b8406 0x5e132801698db 0x34ba557c5cf155d) (w 0x47469a4d2f83fe 0x2c2e2a08b0a9a6b 0x1d424f5c5cf13d5 0x17fc61b4751801e)) (q (w 0x30be2eb8c2e8bff 0x27f2596c11b1659 0x175462749fd845e 0x93e099824e986f) (w 0x2daa266c50d0999 0x15044a1450d8846 0x2dae0038b789287 0x2f12563c5d9158d))) (q (q (w 0x15042354b798a82 0x2f161168ce288d7 0x336257dca0115f5 0x142c5c84c4f8452) (w 0x2fde2ac8bf69723 0x4ea623c545188d 0x133209bc137000e 0xc84670413b8a76)) (q (w 0x11ae2ea846a899b 0x34a229dc007189d 0x2bc6234c4f8a86 0x336615185cc988f) (w 0xfb423b808308b5 0x338e1cf83c699c3 0x1fda694c06d086d 0xa459847f790c6))))) (q (q (q (q (w 0x17cc225849090c7 0x12044244b318bee 0xf1a69bc1fb0ee2 0x11dc3dc4d3986ee) (w 0xddc4194d3b8ed2 0x15a42f9483386fa 0x187c3224d3d8ace 0x350630f8afa9a7f)) (q (w 0xd8257dc25115f5 0xd7a6a1c127063e 0x7843da4d4595f6 0x161c38e85b89a8f) (w 0x49c5af87648e3b 0x2d7e40a8a8c8ecb 0x226a6a4c1f50791 0x31226a5c77d08f2))) (q (q (w 0x31fc0068c49801e 0x1cb263fc2e705da 0x239c004800d001e 0x327664e858c91cf) (w 0x235445e8be51159 0x353e30b892e9a9b 0x6026a8c4bf09d5 0x114403d4d5381ca)) (q (w 0x35563b083ae80f7 0x291a4ffc22d13fe 0x4941ae4d578602 0x17d43128cfc9ab3) (w 0x290e521892e99fb 0xeb45b282910301 0x356e18e8611075e 0x2e8a6aec5c70cbd)))) (q (q (q (w 0xeb26afc5c7149e 0x9b45b64d618546 0x3c10d4ae995d2 0x358e2b28009001a) (w 0x8526b2c3130ea1 0x1ab436e4d67801e 0x35a617683c68dbb 0x30c41d8806d0301)) (q (w 0x35ae68a884480db 0x11926b6c5910c69 0x58c3394d6f8b06 0xbdc1654d7182ca) (w 0xbe417f8d649ae7 0x35de3aa86329aeb 0xc745b6802f06b9 0x35ee1a0860e9af3))) (q (q (w 0x197266ec22d19b9 0x298a6bec55d09ba 0x35fe27584f1083a 0xf6c1a08cd90cb5) (w 0x360613e85b9073a 0x336c6478bdb0c59 0x1564201858a97b7 0xa41af4d838ab6)) (q (w 0xfdc2324d858056 0x2f6c1528c8e87ef 0x362616d876a9b0f 0xd6a6c5c12b06b9) (w 0xfb43ec4d8d84a2 0x6e1f6801a9b1f 0xdb428081070cfd 0xa8c2eb82948cff)))))) (q (q (q (q (q (w 0x364e1cb86469b23 0x1e7c006800f0f1d 0x25023cfc79f0012 0xa7c135841909ea) (w 0xf0c49885510882 0x1c8405b80b90782 0x1a8c48386870dc6 0x34004872e853f)) (q (w 0xd7a20cc8db001e 0x30c2220c3830486 0x2410b4d95851a 0x150444c4d97801e) (w 0x3400487fe9b33 0x210a6cdc89f001e 0x1ef26cec8a1047a 0x59e0d3895f02ce))) (q (q (w 0x19126cfc64b10d5 0x36861e3865b0bda 0x10626d1c59f16e9 0x36960078c7d0c96) (w 0x36842b5861f0c56 0x2b7e1e382fb15be 0x3686329864f11e5 0x367e6d08d9f10cd)) (q (w 0x368644d84351179 0x85c1d686530fed 0x1d4400780090832 0xe2c2b485c7001a) (w 0x33226d3cadf0722 0x8644ed8c7d0c96 0x2b7c1c583911ac6 0x33244cc80089993)))) (q (q (q (w 0x369c56f83910716 0x33244cc800c9993 0x2b7c1c583911b4e 0x33244cc800e9993) (w 0x2b7c1c8838b1b4e 0x17cc31e8ba29333 0x369c4cc82fb15be 0x33242e98b389993)) (q (w 0x1e645f588449993 0x1e4427e84989b53 0x31dc42384999092 0x36ac63b88549b57) (w 0x340c286830f1b52 0x7d424883af18de 0xd8c29f8201031a 0x332457b83930702))) (q (q (w 0x198c48681c90c52 0x17e422485f30ba2 0xbec56f865b0c7a 0x229a286cda71332) (w 0x1e1c14382b50106 0x219a143c8f310d6 0x1afc143864f0c96 0xa1e11e83510da6)) (q (w 0xa1c432864f11d9 0x11240fa853e850f 0x193e17d83cb0bf2 0x215442384991089) (w 0x44408187988933 0x2cf424c828710cb 0x2bdc2488c6f0836 0x14fa143c1c90892))))) (q (q (q (q (w 0x193c68182870402 0x173c2e884490796 0x18a42f985f90cc6 0xd8c32d863d0c7e) (w 0xbec56f83930702 0x14346648da71332 0x201a143cda70cbe 0x24394880b0a62)) (q (w 0x202a24cc00d001e 0x1436006800f0012 0x18f60f281e10ecd 0x67c0cc806100f1) (w 0x1e44082884480f3 0x40c3d0464f90ca 0x330c4214865847a 0x75c3be486790a2))) (q (q (w 0x3400841d383a6 0x1436466850c90d7 0x31f2466c9cf0561 0x8f44774999801e) (w 0x122468749cf90ae 0x33cc0488934967b 0x330e088835098fb 0xacc157805514e9)) (q (w 0x29d60fd83ca80ab 0x25a42b886171509 0x247c33b87350c6a 0xda40ea83be950b) (w 0x46409182169993 0x33bc48c82149b4f 0xd041ad835d005e 0x195445e4cef867e)))) (q (q (q (w 0xb5c03f891a9b53 0x1b36366874e9b57 0x36b62b585670c85 0x1dbe52d876f1101) (w 0x3140608277060d 0x296e17983ca860f 0x36be1d683550591 0x366a6d8c29112a1)) (q (w 0x18426d9c38d072a 0x28f45894db5863a 0x39c2754a3d86d2 0x36de2ac82949627) (w 0x29b26b9c09d1ae5 0x19544554a6d845a 0x36ee12f89409b73 0x3126dec25119e1))) (q (q (w 0xb326dfc2a7054a 0x46c0de4dc1848a 0x11ec3774dc38152 0x70c0ba89828ddf) (w 0x310e62181c09b8b 0x19344554dc782ee 0x2b462828ad09b93 0x32724e0c1731381)) (q (w 0x5d45414c6398c6 0x32762cf86449507 0x372e08a81730379 0x206630a88190949) (w 0xb326e6c26d04b9 0x174c3324dcf80fa 0x374e0ff83ca9ba3 0x31d417682e71005))))))))) (q (q (q (q (q (q (q (q (w 0x106c2034dd59ba6 0x375e0868666880f 0x12345c1862107cd 0xf0a310cab30916) (w 0x2d0459a4dd99312 0x15426edc5c70cbe 0x281c4c285e51556 0x17da555c6e70dd2)) (q (w 0x2172213c42d084e 0x140c37b4db99b72 0x377e0f388ac9bbb 0x2d026f0c61f0cb9) (w 0x2eae2d58a051756 0x16726f1c3410cb9 0x103e2b88575081e 0x6a22cec58f1679))) (q (q (w 0xc1459e4de58692 0x375e0848dd69bcf 0x1cc439e8233081d 0x14142a6440f8cea) (w 0x22c04286708e63 0x37a632787da8ce3 0x14226f5c9570561 0x2dea284c3d90e32)) (q (w 0x17262fa85f70b92 0x172438cc48b1a15 0x30ee61d835e96f7 0x25f437180fd1252) (w 0x1d40624d0b8782 0x37be1a0865a9bdb 0x18441ae84bd14fd 0x33b253fc3150c4e)))) (q (q (q (w 0x2d045ce4ced9a42 0x34fc2148ba69be3 0x10a459a4ba7938a 0x37ce4e28d3f1bc2) (w 0x1872525c48d1495 0x12ce31a86390966 0x37d62d0848d0bed 0x178c29685c315f1)) (q (w 0x34fc279858f0456 0x18ac66d422b938a 0x292e5258b3695f3 0xd7a59bc09112bd) (w 0x37de0d4823501fa 0x56a365c6cb0621 0xb5c5194df9804a 0x19f44a682b09467))) (q (q (w 0x24d42a94dfb8e56 0xa0c11a82ac9bfb 0x58407e83b106be 0x19f44a481a70352) (w 0x2d761498b5c855b 0xd826ffc2a10761 0x3c004800d042a 0x11dc4544e019aca)) (q (w 0x380e2a7855109f6 0x2bac2a78187077d 0x267433d89850dc6 0x1a5c0b84e058daa) (w 0x255c15a46978006 0xa8c1d849578352 0x382605682cc9c0f 0x1c32705c07f13f5))))) (q (q (q (q (w 0x36c24f81710d32 0xf3c1e984d682e3 0xaac1668b3887a7 0x127e168807d046a) (w 0x1a6610880d90d95 0x1652365c07f0ef5 0x11f437b470d9bd6 0xf0a706c4f909ea)) (q (w 0x2baa16fc36705be 0xee2567c111159e 0x2ecc1f746dd8dba 0x383e28f8a9e9767) (w 0x384616b807f0e19 0x28aa709c07f12f9 0x13cc5774a2b87da 0x188c5cf8647092a))) (q (q (w 0x38561778dc095df 0xad270bcaa10b29 0x32bc4124e1980b2 0xe5463b8c9100fe) (w 0x209641f8363071a 0x384a70dc0ad059d 0x4844054e1385ae 0x280c1d7835d02f6)) (q (w 0x1b2c27d8e169c3b 0x2a843e74e179196 0x387e47c87c709f6 0x1f3c2ca807f0ed1) (w 0x153c4998c349c43 0x26e43d88a97108e 0x388e27d87889373 0x2f2a701ce030a9e)))) (q (q (q (w 0x1e1269dc7cb1a76 0x3896659877708ea 0x2a8a713cdff078d 0x13ec47c4e2982d2) (w 0x38ae2a8854f0902 0x2862716c49f0b29 0x13ec4654e2f88fa 0x6341d74e318a9e)) (q (w 0x1304214851a9c67 0x17da71ac6470c8a 0x38de24485ad0606 0x38e614682e90595) (w 0x1e4271dc98712c5 0x1e52600ca231802 0x1a5a511ca2314ba 0x41c3c64a5d900a))) (q (q (w 0x1a5a71ec4cf0c9e 0x2440d440db81b6 0x365a720c1051c7f 0x37841924d97801a) (w 0x390e0bc818d1712 0x1dec36582d70e19 0x1c3659c87dd108e 0x39164bb861f11e5)) (q (w 0x1e1c11e8a591c15 0x271447685ad10aa 0x1d441ca8bd50c92 0x2ce432686511c8a) (w 0x18ac1c6864691db 0x214c56787e89c17 0x154439586eb12a6 0x2e8c15280c308de)))))) (q (q (q (q (q (w 0x14b41b181510ea2 0x2bdc04a80611526 0x60430f8de1138a 0x390c4cd83250412) (w 0x15140e4816101d6 0x2152030ce0b061e 0x4445fd4e478c9a 0x23b670588ed1c93)) (q (w 0xa8c725c00b0529 0x39366f0865f064a 0xa0c38688ed1a01 0x7240fe899b0762) (w 0x192c464470d89e6 0x25dc30f8e4f918a 0x27d4073815a9ca3 0x2a4c4e28629064a))) (q (q (w 0x394e7058045072a 0x391632686511c89 0xec43a88e559ca2 0x19344414e579336) (w 0x1dd441289c51cb3 0x390c38687d710ea 0xc3c2a281c903fa 0xd8c567470d89e6)) (q (w 0xc943eb883f138a 0x395c0b080eb00c2 0x72438682091ca6 0x382c18785451672) (w 0x2fec423470d89e6 0x395e30f8c56904b 0x1f7472dc64d0fd6 0x11941f48825135a)))) (q (q (q (w 0x145404a8b83090a 0x6044cd820900da 0xeac0758e4300c2 0x1862a281c902c2) (w 0x31cc2a784ab01ad 0x1c44390847f08fa 0xccc3508907053e 0xb5c709859518ee)) (q (w 0x222c3bd86cb0222 0x1b642388bf100a 0x2561d8899b11d9 0x2e22476cb351c99) (w 0x23b628b88ed166a 0x266c1d8806d012a 0x2ce40e4818303fa 0x394c3a8406d861e))) (q (q (w 0x392c19240959c16 0x2e2462a8d049c97 0x145472b8d059c96 0x23041d88e51012a) (w 0x266c72280949c97 0x395c7228d049ca3 0x34161d88e510a2a 0x156a04acdad0129)) (q (w 0x39765468e538b4e 0x1b41048d051c95 0x151459c870d00c2 0x16c4722875080db) (w 0x1bac50683630c92 0x14b459a854f0e56 0xec459c8e0b1c9a 0x7f41d8876b11da))))) (q (q (q (q (w 0x15143ee87e30392 0x1fae32687ea8b63 0xec472885151cb5 0x1b42d882090fba) (w 0x1c342a28b3900c2 0x153c56b888280c3 0x241c388872117ca 0x1dd403f85950d42)) (q (w 0x1b608881c903fa 0x16c63e785311541 0x20fc43a806d0f6a 0x1c3403081c90fae) (w 0x3842030c5451672 0x390c1d8877d0506 0x1b642481c903fa 0x2714386c64d11a9))) (q (q (w 0x145472b8d4c91db 0xd8c38888ed09e6 0x27dc3e78acf0d42 0x2124088806d0f7e) (w 0x1843ef8877117a 0x2ce42a081c9061e 0xa8c14a40618a8a 0x2734476c65f00db)) (q (w 0x2b5e7198aa1875a 0x2f96022839502b5 0x37c5f28e551b2d 0xeb44e6818101ca) (w 0x36b47058545075e 0x340c04d0589e6 0x19444794d4d801e 0x3ec0ad4e118c9a)))) (q (q (q (w 0x396e7228d969ca3 0x27341d68e550529 0x397e38688bc9cab 0x3842030c0611ca9) (w 0x273410b4e55863a 0x393a730cb15075a 0x38447274e63863a 0x395672a8e629ccb)) (q (w 0xe1c5018e6100c2 0x2f4c1f3406180c2 0x192431485ab166a 0x9b45ba4bd38c8e) (w 0x398e32688b89cc3 0x399e4e285151cad 0x1504455864d1172 0x178e33c85e29cd3))) (q (q (w 0x19e645586511169 0x19ac3474e6b8a82 0x18473541138226 0x38140fe87bc80c3) (w 0x44463b834f0d96 0x211c43a84fb06d6 0x1a3e0e487dd1196 0x2b3c1a785230d9d)) (q (w 0x1b3e08884fb06d6 0x1b7435f82990561 0xd9c1b286a31cd7 0x1fc7098c770b2a) (w 0x239440f878905ae 0x2144736c1110d9e 0x2ce41d181c90ca2 0x2eca737c183061e))))))) (q (q (q (q (q (q (w 0x8f424b847d08fe 0x134c26a85530476 0x19dc388872106a6 0x4442ca86a1120e) (w 0x1dd441f84fb00fe 0x39bc43c886f110a 0xc3c59c84530392 0x18dc51f854e892f)) (q (w 0x1ba448f8985147f 0xdac5198bb38dca 0x1f4c3f6876b09f6 0x7240fe84970fae) (w 0x2ce4030830f0d1e 0x1b3c47a44978a8a 0x87a367c30f0ca2 0xf041b8836f076e))) (q (q (w 0xbf418187509cdf 0x1b3e3678bfa9ce3 0x20fc739c4fb0b61 0x1b3c73ac8850f6a) (w 0xb442ce87e88d9f 0x247c1e189530c72 0x153c39587230dd6 0x1eac27d836b0a62)) (q (w 0x1b3c3eb87d30fda 0x72434784970412 0xc3c03085451672 0xab41b18a0c892f) (w 0x23ea347c2d70dd6 0x396443a46cf8c9a 0x125e72a849691f7 0x1dec46384fb1759)))) (q (q (q (w 0x1b273bc5c31196 0x2482036c3ad139a 0x14c470f4e798912 0x39e270fc7c710a6) (w 0x387c3f44e798cc6 0x252471683c29cf7 0x2eea716c6630dd6 0x1d7426a863907d2)) (q (w 0x8f44618e2d0e2e 0xdac7028cc3046a 0x21d43de811109f6 0x198c3ee88cb108e) (w 0x381632888f49777 0x16c473ec6510f89 0x39ea73fcbfb09f6 0x254c31c82d10b3a))) (q (q (w 0x1c8c375891f0786 0xdac298854f0e56 0x13ec73f87d30f56 0x167659c85451c0a) (w 0x2eec2ce8e750fad 0x2ce40e48ad70412 0x39d624b80610a8a 0x263c1518ad51b2d)) (q (w 0xebc1d68e4f0c4e 0xe8c719865f0cba 0x27344034ad59182 0x380273dca03162a) (w 0x52473fc38306f2 0x3a064608d611cf6 0x1b8c1418929055d 0x8d416c8953075a))))) (q (q (q (q (w 0x52473c8361118e 0x8247408e7b06c6 0x232c43a84fb15aa 0x1842a28b390392) (w 0x196a56ace75092e 0x39fc1ae4e7999de 0x38a62988e289cf7 0x1ca273fc4fb1cfa)) (q (w 0x1b82740ce29139a 0x48408b8e81139a 0x15a46b08e7b01fa 0x2eba740c4fb0a8a) (w 0x196c32f86170a5a 0x3f41ae83631d07 0x340473fc4fb1cfe 0x15140e48e051d02))) (q (q (w 0x125c73a8ad515ae 0x1944468406180c2 0x1c3618e870c892f 0xa8c1c183790a19) (w 0x38cc1d68e1d0cbe 0x125c45e470d8e1a 0x38ba030c06115ab 0x15440b685030a0a)) (q (w 0x241c4c281a70a9e 0x1b8c374810d0212 0x2b5e03f8a331b56 0x1862a080610cf1) (w 0xeba70ec9730569 0xa8c5c54e2f9c9a 0xa546184b8b845a 0x336c31583250016)))) (q (q (q (w 0x35541d64e4d9716 0x192c47189989aab 0x11d467c49998832 0x1842a34e7585b2) (w 0x3972743c4cf1d0b 0xe545498d3f0a2a 0x15a430f83190ea2 0x2e0c70583249cbb)) (q (w 0x393414a85c50016 0xc9670385690762 0x23de47b864d118d 0xc92726c64d114d) (w 0xc962678e071cba 0x228a744caf71cc9 0x21fa745c8990ca2 0x3a3e43a8e8d8ca2))) (q (q (w 0x14b414188cd0aa1 0x1caa466c65f0762 0xc947444c5d98ba 0x1e1e3268786864b) (w 0x3a1c0d88325075d 0x18a46f885c8864b 0x381c1d88ba30542 0x14c469d45c98cc6)) (q (w 0x2e645194d3b9c06 0x211c3bd84fb08ee 0x28cc4284b999196 0x1bac32888f50f06) (w 0x3a2c5cc8d3b0e56 0x7dc56a8e8f1672 0x1840e4854703e2 0x1a8a192c325099e)))))) (q (q (q (q (q (w 0x2aac4a94a6794ce 0x2b9a5ccc2d908ea 0x8541ad4ae785b2 0x37c6004800d1a77) (w 0x38943b78c5d0aa5 0x192427985171662 0x2ce4331826d04e6 0x154228bc235070e)) (q (w 0x1724712876f18ba 0x3594703865f0a5a 0x2ce41d882830a2e 0x397c11a83871402) (w 0x7dc1ae835f063a 0xe1c74381b10366 0x145e19280610392 0x2cc41ee8a051ca1))) (q (q (w 0x9c4136827317b6 0x266c6478e070ea2 0xc4c18e8a030cc6 0x323a138c35f06ba) (w 0xebc3a8831d1c0e 0xe0c1bc85c99336 0x6cc0fb82711663 0x1842a381f10362)) (q (w 0x9c628b8325099e 0xc9637f864b0e5d 0x145e573872719e5 0x1bfe06f84cb01f5) (w 0x317623a8be119e5 0x132c4fa4e0385b2 0x17d422484909ca3 0x11dc4c44e879682)))) (q (q (q (w 0x3a4603281809313 0x3a4e3e38169118d 0x261e679898712a5 0x2ce4712876f1bb1) (w 0x28346f282b29bb3 0xb5c375867d1292 0x2b5e1b58ad69bcb 0x30261da84711811)) (q (w 0x22ac2988dfb0aa1 0x151c0f881b10f76 0x1de423b808305ae 0x1840e48873112e) (w 0x300a6fdcb3904e2 0x1e0a601c4771bca 0x3a5e3bd8e958ca2 0x98c36e4c039806))) (q (q (w 0xacc74cc3330532 0x19f450683c10562 0xb5c2a8872b0dd6 0x212c3f9877108ee) (w 0x3a766018b389d37 0xd9474fc2990db9 0x283416f83c10562 0x154439586eb0cfa)) (q (w 0x1f843b5847705ae 0xe8c74d8e9d0f9a 0x21fa16fcb3918de 0x1c0c22c8e9d886a) (w 0x1dd423b85510e42 0x2ce463782df10ea 0x38be71783b085bf 0x197c7178e4300d9))))) (q (q (q (q (w 0x60c74582df0a5a 0x144c2a18e0b0412 0x1b603081c91bf6 0x241c16fc523034d) (w 0x1ddc56b8a330dc6 0x22a444387fd113a 0x36643ec884310e2 0x300c74d4dfb98de)) (q (w 0x1162717c1830746 0x252438181a70a52 0x11dc2a8872b0e42 0x2ce471788750eea) (w 0x1dac4c48a329c5f 0x38bc3eb87d30fda 0x2ce42a38dfb18de 0x38be45f80d69313))) (q (q (w 0x10ec258840d0a42 0x116422d855307a2 0x11dc6f287090e56 0x1c2443344b19d2e) (w 0xdc41b78e9e9c87 0x19f450683c10562 0xb5c721836f8dd6 0x1dc4423885708ee)) (q (w 0x12c6258884b0fe6 0xb7a580c7091601 0x1dd423b8b011292 0x2c0216fc4b110ea) (w 0x1dac51984770dd6 0x1f5c3e987ed0fba 0x151c6fd898905be 0x7241048c6f0306)))) (q (q (q (w 0x28ca16fcb390746 0x1de445d84771c76 0x150c4398897108a 0x1840e4806d05be) (w 0x2342036cb3904e2 0x1b456a42df9b42 0x12c634e86e280db 0x4341a4867d00a9)) (q (w 0x154463e872b0212 0x170c533434988ea 0x14b40c3865f034e 0xd941b383c10692) (w 0x11d40488b991556 0x2e2c6b0418785b2 0x1a767268d988693 0x13b45d1857914e5))) (q (q (w 0x37841ee88150942 0x187c32183e31cae 0x1a744e281491b66 0x2f9234ec51303fa) (w 0x6046cb811901be 0x2544e683ad075e 0x197a06fc5131c16 0x163c701852d0692)) (q (w 0x2e641b18979138a 0x194447841198a26 0x122c29f4349918e 0xbf431488458bea) (w 0x198c6ae8ba30b8e 0xd2408c8e8e94cf 0x37e1f180df14ce 0x4666cb8d4d0765)))))))) (q (q (q (q (q (q (q (w 0x7242a380df0d39 0x1a7656a81f703fa 0x3772258c4b10785 0x15442a78d7108e2) (w 0x241c4c281a715a2 0x1bda5f2c6e30dd2 0x1f2a6d0c5370a6a 0x2254472881f030e)) (q (w 0x18c20c3cb9906d6 0x1ec442b8c35120e 0x11d416c8187108e 0x30242a741878122) (w 0xb541df8ad10aa2 0x12c4371872105a6 0x69c298836b120e 0x231c40b88dd11f2))) (q (q (w 0x1f1c42988911d26 0x131c42247c78122 0x198c5d185c71aba 0x224673e87bc908b) (w 0x232a422c2fd1089 0x30c40c04c099c0a 0xefa6d9c2950762 0x37765f2866d076a)) (q (w 0x22fc31a892b1869 0x37726fdc5630ac2 0x194444746678cce 0x1b444b44ddd9116) (w 0x83c10686d1856a 0x11cc2828d4e9c07 0x19cc2968da10cba 0x37ec7018ddd0cce)))) (q (q (q (w 0x4240868db300a2 0xb546aa830f1552 0x30241b584b105a6 0x211459c80911122) (w 0x2ce40c387c7104a 0x26fa0c3ce8f1a06 0x15442a784710a06 0x1ef40b685231bae)) (q (w 0x2b443db87c10f5a 0x19cc6d08be48ccf 0x30d40b288051116 0x34c08686671bf6) (w 0x26140d381a915a2 0xefc37186e9120e 0x61c56a466786d6 0x7f40fb869d1d16))) (q (q (w 0x1840e48b3900da 0x3dc6fc825a80db 0xd7c13985131722 0x1a761c38979024a) (w 0x2f4c71285e71149 0x1f642c782ad0e96 0x25e416b820918de 0x21c43bb85430a26)) (q (w 0x1840e488971136 0x1b41c38a0104e2 0x14b42a847ad9672 0x1f060f885468f6f) (w 0xd7c298823513a1 0x8243dd81b31156 0x11dc04182d70f82 0x72445688730ef2))))) (q (q (q (q (w 0x2f4c2da47c7870e 0x129c276896d0afa 0xc741af82730d3a 0x144c09289790412) (w 0x1eb43e385431ab2 0x280c13880611672 0x1a7603683871402 0x1eb634e81f71d09)) (q (w 0x129e2be84a709d9 0x56c01e825b1722 0x191c1af82731ca2 0x144c0928979063a) (w 0x1a740fe87ad1ab2 0x15f603683871406 0x2cc43958c3d06bd 0x8240d881b312c6))) (q (q (w 0x11dc04182d70f82 0x21cc456806d0ef2 0x18444b857d1176 0x368234ec2711672) (w 0x7dc2a347ad8ce6 0xad234ec0610d3a 0x2a1c4b98283046a 0x35623e0c31d12a2)) (q (w 0x19341b188a7063a 0x36643ec82d70962 0x2ce42a18c6f0eee 0x10ec29785088f8f) (w 0x11642a88553081a 0x1a3c384872b08b6 0x1e243f688cb08ee 0x10ee44a88e511ae)))) (q (q (q (w 0x1cac2a884771d2d 0xab62588363055a 0x1dea284c1250f81 0x142415682d70f0e) (w 0x2ce42a18c6f0f8e 0xcc1258408855b 0x18b427683dd01ee 0xd7c189855d1476)) (q (w 0x296207bc1251ab2 0xde42588e010b8e 0x197407b83630706 0x1424156852d0cbe) (w 0x266c2a18c6f024a 0xb5c1b740f79672 0x1cac58085508497 0x1dac23b824b055b))) (q (q (w 0x3dc3e687e10fba 0x60c2a18c6f0746 0x22f207bcb390f8e 0x1f1c21d80f70e1a) (w 0x15f403681c9027e 0x1a742a18c6f0412 0x3de1388b3900c2 0x220c125c1611515)) (q (w 0x1cac4a4864d034e 0xdbe6b08e7a84e3 0x197c1b7831d1cb1 0x11dc13885510a5a) (w 0x21c43ba87d710ea 0x31bc07b887b10ee 0x150c59c80610392 0x3de036869d024a)))))) (q (q (q (q (q (w 0x1f41508a9d1471 0x14244a8865f0cb6 0x35641b78e7b02a2 0x1f6432688a7063a) (w 0x150c59c81c91b32 0x5460fe83e3024a 0x2441b7c5091cc9 0x21141a4443b9672)) (q (w 0x356473d83631732 0x1fac1f18125063a 0x54421d87df0fba 0x150c59c80610392) (w 0x3dc0fe806d0d3a 0x195443040619d1e 0x1844ae406d917a 0x3de32a877a80c3))) (q (q (w 0x54611e870718e1 0x23c4479862111d1 0x1dec1b58daa8877 0xdac29c45099196) (w 0x3742f7452f89f6 0x216432a88748a73 0xedc13186d88afb 0xf041e182b3076a)) (q (w 0x37ca2f7c6c10dd2 0x24d42a746219402 0x19d41af8da101fa 0xedc1b18371046a) (w 0xf041e182b3076a 0x1bd41e7805686e3 0x15e6058c0f0e16 0x366234ec26d0be5)))) (q (q (q (w 0x167c32446d98caa 0x20644e6821a8e0f 0x1b72384c31d1af2 0x241c37183c1117e) (w 0x37cc470470b83ba 0x2804385864d0dba 0x98c14c83630666 0xac450683c1041a)) (q (w 0x241c35f86e30566 0xb5c0c181dd0d46 0x444423426380fe 0x8741dc470b9156) (w 0x774258833306ea 0x253448a421d8746 0xb5c3178183043a 0x303436f86db02c2))) (q (q (w 0x1fcc0d3870b021e 0x98c0d481111082 0x1fc0ee813f0746 0x193431088b8843b) (w 0x98c0d4870b043a 0x8760ee807f0746 0x1fc10e83630961 0x2ce474b81dd05ae)) (q (w 0x280c3848e4e843b 0x7746854263870e 0x98a199c07f05ae 0xe1c50187091c22) (w 0x1c2c284421d843a 0x39b2131c1dd108e 0x77408889fb068e 0x12c45fd807f05ae))))) (q (q (q (q (w 0xb5c0c183a303ba 0x26dc258434780fe 0x77416b807f068e 0x39921a3c2631d2a) (w 0xd8c1baca030e12 0xb5c1a381dd0962 0x1c221a3cb3900fe 0xd1c74b43b99406)) (q (w 0x241c61a421d843a 0x283408886e30f62 0xd1e03f81dd1b56 0x368437a84f50a9d) (w 0x19d410f847d08fe 0xed41db8367053e 0x37947098dab0e56 0x211c38585950a13))) (q (q (w 0x22fc402888b0f7a 0x1b6e03f82d703ba 0x126c1eb83ef09ad 0x1adc37680030d56) (w 0x30c40c080510516 0xac414182990762 0x8ec32886bf07a6 0x1a8c38b820d047a)) (q (w 0xd9c1b28e1313f6 0x68408885951bca 0x1fc16b83a303ba 0x17bc33d8c348007) (w 0x212c3f987b10477 0x1b6c1a3800303ba 0x2ce409f82d700fe 0xe74b862f043a)))) (q (q (q (w 0x1b8c50683631cd1 0x1eec03f8c35120e 0x2ce400187791156 0x1422001c21d03ba) (w 0x210c2ca82d70222 0x227463787770f72 0x68444b88870ffa 0x14c44dc43d383ba)) (q (w 0x19d470643d78f62 0x1f2c1db829f0b62 0x384c44a88e5103e 0x38841b5836706ca) (w 0xb5c0ee83470222 0x14c456b429f80fe 0x22bc40088bb0f76 0xa7e0ee829f1112))) (q (q (w 0x1de43c48e730ed1 0xc13183d7053e 0x8740ee8b3907a6 0x11fc135803a8007) (w 0x19ac05b80b50d02 0x58c0c28165021e 0x19ec0d381a90962 0x1ef42f783330d12)) (q (w 0x4fc45f88051116 0x1fc16b834503ba 0xee1c3862f1672 0x206c3e488e10475) (w 0x4fc01d87090c9a 0x2ce403f82d7068a 0xe1c501862f03ba 0x22ac11d87ba8077))))))) (q (q (q (q (q (q (w 0x18bc01d88af1002 0x1fc16b8345027e 0xdc201dc1dd1672 0x1a8c48386bf0dc6) (w 0x24c423f8da113ca 0x1ef44658e3109f6 0x77445f88051116 0x2d659c807f05ae)) (q (w 0x1f2418e8e811cfd 0x43e32681dd0f96 0x13ec472881f0bdd 0x14c461a854f0cf6) (w 0xd1409f80b5021e 0x1fc347872b05ae 0x283205ac1dd1672 0x11f437186f51cde))) (q (q (w 0x154448385050a06 0x1eec2988c350a9e 0x22bc40088ab1176 0x1cac01d80b51112) (w 0x2ce416b807f0d1e 0xc2a38e9703ba 0x365a001c1a1043a 0x1d4201dc3ad1ac2)) (q (w 0x2d64cd803b1716 0x254c087c9a11985 0x36c639416583ba 0x1c844a489af15d6) (w 0x154206dc54f0e56 0x2714727418597c2 0x36c279816506c6 0x2014445808b010a)))) (q (q (q (w 0x8f40ee83a30306 0x397210ecb39108e 0x187c57b89db1746 0x23142ad864b1192) (w 0x8762b6821d118e 0x254c6df846f1555 0x187c57b836319b6 0xb6432588c90c42)) (q (w 0x8ee46281dd0bba 0x368c5868dbf1ac5 0x2f5411d88c70912 0x13cc705821d1186) (w 0x1f4045808501b6 0xe8c0ee8b390cc6 0x211c44588050306 0xad450a8352843b))) (q (q (w 0x1a8c35f86a10cee 0x1bda11dc1dd0b2a 0x25f4158836517b2 0x77416c895308f6) (w 0xb441b1891a84c7 0x231c2cf8ab30c92 0x8dc11e88c304c6 0x13e427a846f0476)) (q (w 0x1c842a7855109e6 0x1a8c48386bf0dc6 0x77459c821d0b2a 0x211c4458805117e) (w 0x36402a421d8e16 0x1b5c1e08aeb06a6 0x774375867d1292 0x5941b3836505b2))))) (q (q (q (q (w 0x15245f9864880ab 0x10fc71740d989e6 0x135449884ab07d6 0x1cac3a580d918e6) (w 0x5941b180550e2e 0x222c40288bf05b2 0x378405a423b847a 0x9ae5c482638cbe)) (q (w 0x22c11d88c71c6e 0x211c29681830cc6 0x180c2df82328477 0x163c60585710d5e) (w 0xd4c15a8b3d06ca 0x1cd435f88c71986 0x1a8c16882d90cee 0x8ec2ca89fb0d42))) (q (q (w 0x201445f81dd047a 0x2f54131423b908e 0x98e46184f31c16 0x2f5414fc0771705) (w 0x11bc6df80b5060e 0x2e2467c8de10cbe 0x23040ee807d04c6 0x2ce416c85dd1186)) (q (w 0x8dc1b28e6a816b 0x27ec4be891b0d46 0x77416c80b50b2a 0x201445f81830746) (w 0x2ce411d852d108e 0x192414f819e816b 0xbf46b1838d01ea 0x38dc6d1859f1566)))) (q (q (q (w 0x230c05a88c70912 0x1c2c10e852d0476 0x2d659c86631182 0x1ce42a886ef0ae1) (w 0x8f40ee80550e56 0x8ee31088e0843b 0x206a131c6211125 0x163c10e429f8c42)) (q (w 0x13cc27c84f50c92 0xa7c02a872b0a9e 0x1944326823b04c6 0x77411e816506c6) (w 0x36210ec08b17f6 0xa7c54f80550e96 0x147c291823b04c6 0x8f40b283630c9a))) (q (q (w 0x391a02ac2d903ba 0x87429680551bc2 0x188442a40558116 0x246c326823d06c6) (w 0xb640ee805513f6 0xbf46f640559c92 0x87631088f281b3 0x2bac0b08e5b0761)) (q (w 0xe5466186d50cf6 0x36b4705821d06c6 0x1c3a10ec64d0ca2 0x98e0ee821d09e6) (w 0x147c54f84f30439 0x77411e82630a46 0x98e5778e46843b 0x98c14fc52d1711)))))) (q (q (q (q (q (w 0x3645eb8263871a 0x87442984891c6e 0x1540ee866300fa 0xd8c11d840e843b) (w 0xb4c16a82110656 0x8f44fd83531986 0x1a8439a86770c5e 0x194432688510352)) (q (w 0x392402a81dd043a 0x254c2c785e280ab 0x2bdc1b186430b86 0xb6447986210c3e) (w 0xcae2918e0e843b 0xd1e27983338e1e 0x774328864d043a 0x23c210ecbfb1672))) (q (q (w 0xe5401d87510b8e 0x382c479862115ee 0x19341a383719336 0x358a1a3c1dd0ca2) (w 0x38dc6d180d904c6 0xd1c429884f0912 0x774331807d043a 0x15659c80b500aa)) (q (w 0x83414c823b0db9 0xac41b1836506ce 0xb644a989fb12fa 0x1a8c35f81830746) (w 0x7740d489070dc6 0x1c3c28f8c72843b 0x2ce410e837109e6 0x1a84388864d0ca2)))) (q (q (q (w 0x194442881dd0352 0x2d472480b500aa 0x2d618c8d5480ab 0xaba02ac0550cf1) (w 0x19dc35f8353142a 0x1b8a10ec6a10d46 0x87c1db83c118b2 0x2bac0b081630ce2)) (q (w 0x5941b28367043a 0x8ee16c811103ba 0x42c54f840d07dd 0x19c473388c9093a) (w 0xedc33a821f0e02 0x254c1e0836306ca 0x1a8448387110dc6 0x44404581dd15d6))) (q (q (w 0x1ef44458805117e 0x281c115410b85b2 0x87c1db83c10dce 0x22fc0ee836306ca) (w 0xeba115c7bd100a 0x1b8c4ce834f061e 0x4440ee822b12a6 0x22fc11d823705b2)) (q (w 0x1ef40b1867102c2 0x58e59c888b100a 0x25627980951a09 0x8dc08581631c9d) (w 0x222c3de823b047a 0x42e59c88bf100a 0x19c403780cf0315 0xef41688c0f018a))))) (q (q (q (q (w 0x330c10e835306ca 0x1a7c34d811100fa 0x77457586a10cee 0x368c73383d480df) (w 0x8f41e188c306c6 0x241c371806f093e 0x77459c866315d6 0x1ef44458805117e)) (q (w 0x31672583ae80df 0x122471b806f02c2 0x184331810b118e 0xd8c73388f280df) (w 0x194432686e312a6 0x42e0ee8aeb120e 0x42c0b1c1691cf9 0x383c387418b9672))) (q (q (w 0x19dc1a9830f1a0a 0x4440ee8aeb0d42 0x34aa0b1c163043b 0x1b8c1e183631cce) (w 0x77457589070ca2 0xe343158c9c8457 0x368c5868dbf1ac6 0x3a4c3e184891c6e)) (q (w 0x127c11e822b02d2 0x198c037818b02c6 0x209403e8b3900c2 0x192c028828a80df) (w 0xec435b88c90302 0xa0c3558e671862 0xd8c1b28367076e 0xb644a9897d0562)))) (q (q (q (w 0x22fc1d181dd0342 0x153a028c7bd100a 0x299c04a8d4d053e 0x1444638e37018a) (w 0x2ce40d086631182 0x1c8437186a30d7e 0x7740888595120e 0xa0c4a7810a80a3)) (q (w 0x1a8c35f82d90562 0xc3204ac1dd0b2a 0x8741a9828302c2 0x19dc0888b39056a) (w 0x165435186bf0d42 0xb4421d40c583ba 0x8f43e281690456 0x193404a83e3018a))) (q (q (w 0x1bc59c80510ca2 0x2094001806100aa 0x18040b840518cf2 0x18dc575834f0956) (w 0x1d74483899d18e6 0x254c71686e30e2e 0x13ec08881dd02ca 0x5c4567405586d6)) (q (w 0x231418784ab0c96 0x3645958d5518e6 0x14b402a88c70912 0x232c27d836b01b6) (w 0x77459c88051116 0x381202ac1830746 0x21402a833309f6 0x77459c807d0116)))))))))) (q (q (q (q (w 0xcc402b40558222 0x104c25585fd087e 0x24c4554891b0c6e 0xdac31c8c730a9e) (w 0x22fc40288cb09f6 0x1a84388891f0222 0x7742ca89070e42 0x31cc28f854e80af)) (q (w 0x15c32888f509f6 0x1a8448387110e42 0x77459c80550b2a 0x1a9c195854e80ab) (w 0x18402a882480af 0x1b7202ac0510006 0x15433c406f97ba 0x2ce42ce8bba80ab))) (q (q (w 0x15433c81dd0342 0x6842a3800300a2 0x1566e488b880a3 0x48404d82551935) (w 0x206410d855b007a 0x39940bc817b063a 0x26e03a819a812b 0x254062ce55075d)) (q (w 0x140038180812b 0x111403e8d6e81b3 0x1f0453b8aa7090a 0x45c5c780ed0a7e) (w 0x358431281810cbe 0x2ce418e8d5b139a 0xde46a680d903ba 0x39940d0838307c6)))) (w 0xc028809506ea 0x7 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2486824405739917880226725253236885564376490015),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(13,3813882065134531181969828853543102339344777250),(16,67103352702715123545047175),(29,8744783614469786189992),(36,954875282531164297),(40,303567432037050044397288728796037172961311),(42,16242098262),(43,29319808829440770737168406),(48,1004408281698148505),(52,8781650092566125314246),(54,1523808),(55,511804786532145901127382703466076384280604),(60,66498447125093785481150608),(61,1067447680156934282),(77,8117346603139205382289),(90,1094477525936357548),(98,12550856858),(107,247616118703174372530829410332),(108,86871888846983),(111,186344292816703927469607295522198358458236114909388832),(123,9664159760),(135,11843201539279130247199),(137,1744450650320982378149293051691014),(140,564557181837829991106304262300),(148,968376734960574611),(155,963870386419859607),(156,963870386017198219),(157,1094492921246490777),(168,255041945181199821217651351566),(179,10552240204141474078734),(194,34155991763780352531103776),(195,2765595968394355906756470610924298534277210144),(209,2089306092920087586909012038434833),(233,79167052046361),(236,105563720646689),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(281,194621209395299),(284,13208413748962376736809),(287,10847144907794660253702),(288,2068969203979630533421375311396870),(293,133603213631515),(295,968374537145409671),(299,819750800968704134),(300,1035927981531660455),(301,1035923583082487942),(302,1035927981128999046),(309,1121517266045157544),(312,7160166015588159230856585191612430),(322,2170465435547780508135207559380998),(323,16712081601),(324,6899798441129872670736),(325,10994736881380184383498),(327,8892118868581690892434),(330,95669055742090),(342,130567567596601802378969102),(350,100067437764751),(351,1076466425558990991),(367,13825212491),(387,4868293345967603203088656224075916),(389,1080969475564880016),(392,11289920815357093109778),(401,837771247731761298),(402,133050705985670),(403,1089973376486105234),(420,1966192),(439,532370740926977909681895497742),(461,1116998273120780440),(463,1116994424628682904),(476,8966081492959786098841),(486,869295345208991904),(490,1982691),(491,337595668526287600406963181068202616815647),(492,14499591248083033849922),(496,119311374590104),(497,1876124),(503,12027736546106405347334),(504,12027736550504451858438),(506,1040450824827379878),(507,7674777890850203615367),(515,963885233048445062),(524,98967590600810),(530,1117024664621293736),(531,1085498365570318473),(541,41376846310369595027687072193986773094),(544,824254950418882710),(545,71939277553795899520565386),(562,936862535504150670),(563,70124486651089690659840030),(564,8781650092566124912779),(565,8523422700980246069390),(577,1085492868750647503),(587,786523),(588,8412526040113757782109),(591,130845172359183),(595,4908920073965447274378494494294162),(600,463009221803552495414615990286),(601,113652751966364216383176756),(605,14564352151),(614,134156727574675),(622,133055739748507),(646,98967590600800),(651,279807093454708262015361998880),(663,299610809352780439751368302624),(668,4316911943906366947368),(669,55616823422433217888854151),(682,299616551934913576221182001177),(684,16040878255),(685,1884387),(686,136355885244595),(687,15906513073),(702,12886425664),(714,10551929453568162258958),(717,13282160193960348811304),(728,240187873930778806523334483997),(729,1117024664621465800),(730,1080992019110232232),(731,74962293209714411527602344),(732,1117024664621220008),(740,9150427334307650797722),(742,131957301805228),(752,34156139369260888915304480),(757,130307765969102),(767,222109201236019),(782,1675403390463148084),(790,1117027414004367540),(792,1020099166546597742856454406176),(793,13872496542763753201752),(798,684626314707345437),(800,131957033476281),(807,963870386016215063),(819,25922400329552147678393673348104314894),(820,1860017436120989718),(821,14499438098204019736582),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,122406174417886809864421391),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,1753174),(829,3514655),(830,3547439),(831,4464580488031405129753),(833,3350793),(834,3318029),(835,3481873),(837,3547409),(840,3449113),(841,3514649),(842,3547417),(843,1825580289944514897476308764278790),(844,282270278373146871828672757766),(846,8892402629997260775591),(850,1116998272918749241),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(856,3187015),(857,1004405532986228875),(861,34156139261147557071765518),(863,3481903),(865,106114617548960),(867,3186995),(869,648567827518971919),(870,3055923),(871,136355683172443),(872,299601136580997818180438376462),(875,3547447),(876,122609975541819),(878,247606446115881701997610811420),(880,711649014735487006),(885,3547457),(888,869297543963713689),(889,3285347),(890,14942313105852063088706),(891,15052993570294320398402),(892,3318087),(894,1035908187906162790),(895,1103480875222524053),(897,3383631),(898,3481935),(899,1121528813870317752),(900,8966081492959786098834),(904,3449175),(906,3514711),(908,1085492868750647441),(910,74962256325246109491724454),(911,1080944184179867760),(915,3023201),(916,702641815480746012),(918,1116972981198831736),(919,80273610948714),(920,12987052816778924785737),(921,3383655),(922,3449191),(923,3481959),(925,2271889873848535090615370251567138),(927,3579064710499651502097),(929,3088753),(930,1802357),(931,122408203798455938494070850),(936,1026919683100868776),(938,3088737),(939,8892402621749313249456),(943,7896026202252887867535),(944,95669055742107),(945,1035943925054292115),(946,8191183131674529751187),(950,116011027546259),(951,8855301942176215605295),(967,684627416971264024),(975,810742502202212376),(982,16617317571321613030285861654378921990),(983,1950141655537868850),(987,1585388571379499040),(999,86441553801710807428620317),(1000,747778050271052348067766730782),(1002,12483543070),(1013,133051510906910),(1016,783706608773414958),(1018,4503145590547870250863577975439414),(1019,837768498281513018),(1021,864771402066083904),(1023,927821796849270862),(1025,963869287847886934),(1027,80273610948698),(1029,80273610948704),(1030,7822338331537795268742),(1032,614091106047866530116069335240),(1034,133605831188693),(1036,1094498968627724434),(1038,24181431311140196295327758),(1040,16175128798),(1042,1490998),(1049,7121276478999942758446),(1054,12483739702),(1058,1085490117353898129),(1073,999917328870269063),(1074,69518842685763405895426071),(1075,100952906816085069752877070),(1077,564555065922452710034360025104),(1096,1277980),(1126,4787111702583710036102248078245902),(1139,1116991675178483832),(1142,120957957398666),(1147,16242311280),(1149,16241918016),(1150,783705507583754289),(1151,100949475365906288218857546),(1152,125359158403281),(1153,8781650092015966339210),(1154,11142049619144025038865),(1155,3383583),(1156,2629919),(1157,1445673074652561430),(1158,132504104575136),(1159,1117019159009239136),(1160,1117019161626460249),(1161,69518842983037269615321177),(1162,19647258394225192691040270),(1163,1117024659184681049),(1164,102816283811987),(1165,19647110820264355939139598),(1166,12550815771),(1167,3449209),(1168,4888650045273050160963861810184224),(1169,1445722008624889912),(1170,1117012018828288152),(1171,1026940026482163865),(1172,3383599),(1173,3088671),(1174,299615645461932312132019552281),(1175,36574286124865180886564896),(1176,12986944725439260139551),(1177,2892063),(1179,3088695),(1180,1585381974309830688),(1181,36573843430029008950460454),(1182,8855473062466563088465),(1183,8855148803293056737310),(1184,2028448957264014187371642338213922),(1185,8412683685342639022215),(1186,13624746122),(1187,36574286124867380446887992),(1188,3547423),(1189,11142297321521979711530),(1190,12550619179),(1191,12550750235),(1192,133603213631658),(1193,11806425149669892284448),(1194,1080949679992873053),(1195,14206428078128464511811598),(1196,12987016787981636935697),(1197,68916963040788673358667911),(1198,186),(1199,10551947470165694996494),(1200,8892199937224012447774),(1201,106393368057717874364260432),(1202,1094477525801844870),(1203,968374535870169230),(1204,11437526296992653131814),(1205,999917328803635350),(1207,1364608281359892494),(1208,14206428078128464511844366),(1209,11179569179656989171726),(1210,10551974489564368805902),(1211,16375980203),(1212,1121523864993988761),(1213,136905506832562),(1215,869297544836251801),(1216,8191322730618527359118),(1217,963850593868234838),(1218,3514721),(1219,279803768724178326555694850080),(1220,22655762192143207004650786665725434196372040155168),(1221,1085473625417785504),(1222,1292586425543950368),(1223,707150362641645626),(1224,1040449725382910154),(1225,120959232483488),(1226,12987016787981636993041),(1227,1445681871819423758),(1228,133052987965608),(1229,229),(1230,3383607),(1231,1445722008624758840),(1233,19647073926779507122053142),(1234,26599578080273431238426646),(1235,1292563883072208918),(1236,1876188),(1237,13577312604388730871887),(1238,26599578080272879938953242),(1239,3383639),(1240,2547999),(1241,1292563332980850710),(1242,819735405792378934),(1245,29319845722928921377816598),(1246,8191286716664982528139),(1248,8191075032089131950227),(1249,8191196629828960985235),(1250,136905506881720),(1251,869297544769192109),(1252,133606032556210),(1253,16309330098),(1254,12550815883),(1255,9150620988537844391975),(1257,824241204979908742),(1258,842260551895662682),(1259,932341340804694166),(1260,132504104665263),(1261,136905506963634),(1262,1508759207389298720),(1263,29319698112943135964528654),(1264,60147638608553252579704846),(1265,136905507012824),(1267,24181431293125797785845777),(1268,1085498365838753937),(1269,1085494517078286505),(1270,26599578080260235488075790),(1271,1044962120432017583),(1272,13208413754460270542886),(1273,121508115734677),(1274,116560246309013),(1275,85768349671451),(1276,16309330130),(1277,14508844000472858901004302),(1278,1117025214175502509),(1279,842273747780386990),(1280,16711983288),(1281,842274297670213779),(1282,1085498366644265136),(1283,3481969),(1284,1117010367009726510),(1285,8523395675534191083655),(1286,11806208971939372072977),(1287,34156139369243293977493518),(1288,8191322730068637335705),(1289,1035927975893524519),(1290,12549775403),(1291,102816753819802),(1292,2028448957264014187361744988487686),(1293,2028404384168011861222355525255174),(1294,13872496542762679066649),(1295,455616342022563348727372857480),(1296,977373487780929670),(1297,1116998270905163831),(1298,136354006221005),(1299,11142297321521912561678),(1300,13872496542762075086873),(1301,108202661326189092844003375),(1302,932333094467453063),(1303,72846562344923268971364496),(1304,299601136617913825975664427040),(1305,96718529974000387191210001),(1306,13577312602189237444625),(1307,13872496541113814548536),(1309,1117027414004408500),(1310,279794095952431733781381193750),(1311,113652014096591921078534176),(1312,1071952929991499918),(1313,71331087906226506754883616),(1314,958573),(1315,106115154444457),(1316,1657445616735354928),(1317,8892393620048958431377),(1318,11437765008663691845682),(1319,1117027414004564148),(1320,684599925757370391),(1321,1121521666306441416),(1322,1657454966879428688),(1323,71939646493174924548374592),(1325,106114617442449),(1326,222849156487340519047714390022),(1327,132504104665261),(1328,999917328870465671),(1329,1026942225639637192),(1330,8191291231262544814215),(1332,69521425950599287017750662),(1333,16624574910307145563291670),(1334,1116998273120706712),(1335,13872496542762007986201),(1336,7084382990303103352984),(1337,75264635363109006095352008),(1338,106114684543121),(1340,69519986937908557633470598),(1341,8486326530506415587462),(1342,8855306449626147848336),(1343,8966113033000584667317),(1344,9150454355355659141272),(1345,8191075032089131884683),(1346,8539496118570289373311757392994342),(1347,1094477526070509718),(1348,1099011914909311159),(1349,133603213631642),(1350,1099011914909532372),(1351,12986944727638752886809),(1352,1121530462063894697),(1353,136905573990569),(1354,19647110851799450076315670),(1355,6715398548333900587023),(1356,95669055742095),(1357,16107044971),(1358,8154384215269987958920),(1359,26599578134303431016529942),(1360,120958829871278),(1361,29319845722898681519357974),(1362,10551929440923711389721),(1363,1094498968359362743),(1364,16926990841650492131688462),(1365,11843318655411108053024),(1366,36574286084320138514333728),(1367,1085497268072095913),(1368,9187564047074940551344),(1370,29319698144468883111936022),(1371,106115221397657),(1372,1085498363892015185),(1373,62480206769723252257225476491819876377),(1374,134702725243050),(1375,1292586425275514912),(1376,279803768576604355822398685198),(1377,41210997066852412905024768521708699798),(1378,1040449725517127830),(1379,69520872399639044158505094),(1380,8191070525190499868814),(1381,5866758253904959512715),(1382,29319698112943136233275424),(1383,26296202859679909463449626),(1384,12987052816778052313120),(1385,869295894494970001),(1386,96),(1388,9187577559523492823249),(1389,1697919189174255696),(1390,999917878962176135),(1391,136905372475576),(1392,1950088878576943126),(1393,69521425955105635693084872),(1394,999917328870719577),(1395,111225344855148633803726895),(1396,73450729886136926427553966),(1397,10551929453568162258970),(1398,289712427268365160154757873716),(1400,869295345343209638),(1401,9187550532427432263849),(1402,1121530463808970968),(1403,16712098028),(1404,136905305268396),(1405,75264635363083714307678375),(1406,1094504467058352298),(1407,240188175867049786649616834577),(1409,11437373169657520209951),(1410,102816283877533),(1411,128106058088617),(1412,1585388571379564624),(1413,1040450275608510671),(1414,1121528814205984976),(1415,10551893412126692425745),(1416,874052771088428882229130289166),(1417,8191327264458147258515),(1418,101167352135815),(1419,1121530462130938039),(1420,34155069322960886986653713),(1421,34155069322960336895287313),(1422,26599578134303431016529945),(1423,8966117537150907105427),(1424,12618009843415447429145),(1425,1071959527463968938),(1426,36573216146123571549315086),(1427,1693474414291255352),(1428,1855604000876593208),(1430,999886538719502471),(1431,594269556353898501132059508880),(1433,972895731106177177),(1434,125359158263965),(1435,86441553765684210439553055),(1436,1425454),(1437,11806353092076122865689),(1439,1085494518957662409),(1440,1085498367919333552),(1441,8892402627796627103889),(1442,1085497817626738888),(1443,1094475876803190934),(1444,133605831139541),(1445,8191327264457341984921),(1446,133605830860978),(1447,133605830877365),(1448,1115169303443433507736411460740919381498912774),(1449,8523395679932774531207),(1450,29319845686869884500394006),(1451,1396214294534086678),(1452,1950157048700657686),(1453,133605830910133),(1454,102816082534539),(1455,1099011914909589718),(1456,123616354638624696635285538),(1457,12618036865563303231567),(1458,14161502355),(1459,97318457401499),(1460,842270998732849323),(1461,8929264565456209174663),(1462,1094477526137757862),(1463,289712427268365146958739079202),(1464,8523395679932774604935),(1465,136902151168176),(1466,71939646596776408078729384),(1467,8929061901822569136274),(1468,1071974922707345558),(1469,616566986126428274668372074641),(1470,1121521666105204940),(1471,1121523315976560841),(1472,8523395679932774801543),(1473,1121521666105114777),(1474,1121502421899804825),(1475,1121523865061171353),(1476,16711909557),(1478,1089973926376145066),(1479,842273746773524627),(1481,102816619602074),(1482,14765629613),(1483,71939646596776410830545111),(1485,10551785325185745502233),(1486,129757674610888),(1487,1121529911972421813),(1488,53199119357155448965939336),(1489,16376537261),(1490,75264598474123358255087816),(1491,9187573055373639614641),(1492,15503966415),(1493,9187564047074269405360),(1494,34156139337730741036646417),(1495,36574286124867380446691360),(1496,16175055055),(1497,11843354684208663953440),(1498,121509726724252),(1499,136902151168160),(1500,1585381974309830744),(1502,869297543158374545),(1503,1950160347168391206),(1504,8966117537701804040339),(1505,9187564043225576104141),(1506,131954348826784),(1507,106114684543133),(1508,1094477525197996179),(1509,12987052816778589241376),(1510,73148203409419531283742855),(1511,15973671119),(1512,1040449725315375251),(1514,1121523315305160857),(1515,819754099772031030),(1517,1117025764602445996),(1519,10588976097642378879001),(1521,34155991763778151360233489),(1523,1094477524124123270),(1524,136903694680245),(1525,16926990841650492131713038),(1526,16309256373),(1527,16376012973),(1528,8191178615430451503246),(1530,116009685147786),(1531,1022413884181561479),(1532,8191327264457945694343),(1533,12214558774),(1534,6715331001493094449206),(1535,819690869933482013),(1536,1116992773347090489),(1537,23928071545664885836071462878478327822),(1538,94018647244934),(1539,819684821210210321),(1540,2031736),(1542,122407096840658888262115334),(1544,133605831155925),(1545,6715263414508368551990),(1546,8781442908838572466311),(1547,8892402596458196713614),(1548,119311374639250),(1549,8781695141208057569449),(1550,34155733468823776722681870),(1551,819741997224173593),(1552,869287647553724561),(1553,106115020095641),(1554,106114483224721),(1555,133603213394067),(1556,990879889489027212),(1557,14765400237),(1558,1121529913046163637),(1559,1040428282691272873),(1560,12550750355),(1561,869296444452053046),(1562,10551947455322220896270),(1563,1040455773166624934),(1564,5829873742162616893457),(1565,91280688606964826207805454),(1567,1657454962584191024),(1568,8191327264457341853834),(1569,999901932352168090),(1570,842269347921715334),(1571,8781582533072008765578),(1572,4827778040735130712100415426609286),(1573,71939609680754869359984774),(1574,1121529913046163639),(1575,7932942225441410891910),(1576,1896045683048497174),(1577,599232499111764944048062873743),(1578,130306960687260),(1579,16376299676),(1581,15369437304),(1582,34155991763780352463994912),(1583,1049460773398061206),(1584,1445686270402904102),(1585,71939609680763667063554191),(1586,13873054991866326212696),(1587,1035927976296177703),(1588,9187564047074940698790),(1589,716156463526002778),(1590,1040445877024710791),(1591,927828394320977935),(1593,12617969311018801094687),(1594,106115020071065),(1595,26296202859679909463449614),(1596,12322934001327489499150),(1597,7600923336362504347663),(1598,279803768724178316658479456278),(1599,71939498851661743459262606),(1600,68915892971992665942253714),(1601,8191142586633432539271),(1602,55012618834602977764950150),(1603,71939498793112749145948328),(1604,1071959527463968941),(1605,106114214731921),(1606,810742502202261534),(1607,136355684122804),(1608,864790096045736000),(1609,824256600088977543),(1610,7084337941660231131200),(1611,532370741000900062143799582873),(1612,7084391984856363483200),(1614,1121530463808970936),(1615,8486466149785069477952),(1616,9187582030683701665938),(1617,121510397894802),(1618,9003105604190109843602),(1619,9003105605287205396626),(1620,134156459008138),(1621,131405935108234),(1622,8191178618729053544595),(1623,102816082665626),(1624,102816753819818),(1625,1080977166776803345),(1626,716157561896435770),(1627,9150287705671201398812),(1628,1116976276981891161),(1629,74961998034795331998515350),(1630,15503966383),(1631,36574175471427282584936465),(1632,1085494518353567920),(1633,11437373169657520111647),(1634,788217355763310608),(1635,8191142586083341156487),(1636,11806208974138932191257),(1637,7932924197847889485967),(1638,4503205017412707021638867528794246),(1639,102815948292235),(1640,14765367467),(1641,999901932352168075),(1642,16175194339),(1643,136905506529451),(1644,131957301805227),(1645,16376529068),(1646,16107643061),(1647,6899802946929194852494),(1648,100949106403997718168330257),(1649,9150454355355390812312),(1650,549710667370013839713662861458),(1651,8781442908838773792903),(1652,711618774205816862),(1653,1071953480082710663),(1654,71939314343690258917744806),(1655,134702725259445),(1656,1067475718978773158),(1657,12987016787981905813536),(1658,13577348635934797389872),(1659,65289410570967669760229521),(1661,16241639454),(1662,606664070385780553419456905372),(1663,1121528814205984944),(1664,10603946014),(1665,1294366),(1667,133051511037982),(1668,711627570298839070),(1670,1117024664621260968),(1671,1085495067505451184),(1672,4219238909606520932819894937985166),(1673,1121502422369714342),(1674,9150404799260976144438),(1675,1121523865061171383),(1676,136353804386393),(1677,7896134288640320413774),(1678,1103483076057931942),(1679,106115221545133),(1680,1071953480082833547),(1681,65289927187896921448718471),(1682,8117342099539577962640),(1683,1071984816164249742),(1684,13691871387),(1686,255044967790932805512935505942),(1687,136902150955161),(1688,1657386791521091632),(1689,7121262966551994310710),(1690,716156463526002742),(1691,58337386136415646721384502),(1692,106115154485424),(1693,6789226075723257692294),(1694,132507124932784),(1695,136905507012792),(1696,9187573055373639614631),(1697,1094475325906346131),(1698,75264635363083714307678358),(1699,7084252339176946802713),(1700,106115221414045),(1701,927820695659610193),(1704,9039904513996642492566),(1705,711654513434615946),(1706,102816284000428),(1707,132504104657065),(1708,968375087236792473),(1710,16175038637),(1711,1117025764669554861),(1712,130304678707373),(1713,124806650757288),(1714,8412557571359201657000),(1715,68915413320611904489603206),(1716,106115221545129),(1717,9150548930945954291766),(1718,13872496542763753201720),(1720,123615100178952994481725446),(1721,8892402596457995296913),(1722,68915893003520062491336849),(1723,13023946315373113827416),(1724,1094477526137757831),(1725,1094498966681591986),(1726,1117025762656280731),(1727,68916963067816319242567830),(1728,74962256302702819634667672),(1729,8560311685525890449543),(1730,101167351849095),(1731,1117025764602446001),(1732,5829819707764255350814),(1733,968375087236792467),(1734,1040432681274720431),(1735,7600770183740147687454),(1736,1076490618572988554),(1737,616567892008974100318041473176),(1738,102816082665619),(1739,1026919682631098536),(1740,122609975640142),(1741,927840490828922958),(1742,8486430115490425069607),(1743,1982650),(1744,123314123386407213708361757),(1745,616566986126441793164238241960),(1746,1089996466230231208),(1747,968367938397724810),(1748,786491),(1750,16711983320),(1751,71937986182620551457398954),(1752,1094477526070567051),(1754,1099011913835569335),(1755,1076485117055426698),(1756,14362820694),(1757,3427974836415235819003942357270562),(1758,8744797145060078903469),(1759,8744693534779314937998),(1760,8781442908838773768327),(1761,6457081089160232771719),(1762,4503224818710384533219968612876374),(1763,999901932352168093),(1765,5903674262249740066958),(1766,1035927981732978822),(1767,1071953480082833423),(1768,16175055023),(1769,106114684526745),(1770,7896075754493575372886),(1771,117570471175457090184601610),(1772,39881018525347397103059999846641893408),(1773,8892402625595456200861),(1774,67),(1775,963817603619627037),(1776,16712098012),(1777,14765465781),(1779,1085495067438227601),(1780,7896026205551489368087),(1781,1292559484488859662),(1783,15839207605),(1784,564556275254154755074738684050),(1785,1121529913180356765),(1786,8892402627246401388689),(1787,86444985328445285539766286),(1790,29319698112917294823948302),(1791,102816216883354),(1793,36572404367797585227046926),(1795,130304678666394),(1796,8781582520977380917383),(1797,136903694655641),(1800,1982555),(1802,8781438401939000901767),(1803,41208988776503494136579753749348876319),(1804,11142045110595588571147),(1805,8781582520427289559175),(1806,463043373625888188816462962702),(1807,41210936098294595000270728518506381343),(1808,5801155427461321985286155127750687),(1809,9150233632238566301712),(1810,1080977169931051089),(1811,869297544769151130),(1812,29319808829410534100279318),(1813,871584749912597875665628561425),(1815,28110846098317551004565532),(1817,995398333932773533),(1818,9187577548526832779416),(1820,8781492448434943303822),(1822,6715326495140123959319),(1823,10551893420373096783894),(1824,86441406191725022686732313),(1826,136900808892507),(1832,134702188167317),(1833,136904835883177),(1834,12550856883),(1838,616567590552381529697063108761),(1839,1982560),(1840,589329584920792334981152489639),(1841,133055269003350),(1842,242),(1843,1121529910227337369),(1848,8892357563211104788625),(1850,544727773019036144731733483552),(1851,5030631864558639159029524567818272),(1852,129754922934453),(1854,10469728284),(1857,8707408191678040178720),(1859,72846562344931515442790544),(1860,2040044),(1861,1687630),(1862,12885647424),(1863,1572928),(1864,711654513434574991),(1865,1080949679992332315),(1867,1179664),(1868,247606446115904219445924741148),(1870,864741161536413760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568226,get4 s2568226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31204ac7510231 0x6842a380510006 0x24007886a8007 0x31619f875080a3) (w 0x68400184530a8d 0x346d186fc8007 0x198c004800f1ac6 0x2cd45c18cf681b7)) (q (w 0x8bc0798c290a7a 0xc4ae410b80ea 0x46607a81548007 0x37c20b1c53d1729) (w 0x3d40cc41658ea2 0x62e10c8d3a82e3 0xf0a0ccc4fb00ad 0x31432e421d9766))) (q (q (w 0x8ae03980be818b 0xc11bc5411d15 0x98e4e28e648477 0x144c04884b106c6) (w 0x328214ccb3903ba 0x2f546cb89770216 0x1dbc4758e931c16 0x382c06d410b9b5a)) (q (w 0x17d42fb8e070b5a 0xb440858dad0cc6 0x210408940db82c2 0x83400f80db047a) (w 0xec41d78283056a 0x3f428984cf027e 0x16b4135401f82c2 0x25e41ca826a81b7)))) (q (q (q (w 0x2e8c5eb40db81b6 0x144c131410b9526 0x9ac5d58b348227 0x144c6d6866301be) (w 0x231c3bd8113072a 0xb6416881dd0342 0xc11d829905ae 0x285415a40df9672)) (q (w 0x1a8c33b86bf069a 0x10ec60142638d42 0x98c11e80db0a5a 0x2442898dad03ba) (w 0x187c08540db9672 0xe546cb410b90aa 0x5841d881131c8a 0x382c08580db034e))) (q (q (w 0x144c6d681dd077a 0x2ce416c82d10122 0x7a06dc64d0ca2 0x5b40b585231272) (w 0x24a44c281a9034e 0xefc37186e9120e 0x23c406d811306c6 0xa6416c80df0ca2)) (q (w 0x24400181dd00c2 0x96a00fcb390476 0x9418e84cb094e 0x191c0ae815904e6) (w 0xd7c1ae8a0312f2 0x144c00f8125070e 0x7e604800300c2 0x36e3318ddb1089))))) (q (q (q (q (w 0x24406fc1dd0961 0x2d14525410b86d6 0x1a5a089c6631bea 0x1b4c0d386bf1c32) (w 0x4241d1896904c6 0x8ee1b58aa9021a 0x230c089813b1cc9 0x1b74196823b047a)) (q (w 0x7740d081870306 0x22fc46080910746 0x1dec169888b100a 0xb5416c88c705ae) (w 0x8dc423810b05a2 0xc00f862f1672 0xf6428186388217 0x230c2c586fb0b1e))) (q (q (w 0x8f41f483f108e2 0xad422e8459046a 0x43434b805900b6 0x69c0d48ad101a6) (w 0x24a4381891f130a 0x1b8c37286e9120e 0x42c33383bf0306 0x2014445884706d6)) (q (w 0x133c0ee8663117e 0x7c11b80910746 0x2fea02ccb390006 0x2440ee84b106d6) (w 0x2ae431a40d39672 0x1a844a4891f055a 0x60c0c3410b8cc6 0x158c19b86dd0f06)))) (q (q (q (w 0x44c47441878746 0x26243318d3d0276 0x8f44488e650a82 0xebc141830f0da2) (w 0x69c0b085230762 0x6840c3810b186a 0xb5c048862f03ba 0xb541de865111e2)) (q (w 0x34c16882d905a6 0x2ce4001823700b2 0x84470140d3803e 0x8dc04880d30217) (w 0x2fec59c8003003e 0x289c1f840d380b2 0x19cc35c87010516 0xf3c0b5816d181a))) (q (q (w 0x117406f82d30216 0x6a45688529021a 0x24a43818985034e 0x194437186e9120e) (w 0xe8c0ee836b077e 0x1640698bfb0122 0xc00f8237099e 0x7741b7401f9672)) (q (w 0x8dc00f8b390122 0xc546ac40038006 0xc4ae401f86f2 0x16633189e88007) (w 0x1f72001c00315a9 0x37e44c80d38a8a 0x872085c66318c5 0x2b9c463411383ce)))))) (q (q (q (q (q (w 0x329c2e18e5d0b8e 0x190a09dc61f15ee 0x172c6df8b830bd6 0x187c57b8ca71cba) (w 0x39940b5ccdf1336 0x5b6041877b00fa 0x14b426a84550a99 0x1b540cd8715130a)) (q (w 0x3f4635834f00c6 0xebc1d881bd061e 0x8740f387bd02ee 0x5b446584fb06d6) (w 0x18459c87dd1156 0x1f400180df01a6 0x61e2e0845882db 0x1d0423a8a0f0e06))) (q (q (w 0xc845d1813b118e 0x190c01d87510b1e 0x11345c18e0b1526 0x187c57b8de10b86) (w 0x4ee4cd88c51cca 0x25dc108cacb0529 0x18dc1a7861701fa 0xac435e891f0cee)) (q (w 0xebc1d8830f0506 0x7bc3de877b02ee 0x13ec1b5821d03ce 0x1f74455813b1196) (w 0x2ce406f884702da 0x7bc3b440df8006 0x5ac6ec813b83ce 0x381c0bb8e6706c6)))) (q (q (q (w 0x337c6538e5d1746 0x2bdc30f854500c2 0x39720b5cde10a5a 0x5ac0dc83af1c0e) (w 0x3404708816b95ee 0x44a0b6c00301be 0x23d43e284fb06d6 0x5dc3288113916a)) (q (w 0x3044c28bb8846f 0xd3c0a2852d0daa 0x18c0ca819b0f06 0x44c04184fb06d6) (w 0x3a2c45a88f50e5e 0x6f407e811b0ca2 0x1e0a031c54500fa 0x7bc07e89770422))) (q (q (w 0x18dc10e834f0c2e 0x22d447a84fb06d6 0x1af448f86770ca2 0xc3c14180630562) (w 0x8dc1d783b1184e 0x18459c80df1a02 0x37c708816d0006 0x18e4ae80df17f6)) (q (w 0x86a06fc16b1cc9 0x2064089c55b04aa 0x2a1c1d789cd02fa 0x4747328145863a) (w 0x25740018d0302d7 0x150c681406380c6 0x66e239873082db 0x18e001816d00c5))))) (q (q (q (q (w 0x6e38189af0035 0x2572108c0031a05 0x18e206fc21101be 0x115a10ec36b09f6) (w 0x17dc2ba846f0b7a 0x1b4c2c787050e6e 0x8f41f689691276 0x1caa11bc36b0cc6)) (q (w 0x13242a681570f5e 0x11bc32e852d0982 0x168c1f385f70c4a 0x8dc461823b9bea) (w 0xc3c18c8751008a 0xdac27d80591aaa 0x2314465877b01b6 0x8de732899b0cc6))) (q (q (w 0x1344237852508ad 0x163c38287150bee 0x25a449d86d30daa 0xdac331823d07da) (w 0x9ac11d88e884d7 0xc3c18c8419008a 0xdac27d80591aaa 0x194447a878301b6)) (q (w 0x39944cd8663046e 0x3a2c1a488250cf2 0x151416b82d905a2 0x37c4ae80611672) (w 0x15d2030c21100c6 0x5ac4ae406387da 0x5b400180611a06 0x14b473a40038006)))) (q (q (q (w 0x276c1924061930e 0x1d440068009001e 0x3c39440db9ac6 0x1ea06fc00d0012) (w 0x17d406480c700be 0xe542d3864480bf 0x24007871e80f7 0x222c4a0416b801a)) (q (w 0x25720b6c8bf100a 0xc56a42118746 0x1db440c40039d1e 0x1f423242378c2a) (w 0x149c2a681ab08de 0x135463983e90a3e 0x44433d8715130a 0x17d417e87748477))) (q (q (w 0x9ae331846f08ee 0xeb4145c30f06a5 0xa7e0e887b48533 0x11d444085c704d5) (w 0xab60bd87fa84d7 0x365a186c1f90791 0xa845c643258542 0x2f6c18087508657)) (q (w 0x5a458c43339336 0x3c40c4347886a 0x7440b343658ea2 0x22643ee87bd0122) (w 0x263461a436790be 0x9b42c3436f8a62 0x76c3b4437184f2 0x20c0a8437583a2))))))) (q (q (q (q (q (q (w 0x23a43c188b5077b 0x1dec1de88aa879f 0x20941e786511186 0x98c58743bd8a86) (w 0x1e0c131c23d03b6 0xf3e42888e90fce 0x230c42382630ef5 0x31bc1e786510fba)) (q (w 0x98e7128e8b077a 0x95c216802f02ad 0x2dd438e86410b72 0x5844f9860704c6) (w 0xa941d883ad0cb6 0x24344c982f90542 0xe3c1c4897f05a2 0xf241e583630726))) (q (q (w 0x3552131cb390cc6 0xef618082fb0ea2 0x35721e7c2fb016a 0xf1c4bf85c71d0e) (w 0xf4e4cd8663079e 0x33cc2e085211189 0x1c0c4c282b118f2 0x1d2c3a087490cfa)) (q (w 0x23a432888c287b3 0xf642f3859107d7 0xf661a48e8b1812 0x19f438181870561) (w 0xf620c3c72b0e42 0x2ce40fc8c6f0392 0xf1c5d382d11c4a 0x2574131820307a6)))) (q (q (q (w 0xdc21f8c0031cca 0x355466d83090c0e 0x95c38e43718cc6 0xa9432d860701b2) (w 0xdc411389c71c4e 0x198c1e383f11cce 0x80c1e981f903fe 0xc732895d04c6)) (q (w 0xd2416d8e9686e3 0xf667128c6f07b2 0x13b21f8cd890fd1 0x116c5ba83e90c0a) (w 0x1c841ed87030b72 0x14b431285510a7e 0x1036331865f0cb6 0x1974276852d13c1))) (q (q (w 0x95c38e86070c16 0x103401d8e0701b2 0x1ee2206c99b0cc6 0x10346cc87d906de) (w 0x5244bf83d90a8e 0xe4c1c7838902a6 0x31bc1e98e2506e2 0x7240ff820303f2)) (q (w 0x25747328b3904c6 0x1d4440c42638006 0xd962a1836486e3 0xd921b3cc3506cd) (w 0x8c41e743659ac6 0x21821e9c389078e 0x98c56a43d98ca6 0x10361a388bc84c7))))) (q (q (q (q (w 0x19720b2c00f02c9 0xc22207c62714fe 0x197a209c229045a 0x10ee4c2842d8f6e) (w 0xdd61ba8c390ed5 0xc3222ac26d06bd 0xc4c6aa430d86fe 0xf1c4cd82fb077a)) (q (w 0xc131837f077b 0x4942a3447d92ba 0x12161bf83c903f2 0x14b43ec8cf30fd1) (w 0x26140b0865f034e 0x1b0471382a50cf6 0x8d413682b31aca 0x31bc242835d06be))) (q (q (w 0xb440e4820303f2 0x2ce41e3899b0792 0x2574001826306fe 0xef4430447d88fa) (w 0x2344001837f0ca6 0x12761e38002890b 0x308417c8c230a19 0x73420644a78406)) (q (w 0x1f7c24e84a70efa 0x234c55b830d0f7e 0x11f444d88d1090a 0x98e001826306fe) (w 0x1eca07bc0f70ee5 0x2552186c16706ce 0x1c842a8852d1492 0xd9e3518907140e)))) (q (q (q (w 0x1aea206c1f90795 0xec446682830b86 0xd9c0d381611d26 0x12160e687be88fb) (w 0x385a24ec1d10b61 0x129e423877b03b6 0x7fc55b890d12fd 0x151468080d28963)) (q (w 0xd8c0e48e828993 0x2541e383cb0b8e 0x399427d83d3079e 0x12c4143899b1812) (w 0xc4ae82630a8a 0x2b5413185410cf2 0x1dc411d877a879f 0x26142a684810ed6))) (q (q (w 0x19e427d86370eb6 0x34a430b83491812 0x58c1d8865b0a5a 0xa8415282f91326) (w 0x2adc6e9836312fe 0x15142a081ff1a5e 0xc24209832a8477 0x399c1e483c70406)) (q (w 0x189c66d432b8726 0x1f12258c22d07a7 0x12763288851093a 0x3a0c3bd82db1ced) (w 0xf1c1e583630406 0x14b425344f589f6 0x13d415282f90cbe 0x13ec24e87bd03a2)))))) (q (q (q (q (q (w 0x132460483491672 0x399425880950cf2 0x15142a0823b0656 0x2574001899b04c6) (w 0xdba11dcad5079e 0x34a195c48100fe 0x2152069c5450fd6 0x127632680570222)) (q (w 0x1dec365848108f9 0x23dc069849d08fb 0x13cc02a854506ea 0x2adc2a08e67170e) (w 0x1e2224ec3c705a2 0x15c1b384fb0902 0xf5c70f81111c42 0x13242a0854506ea))) (q (q (w 0x11f446343d79672 0xcac3bc447d86ea 0xf5c3dd84a7916e 0x9e424e84c908fa) (w 0x25741e382d10602 0x2adc1ba8b390a82 0xc11d8c8b071e 0x8ee56a82630a8a)) (q (w 0x15043ea83b901a5 0x602069c54506fe 0x39921dcc3af139a 0x25444ae43d79cce) (w 0x196c1eb849d949e 0xa84209837f156e 0xf3c1e38309054a 0x8ec1bf83c90406)))) (q (q (q (w 0x129c45543cf8006 0xf5e41587bb0fb6 0x129e180837f078d 0x13d600183cf0476) (w 0x59e4ca893302cd 0x345c27cc14b06bd 0xf1c1e4827904da 0xcac434450986fe)) (q (w 0xcae32a87730f66 0x1dec36584fb02cd 0xcac42f88c71196 0x6620b3c54506ea) (w 0x11f41af86cf01fa 0xf1c38482d104da 0x34c28481671406 0x2adc64583750a82))) (q (q (w 0x8ec1e7854506fe 0x2ce413184f50006 0x322c1ba84f507ae 0x98c2a28541079e) (w 0xc11d837f156e 0x23545b6886081a7 0xacc11a864d0caa 0x1afc25388d311fa)) (q (w 0x1fc0e68c350d46 0x22f41e78c8b0efa 0xdfc55b87bf0fbe 0x34c41780030476) (w 0x1972001c2630a8a 0x59e31580d39c6a 0x6660ee81d70f29 0x8ee3cd86550f25))))) (q (q (q (q (w 0x98e4cd8d5d0189 0xcae0ee81ed0f19 0x1e6c3c98b370f19 0x5dc50b43cf8f2e) (w 0x187c71a8de087af 0x1e6c32687a688fb 0x198c5cb8af2894f 0x41427e805689eb)) (q (w 0x1e540cc887300af 0xaa400188750fae 0x24cc4ac45098a82 0x1b2c3bd88c70352) (w 0x150402a84fd00ae 0x149408280548a4b 0xaa4001854108fa 0xf2423e8201094e))) (q (q (w 0xaa4001838115be 0x355c40140558a82 0x197c32e85c70c4e 0x153c4ac852d116e) (w 0x69c125885c8a4b 0x1494395894912be 0xdc2125c77900fe 0xddc1b8c00f1ac6)) (q (w 0xf2c1e482f905fe 0x12ac71745258402 0x154c2a7847f087e 0x2c940d489070e42) (w 0x222c08286cb0ef6 0x3400488068957 0xbfc1bb8549801e 0x8041e583c905f2)))) (q (q (q (w 0x15c46088cb0956 0x149412544ab8306 0x22ac73188b11156 0xaa40018d190956) (w 0x1e6c32887a28497 0x92c15480030957 0x156264854100aa 0x75c3b382f90f3d)) (q (w 0xddc264824b83b6 0x7241e583c904ea 0x156154800300aa 0xbfc17c816702c9) (w 0x59e5b983c9040a 0x14964658e290f95 0xebc4e68d5306b9 0xf1c1e482051aea))) (q (q (w 0x399418e803a8a9b 0x14961f185251d06 0x149425581050cf1 0x15341b1837706fa) (w 0x14961f18d1912ba 0xc292838102cd 0x1541f185410552 0x7443c541678992)) (q (w 0x7843d5452583ae 0x59c292c5250f1a 0x156154800300aa 0xf241e383050409) (w 0x15c64cd816482cf 0x376a0b5c8df02d5 0x154284457585f6 0x14261f688ea80ab)))))))) (q (q (q (q (q (q (q (w 0x3a2c0488ac10691 0x243442282048b3b 0x1e5c28388a88b63 0x11d41b78cb88b7f) (w 0x32dc48b85bf0122 0x5842d8859d0b83 0xaa400185c9012a 0x16761be837707c6)) (q (w 0x25522d8c6d910b5 0x1c842a7855308ea 0x16c4048830d120e 0x14b46ae84988bc7) (w 0xc3448387210a9e 0xf8c2f185b10122 0x23d428387a28933 0x178e65c86510b63))) (q (q (w 0xaa4001859d0932 0x12661be83770a8e 0x38a445380fd168d 0x16763dc8d990c9a) (w 0x11d42f5c9550a9d 0xc3448383670e42 0x5942e0859d0122 0x81416882f905fe)) (q (w 0x59c1e483c70a9a 0x151c1f182a90006 0x142c62a430d8932 0x18ac58b865d0cb6) (w 0x81417c82ff02ca 0xe041f183c9078e 0xaa40018547061a 0xaa400185251a06)))) (q (q (q (w 0xd9e712892e861b 0x12664c982011c49 0x197c01d8d6504c6 0x1c842a785530a5a) (w 0x3a2c04881a7120e 0x98e2e481611336 0xec1ab855d09d9 0x14b41f4865f0cba)) (q (w 0x266c23a8cf308b6 0x35740c6890c8077 0x15366cb83ac8a17 0x245c285855d8ea2) (w 0x241c38287210076 0x16fc04881a70d46 0x17240b0826309e6 0xddc15480031336))) (q (q (w 0x126201dc37d0702 0x98e2a785530a5a 0x98a24cc2011849 0x69c48387210aea) (w 0x36640b7849918de 0x198c44f8d9b10b6 0x1dcc59b877a8a17 0x166410682408aeb)) (q (w 0x90616d85e70566 0x16764348b37118d 0x21b2120c92d0481 0x167412088cb02de) (w 0x40402d83d10aea 0x6a40d3845901fe 0x25243818a07079e 0x1cac39087250cfa))))) (q (q (q (q (w 0xc24c82631c4a 0x1522080c0910552 0x252459b816f9182 0x5ac23a85530e56) (w 0x151c28581010fee 0x171c17d8a2e8203 0x5ae33181630932 0x9063fb865502dd)) (q (w 0x21b2080c10102d6 0x16fc1e78b370a0e 0x10d42d842639972 0x12640b58e2508b2) (w 0x141c47343cf8b7e 0x1a8c38283cf0f3e 0x16fc65c809104c6 0xdf42a3803b0202))) (q (q (w 0xd141b183770702 0xee18682a90006 0x389c080c18d0cbd 0xf244cd8165054a) (w 0x37dc1594263878e 0x10b21e7c67d1292 0x5ac1e8c2a51c4a 0x1e242838766885b)) (q (w 0x153c2a885bf08ee 0x189c1de8d9e8a17 0x15c4285852d0cba 0xaa40018309050e) (w 0xf24100872b085a 0x30fc48b43bd878e 0x13cc29686490cbe 0x9e471285530aa2)))) (q (q (q (w 0x1cac3a583bd0602 0x8041688c6f079e 0xc01d83c9078e 0x92a01dc30d0552) (w 0xf241e5837706fa 0xaa4001803b0392 0x1fa46748c1c8077 0x5ac28387dd18de)) (q (w 0xdf464687ed0932 0x1e3418683770702 0xec3ec82a90006 0x1cac33e87d08497) (w 0x1f8c0b28263085a 0xf1c16883c90402 0xef62c88be284c7 0x162c3f687e50a0e))) (q (q (w 0x198c27084e70c92 0x9b413c854706be 0x1e344b087e904c6 0x1dac1e382d10006) (w 0x87a131c3c90402 0x99421e80710d0a 0x2dc22c805d0536 0x1c0c15982b10172)) (q (w 0x1cac390867d0d16 0xa1c3f685070aa6 0x11dc13183290826 0x8041688c6f0ed6) (w 0x60c12583c9078e 0xaa4001878d061a 0xec3ec87e10f9a 0xdf417c8c8c80bb)))))) (q (q (q (q (q (w 0xf241e5876b06ee 0x1e3402e81c903d6 0xee15480030076 0x1c0c22c8e9d10e9) (w 0x378447d405d8e42 0x9ac02e85510a5a 0xc0cc8c910742 0x2a1c42c40718552)) (q (w 0x6a44af888301fa 0x2de39589490c9a 0x198c237847514ad 0x154c05b88748497) (w 0x9f444285070496 0x1e541c2827504de 0x2de15480030332 0x2524131c95f10b1))) (q (q (w 0x153c43a872b04e2 0x1974442852d0a0e 0x2dc038834106f6 0x66463d879510e2) (w 0xc02a803b0fae 0x187c47d40718552 0x14b4283865d110a 0x9ac02e85510aa6)) (q (w 0x66463d879510e2 0xc02a803b0fae 0x98c43a405d8552 0x2de0d381611726) (w 0x19743138cef1b3d 0x2212131c54f0a5a 0x98c279850717d2 0x1e5405b89070e42)))) (q (q (q (w 0xec3eb819918f6 0x1c4154800300aa 0xad44a68858816f 0xd7c43a823512be) (w 0x6a40d380fd02c2 0x35a131c67d1292 0x21fc1f384a90ca2 0xc0c12580590b5e)) (q (w 0x11dc23988810eea 0x154c2a7847108ea 0x21e4437887b10e2 0x16600187d70332) (w 0x141c44289c511f5 0x98c395805909e6 0x1c402e80b71922 0x66463d87950306))) (q (q (w 0xc02a803b0fae 0xdbc43a40598552 0xc0cc826b00bb 0x9fc02f40718552) (w 0x22043ba83030496 0x198c237847508ee 0x1c405b8c9100ba 0x66402c87b5040e)) (q (w 0xec3eb887118f6 0xee154800300aa 0xa0c152849d0cb5 0x1cac33e82d10562) (w 0x5bc328841880ab 0x290a02ac05500b3 0x5ac15287891c4a 0x15404180590932))))) (q (q (q (q (w 0xf2c1b183811a32 0xaa400181f51a92 0xf2a02cc5450a86 0x6c40a2805d9b0e) (w 0x150c4ae85c9036e 0x357c67e865e80bf 0x198c2e38ba305f6 0x1641c0805f00e3)) (q (w 0x2de17c8a7480bf 0xf1c0d982d11875 0x1cac33e805f0792 0x5161b28da480bf) (w 0x17c05b80831d2d 0x16602c83e3028a 0x15140fa842d0795 0x38942a9405f816e))) (q (q (w 0x2dca038cd1900e2 0x1c41c08adf07a2 0x15142a180b700be 0x26a41b28e1080bf) (w 0x200c27e854f0a5a 0x16402f879f02de 0x3a2c2a182a90006 0xc4c6cf40598a8a)) (q (w 0x103c1e481b306ba 0x1662a1805906ee 0x17e4cd8d650a99 0xf241e381b308a9) (w 0x7ec569407186fa 0x1660388058828b 0xe0402a808301ed 0x7ac3bc405586ee)))) (q (q (q (w 0x2c244c940718f32 0x1420d9c3091c4a 0x5ac3cf81eb0efe 0x34641bb80550366) (w 0xf2c15480030702 0xbe412040518392 0x15141bb854300a2 0x14602c81c90796)) (q (w 0x1dda02ac1770b91 0x1e5c6cd81eb0932 0xaa4001805500a2 0xe041bb80590a8a) (w 0x1e2c0f5876880a3 0x78406f40558c7a 0xf8c02a80b70f3e 0xaa4001837700a2))) (q (q (w 0x1640e483c900b2 0x35240a2805480a3 0xc02c805106fa 0xee01d8e8f0552) (w 0x15442df8475122d 0x7ac3c640518a9e 0x75c3b3405583b6 0x262a02ac0550ed6)) (q (w 0x20c3bd405986fa 0x32fc45040df9132 0x1e5c4548777114a 0x5ae07e8c7c828b) (w 0x6ce17c82fb1c49 0x276a103cc5b0ea1 0x8b46af42418ea2 0x98e0148a868497))))))) (q (q (q (q (q (q (w 0x153c6db852d19a1 0x241c24a8721154e 0x5840358aa5163a 0xc743328951075e) (w 0x365a132c4fd03ae 0x92c6b283ad13fe 0x3992135c99b050e 0xeec01d895d04ca)) (q (w 0x9c62c0855a84cb 0xa6e09581330435 0xc365bb825513a5 0xd9604884751bf9) (w 0x1622189c31313fd 0x274c2018b530c82 0xec418d83550522 0xff427743cf875e))) (q (q (w 0x17e44b58b9c87a3 0x29ea1fec5c705f6 0xff4207c7510012 0xa1c65d8cd5169e) (w 0x3621fec6650b9e 0x171c32f842d831a 0x1ac10b8295121a 0x2a9c1d683af0ec6)) (q (w 0x173c66a895d063a 0xeec01d82a90cca 0x340048d66887b 0x11c621e8d9e88ab) (w 0x11c4135cd5704d5 0x183221ec2a9087a 0x15ec2bb835f0976 0x11c630f8d3f138a)))) (q (q (q (w 0x10742bf8b490a39 0x336a239c4eb09e2 0x107428e449d97de 0x299225dc4eb09e2) (w 0x147449283db086e 0x152600283ff1882 0x15c651d8d510c59 0x95410a8b650975)) (q (w 0x3f40488a87112e 0x1cac4a481a5034e 0x197c57b852d0a9e 0xec3328d911956) (w 0xebc03581610776 0x1cb22bac951063a 0x141c68c8bc11702 0x36442ba8af709e6))) (q (q (w 0x75c09f82a90bb6 0x1ac1dd803b0cca 0x15d64a8831d075e 0x197c1e5842d042d) (w 0xa8c1508763085b 0x17542ad8295154e 0x25441d7806b0aea 0xec1548665063a)) (q (w 0x257421e82650776 0x15c46bf865c84cb 0x40608083b0887b 0xd741af826d1ac9) (w 0x103a2bac99b078e 0x994732440f86fa 0x30122bdc7d504cb 0xebc1d6835d01ca))))) (q (q (q (q (w 0x33ec18e80e59af2 0x16c6132857b0b3b 0x185c1e581c9125d 0x36c44a88ca90542) (w 0x1f6423a86650fda 0x341c41087e91752 0x3b421645bf8fce 0x2a9c1d782a10546)) (q (w 0x10b618e8db112a2 0x1f9c2df855b1a0e 0xdf43f68c8d0a0e 0x16c41b183770702) (w 0xeec01d82650af6 0x15ee152830884cb 0x2e122d8c5911469 0x27145d38d4109f2))) (q (q (w 0x144c54644f986fe 0x187c27c85770a2a 0x13e61bf8d3f138a 0x199228ac4fb13b9) (w 0x13e61bf8adf09f2 0x365a2dfc96f0561 0x2ba42c08b4d138e 0x199418e8b6d12a2)) (q (w 0x4022e0c3c71336 0x9ac184857b0542 0xf2410283c70b82 0x2db413284a68203) (w 0xec154810104da 0x4064ae83c70776 0xec15485c11cc9 0x361a135c95d0776)))) (q (q (q (w 0xf242ba814b1a2e 0x2db413c82270452 0x9ac180810104da 0x1e7a080c95d078e) (w 0x80c17c82ff0626 0xaa41e383c90202 0x16fa080c95d04ca 0xa0c3d2816105b6)) (q (w 0x25442168cd5075e 0x52e03f8665063a 0x52c135c64b0f4d 0x1e8c1dd803b03b6) (w 0x25741be83770f3e 0x52e132810106fe 0x14b43cb816b150d 0x1e9432f8ba90b02))) (q (q (w 0x10b466a82a30ab6 0x1494135866512a2 0x1e8c0a587670932 0xddc1bf837d0f3e) (w 0x9941dd803b0202 0xdfc2ce410192ba 0x4044ae82650f1a 0x52e30585888203)) (q (w 0x1940588bd113a5 0x1c12d8cac8163 0x5ac62981c482d7 0x2940e3425b8262) (w 0x9ae2228d2884cb 0x1dba253c3430dfd 0xd1471e459d8552 0x17260bd8cce8b83)))))) (q (q (q (q (q (w 0x37d22f3c5d31ae5 0x7c46e545ef8b9e 0x180e2ec8e1a8c03 0x2a0a27ac5a709e9) (w 0x1764623462183e6 0x18f607389188c5b 0x3442320c66319d9 0x222c52e464b8836)) (q (w 0x194e4458e2e8c9b 0x2dea0e6c1cd068d 0x150c12d4347845e 0x7e42a1898084b7) (w 0x199e2e78da28cab 0xdba1a3c2fd068d 0x11dc22c436f83a2 0x4b409382168d0b))) (q (q (w 0x6bc5e68c4e824f 0x2ac2ed46898262 0x19c18d83cf13a6 0xec433283af1532) (w 0x1da21e7c9670262 0x365a345c77b0a62 0x104c6c3468f8546 0x1a6e2098d388d2f)) (q (w 0x5f41b082711031 0x1a7e18e83af035a 0xeec01d866512ba 0xa52353ce650202) (w 0xf2c66986af8542 0x3994353895d12a2 0xaa41dd803b0202 0xf3617f83cc8d4f)))) (q (q (q (w 0x35fa35bc3770791 0xf1c22683cf09ba 0x1a5c64783d50cba 0x266c34d81310ae2) (w 0x9542a485da879f 0x1ac655817d13a6 0xc745438951075e 0x7ec0988665079e)) (q (w 0x4044ae83cf83f2 0x1a9c1dd803b0552 0x266c207857489bb 0x89c1fe824a881f) (w 0x266c1898821081e 0x4c426e895d081f 0xeec01d86a70202 0x1a2471344dd8552))) (q (q (w 0xd7c1ae85750636 0x118433245498262 0x3bc4b38ccd09e2 0xc9c003800b01d6) (w 0x4c41c0835d0a92 0xc9e0fd82870d36 0xc9c33284711a81 0x13741c0828706be)) (q (w 0x4c41dd803b0552 0x2cba193c1010d4e 0xf241e582a51996 0x4a635b8c8f0252) (w 0x96c629837d0ec9 0x3a230c131038a 0xf341bf84bb07ca 0x2c43b280ed016e))))) (q (q (q (q (w 0x4a42308b6b061a 0x7040e280650d6e 0x36144e940b18262 0x7040e280650eca) (w 0x15ec1e541298262 0xac1b086090cb6 0x19466589d310c6 0xdf409881c1038a)) (q (w 0x11cc0b541c58252 0x2c433281c50946 0x4a41bf837d0262 0xdf4410825a8163) (w 0x266c1fe416b8252 0x4c4058840f02d6 0x4a41c0812906fa 0xec08086a7064e))) (q (q (w 0x17e201dc3bb0552 0xec72f40b18b1e 0x199434f806c8253 0x1f92098c03b0252) (w 0xec3ef416b9b1e 0xccc52341318262 0xec41d7868f0546 0x2a920e2cc8f1336)) (q (w 0x34643ce86371256 0x185c4e3836306fe 0x1ac6548161052a 0x235c18e8951075e) (w 0xaa446883d9115a 0x4a433281310392 0x13e423e41318076 0x4a609883810252)))) (q (q (q (w 0xeb4618817b0431 0x1adc02e41318762 0x164286405d8252 0x1adc01d805d121a) (w 0x1760948bb70252 0x96e45a85010f45 0xc36094837d0791 0x25441e582a100bd)) (q (w 0xec03643278d6e 0x4a418683270667 0x1d0c319405d80ba 0x175c38e412999ea) (w 0x14043d0430d84a2 0x109c02543cd9166 0x1df424287de87b3 0x72c3df437586ea))) (q (q (w 0x23ac16d87808397 0xff602e8b3887cb 0xeb41ab8d7d0879 0x89c1e385cb0d1e) (w 0x7145ed8c8f1b0e 0xff40e2c99b0626 0x10b41e7869e86af 0x156c14a8227064e)) (q (w 0xc744a883af00d6 0x17a1abc3570cca 0x92e6ab824b0626 0x10b4096840f0d3d) (w 0x1ac14a8763042e 0xc9c2ad83af0c2a 0x92c332831d12a2 0x17a096c3571aae))))))))) (q (q (q (q (q (q (q (q (w 0x2d34161828d15e2 0x199418e89510ab6 0x2ce202fc12d1cca 0x17c4ae412d8666) (w 0x1f7c1de876a80bf 0x10cc566424b8fda 0x162433a86f707d2 0x16642cb861b0c32)) (q (w 0x178449783550b1e 0x20e41b183ad08ea 0x20d4504882f1052 0x20c43f78827106e) (w 0xf1c14b82a31076 0x361c5ed805d0b86 0xc4c1ea81c5191e 0x13c202ec05f1752))) (q (q (w 0x10b42bf829b0c0a 0xa5465483fd079e 0xc744a883af00d6 0x72402f866500ba) (w 0xdf4193405d825a 0x1adc1e583c91b0e 0x32f402e812d038b 0x17602f882100be)) (q (w 0xeb202fc31b1b15 0x365a14bc35b056e 0x359414b42b7851a 0xc4e18f8d8a852f) (w 0x4ac30884c30975 0xcce2518bc1063e 0xd560cc832b0fad 0x33120f5c1eb0ee9)))) (q (q (q (w 0x1e4a1abcc9503de 0x2a1a1dec85903da 0x270a1e7c31d14f2 0x4944e943fd83ee) (w 0x109e04e8ac8881f 0xc6e18d8a79171d 0x7443da81790559 0x3992156cc990fae)) (q (w 0x5dc394442d92a2 0x7ac3ca443d82fa 0xa7e14f87d683d7 0x11b2230ce550765) (w 0x1284308446d8bb2 0x103e207878e88e3 0x11f610c82170765 0x884112813f0741))) (q (q (w 0x1eaa207c40f0316 0xa7e14f81e703ba 0x121643881dd0fb1 0x128643e81dd0fc9) (w 0x12ee0ac8a2102a9 0x5e426ec1dd0dc1 0x1fea278c29f055a 0x20441f344dd89ba)) (q (w 0x25722a4cb7909f3 0x17e22b8ce651516 0x10840ad457588de 0x327c438441d883a) (w 0x16bc024842e8843 0x166624184628093 0x1e22f0c40f1305 0x1ac4a840798416))))) (q (q (q (q (w 0x3ac07686148c33 0x7bc0f687668c37 0x1a5e0ee8c908d13 0xab40bf81e70879) (w 0xa7c0bd84f0855b 0x1ed40f28774887b 0x9d415b413b8276 0x11c215bc2cd059e)) (q (w 0x128c30a44718c4a 0xe8218fc31f09e3 0x8640c58361023a 0x62e1128221042a) (w 0x8962b385690be1 0xf5410d829b163d 0x17062e08de88537 0x109a34dc2fb1b2d))) (q (q (w 0x46c516411f823e 0x854110871c8d3f 0x1a9e636821b18da 0x191c5498a710c1d) (w 0x12f426386128d6f 0x1ae61498ac68c27 0x1f7a35dca23107d 0x15602a879d03a6)) (q (w 0x21fa0e9c4851135 0x21d2242c8d103ba 0x7543ce46c183ba 0x21c40f787768d97) (w 0x7bc3c146cf9136 0x1b0636087dc8da3 0x1ef236cc4850fcd 0x1e8a36dc7dd039e)))) (q (q (q (w 0x242a36fc87f03da 0x2342376ccc90206 0x7a43be46d18da2 0x22f20f4c6890f3a) (w 0x263458746898d82 0xbf40b746ef88ee 0x11243ab43038606 0x1bfe6d68a728df7)) (q (w 0x1832380c54316e1 0x13a4384c6430af2 0x1c361fd895a8e17 0x22f236fc6df11a1) (w 0x1c3e43a87bd03ce 0x21dc3df81cf0fbd 0x36f432d41cf853e 0xc346b183610c0e))) (q (q (w 0x7c092844104a2 0x269c0d2401f8006 0x27e42718584824b 0xa7e33185650ace) (w 0x2ed2186c073100d 0x11d43f4444187b6 0x79c3de45678fb2 0x8d401a471f90ea)) (q (w 0x7ac43b47298132 0x1c2427641e983d2 0x16dc58385f883d7 0x1cb617d85f88e13) (w 0x39c55786570c21 0x162c017813504ae 0x198c2d083f909da 0x15212bc0030a86)))))) (q (q (q (q (q (w 0xf0a398c1c914b6 0x171c39647399802 0x1d0e4cd8b348e5b 0x1dc23abc1691735) (w 0x1d423b1c781047a 0x2bfa3b2c319051a 0x2c4c672476988ee 0x1dbe5ae8be68edb)) (q (w 0x1d961d88765075d 0x2a1a3b9c2531829 0x85a3bfc2550266 0x2544545806b02f2) (w 0x5dc2a18a108f0f 0x1e3e0fa8dc68f17 0x16323c9c1790435 0x1e7e2eb840304a6))) (q (q (w 0x25940bc82170759 0x1dbe5ae876f02f3 0xeb41d8817b12c9 0x1e4e0bd87928f4f) (w 0x320bcc17b02f1 0x5e45f345c98b92 0x1eae0818e3e82f3 0x1ebe42987e90f4a)) (q (w 0x1da23d9c1ff0739 0x150c3c7476983b6 0x1ed614982168f1f 0x2c8a3dbc18d0795) (w 0xdac54247c185a2 0x12f42608ae28f87 0x1f2663782b08f8f 0x1f2e25e84c71b69)))) (q (q (q (w 0x214a3e6c63d042d 0x364a3e8c8eb047a 0x12f42638b9f1526 0x33cc07e8b108fab) (w 0x1bba3f0c47518fa 0x1da63b481db0a52 0x38fa3f1c65111d1 0x1db430a47eb934e)) (q (w 0x1fce34886e48fdf 0x19ca3fbc5431041 0x1bdc043808d0212 0x140c2828c35034a) (w 0x1f9c468890702d2 0x1944371881311b2 0x1bec49082d10786 0xdac21c8449089a))) (q (q (w 0x4340848b50811b 0x69461a819b0aa2 0x1b8c3748907130a 0x2441b7419b82d2) (w 0x17dc362846f05ca 0x106412f85a30d56 0xefc1db83b51746 0x1e0c738819b0786)) (q (w 0x1f9c46881690dde 0xc64328881311b2 0x14fc25484c708e2 0x1fdc2e785dd011a) (w 0x39f41b5852d1bba 0x73c4cd8e8d1812 0x236745895d0fee 0xca423b83030ef5))))) (q (q (q (q (w 0x247c4c284b30aa2 0x1bd437286e90e9a 0x163c28285030786 0x1bec2f8892105a2) (w 0x14b421c8449089a 0x25920cdc8bf1116 0x100c18182e59a42 0x13ac276877b0006)) (q (w 0x8d407e84771972 0x25a41a785510a9e 0x1b8c374899d130a 0x232c1b588bd0b9e) (w 0x12ca181c319061e 0x1c8c282891f0b36 0x11bc30e8551125e 0x19d42fb873d0e9e))) (q (q (w 0x2e8c0b7825f0b46 0xefc16883b7076a 0x130418c83030786 0x12a425e84c708e2) (w 0x22f41b5819b0a7e 0x20143de88cb10ea 0x73c745808d117e 0x14b42ee85cf0fee)) (q (w 0x2362b6895d0bf6 0x1944478898711a1 0x32f459c419b86d6 0xc0e2a1852d0336) (w 0x19443e281e711a1 0x32f441643038606 0x231c45e81e7130e 0x30241b583030f7a)))) (q (q (q (w 0x3a2c74785430a5a 0xed43364303811a 0xf0c1df82dd05c2 0x1cac04386eb1bae) (w 0x11d46798b5506de 0x1f143f388f102d2 0x125c328881311b2 0x73c7468c0906d6)) (q (w 0x127c0d343299bba 0x309c188816112d2 0xa4c36382170196 0x1dec591866d0ee6) (w 0xb8c16e82e1076a 0x1b5c1e183bf05a2 0x1cac2eb86eb1292 0xdac4c38cf3105a))) (q (q (w 0x21d43ee88c7117a 0x22fc40287bd1196 0x3a2c19481cf0bf6 0x844296808d0606) (w 0x1f0a046c82512ba 0x140c50c40b18162 0x153c047808901aa 0xacc4b483510b26)) (q (w 0x24a44ce87c3130a 0xf0c37186e50dd2 0x1cba044c36b047a 0x6bc04b80931792) (w 0x89c54e80c91532 0x17e42db878304fe 0x14b404482d105ae 0x113c22684490872))))))) (q (q (q (q (q (q (w 0x23d446c88131672 0x23e32888e910fe 0x32e3e281e710fd 0x125c04780d58ca2) (w 0x24c5e4847c811f 0x2a741448a99012e 0x16dc3bd827f044e 0x22416882d70bf2)) (q (w 0x21d446188bd03ce 0x22fc40287bd1196 0x377421c895d011e 0x13e42e98b391d16) (w 0x1124226899b0882 0x14b42ad8b490a7e 0x2c4350408f811a 0x8f40448c3505a2))) (q (q (w 0x1f143f388e90122 0x125c328881311b2 0xa12058cddd1812 0x1af41df82b5076a) (w 0x17e42c787c30dca 0xb4416a810d0212 0x24411e80890fd6 0x1f7446188bd06d6)) (q (w 0x20143de88c51196 0x73c74780b1117e 0x3a2c6ee8825011e 0x110427c85d31672) (w 0x112421c852d1336 0x156c5a4853f089a 0x47c3c14089811a 0x2ce449682e30f46)))) (q (q (q (w 0xdac0cd847518ba 0x21fc47488f10b22 0x150c24b865111ea 0x140c0b6408f8652) (w 0xefc31c83b50a0a 0xb7417086eb123e 0x33cc62e872b0e46 0x231c45e859106d6)) (q (w 0x1ef446588751186 0x32c24b408f811e 0x10e4047870f0ca2 0x3a2c2ad8b490a7e) (w 0x2094296808d0112 0x23608187ea8113 0x243c372823d0f85 0xdac4c38953119e))) (q (q (w 0x2c63e083c2811f 0x24a415980911a05 0x32e1b583c30dc6 0x30241b589870691) (w 0x14b4745882115aa 0x47e4128cbd1672 0x1b5c5198a4d0f01 0xc3c285872b0dd6)) (q (w 0x1e2c62183af03e6 0xdac59c852d02ee 0x324039817882db 0x1e8c0fe80470e1a) (w 0x3f4081878312d6 0x32c3f582d105ae 0x2ce43f388e9047a 0x3220bcc36b1ba2))))) (q (q (q (q (w 0x11c251870d061a 0x25ac6bf879b03fa 0xb5c07e81030ef6 0x8f406587eb05a2) (w 0x5e432888c30fba 0x14f41b58ad502da 0x374459c899b166a 0x47c0448e8b1812)) (q (w 0x24b43d1416d92ba 0x24b43cd417991d2 0x11d40bc86511186 0x288c6048ad50692) (w 0x14b404783488337 0x1c343b78b391812 0x14f40b68e8b0336 0x2244ae899b166a))) (q (q (w 0x340a047c825023e 0x1fb208fcad503ba 0x1f4a0b6c8d703ba 0x47a0cdc84903ba) (w 0x23c4ae81c91b8e 0x2bf2047ce8f0112 0x12c4004828d19e2 0x1e7c6c185a10b52)) (q (w 0x47e4cd876f04a6 0xb4416b85ef1d2d 0x7cc0658c0883e7 0x198c2d0858b046a) (w 0x1eba065c3f90a86 0x261c39581f39292 0x150c0658ad500a2 0xc74588251802)))) (q (q (q (w 0x1932065c11f1672 0x69c22c805b0a52 0x1cac39089490e06 0x2aa40848ad50aa2) (w 0xd8c3078d03061e 0x1f4140846f0cae 0x91402185f71682 0x242d782f11b82)) (q (w 0x198c108852d13fa 0x4c2ad8b5b0a86 0x194423a81788027 0x1ca43c140438692) (w 0x16443b487230f86 0x194447888e919e6 0x10c09180411a06 0xefa020c3fb06d6))) (q (q (w 0xb84375891f00de 0x3174395872305ba 0x230c463859119e6 0xdac02088bf100a) (w 0x60c0098ad51812 0x8440658e8b0ede 0x23c2a1899b166a 0x2094296895d0112)) (q (w 0x16e11e808c8083 0x1be3f388e90f46 0x230c3ee805b0f35 0x3a2c412806f0ca2) (w 0x10459c80031802 0x2cd42a1852d0196 0x2244ae808f1336 0x2d6c70a80088083)))))) (q (q (q (q (q (w 0x47c04c855b1c72 0x1be4cd86630ede 0xc19586cb0fbd 0x150c02081d900de) (w 0x2574047899b166a 0x226a020ce8f0112 0x32e4497406f828a 0x2b546048e250086)) (q (w 0xaec1e3836300de 0x2b8c0fd8609075a 0x15645ad851d1502 0x1952021c6170cca) (w 0x10a044c1f9057e 0x2d6c0448a810392 0x85a021c6650ab2 0xeb41d7829301b2))) (q (q (w 0xf2a044c4a30c12 0x3204046c3c702a6 0x2b8c30a851d0642 0x2d6c62b80430112) (w 0x32f46e885590f8e 0x2574020899b0cca 0x336c24e8ce28087 0x12ac2aa88248113)) (q (w 0x38940e4808f9812 0x185c3138a8103f6 0x20842968ad50112 0x218c0a583ac8197) (w 0x88c15085b90806 0x334c15e897f071e 0x19544e183cb0792 0x10441080cb03f2)))) (q (q (q (w 0xbec2ae40cb92ba 0x112422687090602 0x1f1c2ed8b5b0a7e 0x5164cd86650ab6) (w 0x23c395847503e5 0x2a040e48ad500a2 0x3a2c04486170c4e 0x24423a836e8297)) (q (w 0x19443e287e711e2 0x61c168808c83e7 0x11d467980910fc2 0x2b5446288c70fba) (w 0x23656a8e8b03e6 0x2340e48bbd06e9 0x51441080cb0296 0x10429680431672))) (q (q (w 0xd32021c44112ba 0xee2046caa910ca 0x1622065c4a30c12 0x1db409a842914c2) (w 0xebc303860908e6 0x189c540818d184e 0x20841fc86650112 0x25fc15087a6828b)) (q (w 0x7fc55b870d0796 0x2cd43c7853d028a 0x304c22d41459336 0x1c8436b8703011a) (w 0x340c56a850b0e56 0xfa4046cc6f1d16 0xf1c09a836309de 0x196c65485e9000a))))) (q (q (q (q (w 0x2a040e487ef0c12 0x1994187855b16b6 0x213a0a5cdd11672 0x18e44ba82b50ade) (w 0x12ac33e8949123e 0x142c39587231812 0x31bc6818ad5011a 0xc041e38363011b)) (q (w 0x2404214872d0ea2 0x374459c814b09e6 0x8040e4899b166a 0xc3c1d88283184e) (w 0x2d6c540818d075e 0x10c3c781450ab6 0x52e296804112ba 0x61e604836715a9))) (q (q (w 0xf1c3b6836309e6 0x22415d86170c12 0xec41d7814b0bb6 0x2a040e4818d0402) (w 0x156c5ad878f0cca 0x25740208043028a 0x25fc1508130828b 0x7fc55b870d0796)) (q (w 0x10c29e8b35028a 0x10e4ae80411336 0x115c0488d090fcd 0x154456a413188b6) (w 0x3a2c09887030e42 0x2f41f482cd1672 0x9bc5a1858b08de 0x11c418c87510b46)))) (q (q (q (w 0x8141e286fb0a7e 0xe7c4cd852d0392 0xbd405a40bd82ce 0xe7c05e83cb1502) (w 0x2f62a1866302ce 0x58422d81a70acd 0xadc1f483af00fa 0xa4c137858b12ca)) (q (w 0x2c8c3b9839d1b02 0x7244cd82f3078e 0x11d404741319502 0x1c0c0988b390f5e) (w 0x14439587211292 0x2b5430b81c9040a 0x12c40448e8b1502 0x2574020852d017a))) (q (q (w 0x14602185430cc6 0x2b5404784750691 0x112430b81c909f2 0x2d6c29f8c571502) (w 0x1442ad8e8b1692 0x2574020899b0a5a 0x14602184410cc6 0xbd405ecc8912fd)) (q (w 0xbb404a413193b2 0x2f41e3414585ce 0xc09884b1028a 0x2574020899b00a2) (w 0x14602185430cc6 0x1cc474580131049 0x10c2a1876f023e 0x266c0288b350306)))))))) (q (q (q (q (q (q (w 0x3302009c95d0082 0x196c12b868f0602 0xec418c86070c16 0x2cfc4cd818d1c66) (w 0x2a0448680b4817b 0x47e180869a816b 0xd8c56a85e30119 0xc64141811f078e)) (q (w 0x38cc05e83b1061e 0x2d40e4818d0402 0x150c29680131672 0x266c0288b350086) (w 0x23a009c95d0082 0x7241008ad51c4a 0x12c40448a810c2e 0x104028852d0026))) (q (q (w 0xc361897e8027 0x14400981ff156e 0x4e021804112ba 0x234c3be81cd0fbd) (w 0x10645e87bf11a2 0x10e62b84c10fa9 0x146009861f12ba 0x4c30f87c718ad)) (q (w 0x358c12040898882 0x1c2c25e8c56811b 0x187c02885130112 0x187c02140518026) (w 0x2bdc1528b228087 0xc5498095051a 0xf8c02185131c16 0x257402886630a86)))) (q (q (q (w 0x4d2021c0130c3e 0x1c2c0f5854301b2 0x110462b86ff097a 0xe4c34783b11862) (w 0x2df44e28a930716 0xa1c32d899b089a 0x4c30f895d0086 0x8640bd81948087)) (q (w 0x317c38681470292 0x198c591800280a3 0x276c35b832100a2 0x127466c855b054e) (w 0x16942d58df319b6 0x187c4cd8b7d0c86 0x1464cd8b350a7a 0x1a3c24e87b70761))) (q (q (w 0x190c2d580510716 0x2cd45be8df31522 0x10c29e8af71336 0x4e4ae80130c3e) (w 0x6046bc8c9714d9 0x2544035840f052a 0x374466a831f1516 0x186454540438cca)) (q (w 0x1dfc044c5e100a3 0x23e009895d099e 0x23c2ed824f0111 0x10c332831d099e) (w 0x29a2021c01312ba 0x45c18f829b0afe 0x1c00583330946 0x10e00986650086))))) (q (q (q (q (w 0xbac6c68def0129 0xe8418982228113 0xc73c8095139a 0x17c43bf85a30112) (w 0x1f2c18e86fb09f2 0x113422485430cc6 0x23e18e8ac28113 0x2f9c047812b0301)) (q (w 0x1dfc00f8e7900a2 0x1f2c29f844d0a86 0x2a2c0288180803f 0x22400f855b063e) (w 0x150c1f184410a7e 0x4c4ae87cb0086 0x29b4001870c803f 0x93c6bc83e7052a))) (q (q (w 0x1e1c4a8899b00a2 0xc743e5801f0a7a 0x4a00fc01312ba 0x13b2021c01f00ba) (w 0xdfc2ad85830a3a 0x17c095831f171e 0x315c22083b90196 0xc9a02fc7cb063a)) (q (w 0x17c71981c500b2 0xc7400f80430a86 0x86a00fc01312ba 0x128c626877f00a2) (w 0x31342ad861f1b6a 0x1662268af68087 0x4c00f804312b9 0x93c09582168027)))) (q (q (q (w 0xadc59c401f86c2 0x17e4d48ba48087 0x1f4a044c71509a9 0xd2047c64f0b82) (w 0x2444f6404f809e 0x210c63b87d8816b 0x31dc42740bd912e 0x1e42065c8b30fca)) (q (w 0x97208bc78d18ee 0xe2c643412b8056 0x1cc0cb41318722 0x51e3148af4828b) (w 0x191a0a4c5c519fd 0x69a0a5c37b1a3a 0x4cc5fc41679212 0x24422d41958a82))) (q (q (w 0x73662f85b4838b 0x305a0f5caab0785 0x37ac0d441f38ba6 0x502127c07f0483) (w 0x2ac212bc9530fe6 0x9fe58682a50b9e 0x692142c54107a1 0x33607f8141019a)) (q (w 0x2c9a07fc1930181 0xf020c9c6a1123e 0x1b8c15983c31d32 0x16fc35189070d7e) (w 0xa2616c8091034e 0x12d419c847b15d9 0x18dc2a9854f0b2e 0x1ba448f89850c72)))))) (q (q (w 0xdcc4a982570dca 0xa6e23a89de84af 0xaf630e86cd0621 0x330a15fc1f90381) (w 0x199216ec6a10cee 0xb6c48242e38006 0x15641a082b685e7 0x862181caa71b6a)) (w 0x186c603014e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,133605495595214),(11,1188999232510689289),(13,562165413741641321675455296180960576946210),(15,64986515114354248252702858),(16,67103352702715123545047175),(29,106115153797167),(32,8855148809893280743503),(33,589328374371474593180564963374),(36,4888595568657767060404891605606545),(39,4056972195766900522854823616430215),(40,133603213631627),(42,86871620321313),(43,3579078225696647274521),(44,136905506922701),(45,255039526444008785631066185753),(46,136354341593271),(47,9187573055922724569288),(48,279803768576604373966018437152),(49,13208332681419566997542),(52,8781650092566125314246),(54,1523808),(55,614090803521155593102628077624),(56,7895891089862395871265),(60,4462635250374181661539173586337936),(61,1121530463137374361),(68,1932092624492609558),(70,9187573048773214306472),(71,963870386419859479),(74,68915671611059932532818076),(77,8117346603139205382289),(88,792353563128780953336347557920),(90,217903743965704388027491803161),(91,106114483216529),(94,4340945741489597362302450498011150),(98,1026941673333424296),(101,4665484102188652763256395961466894),(102,708186330525489717430808944659),(105,1121530461996646552),(106,864776896872407073),(107,247616118703174372530829410332),(108,86871888846983),(109,1121521663621824680),(111,927820694115704847),(114,1094477526137757874),(123,12483428368),(127,547232367410423296172934414472),(128,869295344000442415),(133,69823805015486530030190735),(135,11843201539279130247199),(137,1022417731935420554),(139,3691789782859409328379071029248014),(140,55617266144289887205113992),(143,8892357570357997478059),(146,16926990787607296603275286),(147,824252750724522122),(148,36574286196933771584536624),(149,1035927981128999055),(150,106115355828398),(152,616566079062971041391935086764),(155,963870386419859607),(156,963870386017198219),(157,864776900026572833),(162,66496823744058005491163275),(163,1121528813870317781),(164,1121528813870227632),(165,1121515066753458342),(168,255041945181199821217651351566),(177,13758734493),(178,8412544060560386654376),(179,1445673074652561422),(181,8486430102296889712670),(182,1116979577060073505),(183,98967590600794),(184,8117382631936224346265),(188,4665330579186002438049520207462432),(194,34155991763780352531103776),(195,614090802635432634592705052704),(197,74960485190077466081837190),(201,1292654047455281208),(202,972895730905047175),(204,864774697848676383),(205,819741997962543137),(209,2089306092920087586909012038434833),(217,7600927850414807457873),(226,12322785372643577421855),(229,702614320642777113),(230,72544146395566073649102998),(231,105563720744993),(233,927847086958428193),(236,105563720646689),(244,105563317993505),(245,34155733432787281914495008),(249,1085463729074946190),(259,6789212565475876470904),(264,59),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(270,113643491624268673533354039),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,132507124932816),(277,53198639728292136364368008),(281,194621209395299),(283,1094498968627798194),(284,13208413748962376736809),(285,12483493912),(287,10847144907794660253702),(288,14508844018487257410486286),(293,5030428814283527379512238442545182),(295,14508844018487257410486289),(299,1349350272047792569611518550783156927389179926),(300,1035927981531660455),(301,963853891262038105),(302,1035927981128999046),(305,8965959893569615552647),(306,8191286701271417012363),(309,14832722075),(312,16040878247),(319,1121528813870252205),(322,1040450275608486038),(323,16712081601),(324,153824246800682805358604214570015801966618),(325,1396214294466838550),(327,8892118868581690892434),(330,95669055742090),(331,564557181985426464443366473896),(332,11437823592292419944470),(333,34155733468823776454246414),(335,1094501718413795543),(342,58035339139943329654644769),(347,589328374371474593181169139854),(350,35365286459710967164330002),(351,8191223650876633850006),(366,10588822942266880737311),(367,13825212491),(369,15973335193),(370,601710797078850408706309668998),(377,11142342353119804121105),(385,4929190097820775491742683230421134),(387,4868293345967603203088656224075916),(389,1080969475564880016),(390,62568515887658852229988495),(392,11289920815357093109778),(397,69520134534379144305860742),(401,837771247731761298),(402,1026919682966642856),(419,9187564047073665196177),(420,1966192),(426,864778000075071521),(427,58034896418080613427060769),(434,279803768576604364068803043350),(440,8966144558197707735208),(442,86871888756769),(461,1116998273120780440),(463,1116994424628682904),(476,842270997457633426),(478,7084387477404552478753),(486,8486466127797655748697),(487,73450729886136376067539078),(489,133606770385068),(490,1982691),(491,842274847291859101),(492,72846562074686396581355654),(496,119311374590104),(498,8855473062466562695215),(501,1884262),(503,12027736546106405347334),(504,8855148803289835233310),(506,1040450824827379878),(507,7674777890850203615367),(510,8191196629278802469009),(515,963885233048445062),(518,106114684543129),(521,1080963428250927248),(524,98967590600810),(526,7416487435122425118868),(528,8486466157489234174016),(530,1117024664621293736),(531,8191142586083274047633),(534,12550856874),(541,1932173989024235552),(542,58035339135439730027274273),(544,14832705692),(545,71939277553795899520565386),(554,1026919682631073959),(560,102816619511962),(562,936862535504150670),(563,70124486651089690659840030),(564,8781650092566124912779),(565,8523422700980246069390),(566,8191286724913870004366),(568,133605092925618),(574,842257802512646278),(577,1085492868750647503),(578,105560230076447),(588,106114483200145),(590,16376529073),(592,8486367051903113371681),(595,134700644655253),(597,1245208),(601,113652751966364216383176756),(605,455612715245090992391564951686),(612,14966972446),(614,134156727574675),(622,58034269170230913495998497),(632,1094498968694833299),(634,9187519004481060266153),(636,614091106047866530116337795272),(644,8855473044873370263623),(646,98967590600800),(650,12359863518272464486432),(651,279807093454708262015361998880),(658,711654513232846881),(663,299610809352780439751368302624),(668,4316911943906366947368),(669,55616823422433217888854151),(676,41210956519375852459742730279412424854),(678,8412557569709867106472),(684,16040878255),(685,1884387),(686,1026923531458674856),(687,15906513073),(696,1499290),(698,1085497268139065425),(701,8855504605810728960144),(702,12886425664),(714,10551929453568162258958),(716,596759038434535576228230414534),(718,1080969473349263407),(728,111225640025575111036100625),(729,1117024664621465800),(730,1080992019110232232),(731,74962293209714411527602344),(732,1117024664621220008),(735,14508844018487257410519054),(740,8412557569709195894923),(742,131957301805228),(755,1085463728873529489),(757,106394327265865868990152736),(767,222109201236019),(768,716158662683549838),(769,932341341542989959),(777,1094498969097773234),(781,133605830647955),(782,1675403390463148084),(784,999886538987937931),(790,932353986262196362),(792,1020099166546597742856454406176),(793,13872496542763753201752),(798,12550594707),(800,8228076619823022727334),(805,497712046973484638866670493838),(807,963870386016215063),(809,3431499767861029175324),(810,968380033428299918),(819,75264524642109965081100456),(820,1860017436120989718),(821,14499438098204019736582),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,122406174417886809864421391),(826,15089887040847405711394),(827,3449143),(828,1753174),(829,3514655),(831,4464580488031405129753),(833,3350793),(834,12322861933837510909966),(835,3481873),(836,105563720204321),(837,702640713217318928),(839,1067478468093370536),(840,3449113),(841,3514649),(842,3547417),(843,58035080944080237218766879),(844,282270278373146871828672757766),(846,8892402629997260775591),(847,932333094467477639),(850,1116998272918749241),(851,5030631864864080847365892224467082),(852,14499591230488700059682),(854,14794739135668052885538),(855,97318457401482),(856,3187015),(857,1004405532986228875),(860,569514986882342018429739950214),(861,9150449851754151936057),(863,3481903),(864,864777996384026657),(867,3186995),(871,927847086018904097),(872,79171951271969),(875,3547447),(876,105563720335393),(877,711654509071835169),(878,247606446115881701997610811420),(879,105563317682209),(880,711649014735487006),(885,3547457),(886,19647258425742143007178777),(887,29319845682366284873023505),(888,869297543963713689),(889,3285347),(892,3318087),(894,1035908187906162790),(896,1040450275608092807),(897,3383631),(898,3481935),(899,1121528813870317752),(902,68916963040788673559994503),(904,3449175),(906,3514711),(908,1085492868750647441),(910,74962256325246109491724454),(911,864776896872398881),(915,3023201),(919,80273610948714),(921,3383655),(922,3449191),(923,3481959),(924,96723215973969593341706272),(925,2271889873848535090615370251567138),(927,3579064710499651502097),(929,14832697501),(930,1802357),(931,122408203798455938494070850),(936,1026919683100868776),(938,3088737),(939,10551947467966604615705),(943,7896026202252887867535),(944,95669055742107),(945,8486322008206566809616),(946,8966144543353965183130),(951,1094477525533565062),(959,8966158069546815512711),(969,1022419930287661190),(975,1040455773166362759),(981,86441110935733452277014553),(982,16617317571321613030285861654378921990),(985,614076596982460083579682824349),(986,842269349062525062),(996,91281500151110780208930858),(998,842267148697026694),(999,86441553801710807428620317),(1000,8855473083357954695207),(1009,15435874395),(1013,195611453197918226425913270294),(1016,783706608773414958),(1018,4503145590547870250863577975439414),(1021,864771402066083904),(1023,927821796849270862),(1025,963869287847886934),(1027,80273610948698),(1029,80273610948704),(1030,7822338331537795268742),(1034,133605831188693),(1036,1094498968627724434),(1038,24181431311140196295327758),(1040,16175128798),(1042,1490998),(1049,7121276478999942758446),(1054,12483739702),(1075,100952906816085069752877070),(1096,1277980),(1142,120957957398666),(1150,783705507583754289),(1151,100949475365906288218857546),(1152,125359158403281),(1153,8781650092015966339210),(1155,3383583),(1157,1445673074652561430),(1158,132504104575136),(1160,1117019161626460249),(1161,69518842983037269615321177),(1162,19647258394225192691040270),(1163,1117024659184681049),(1165,19647110820264355939139598),(1166,12550815771),(1167,3449209),(1169,1445722008624889912),(1171,1026940026482163865),(1172,3383599),(1175,36574286124865180886564896),(1176,12986944725439260139551),(1179,3088695),(1182,8855473062466563088465),(1183,8855148803293056737310),(1185,8412683685342639022215),(1186,13624746122),(1187,36574286124867380446887992),(1188,3547423),(1189,11142297321521979711530),(1191,12550750235),(1192,133603213631658),(1193,11806425149669892284448),(1195,14206428078128464511811598),(1197,68916963040788673358667911),(1198,186),(1201,106393368057717874364260432),(1202,1094477525801844870),(1204,11437526296992653131814),(1208,14206428078128464511844366),(1209,11179569179656989171726),(1210,10551974489564368805902),(1211,16375980203),(1213,136905506832562),(1215,869297544836251801),(1217,963850593868234838),(1218,3514721),(1223,707150362641645626),(1224,1040449725382910154),(1225,120959232483488),(1226,12987016787981636993041),(1227,1445681871819423758),(1228,133052987965608),(1229,229),(1230,3383607),(1231,1445722008624758840),(1233,19647073926779507122053142),(1234,26599578080273431238426646),(1237,13577312604388730871887),(1238,26599578080272879938953242),(1239,3383639),(1240,2547999),(1241,1292563332980850710),(1242,819735405792378934),(1245,29319845722928921377816598),(1246,8191286716664982528139),(1248,8191075032089131950227),(1249,8191196629828960985235),(1250,136905506881720),(1251,869297544769192109),(1252,133606032556210),(1253,16309330098),(1254,12550815883),(1255,9150620988537844391975),(1258,842260551895662682),(1259,932341340804694166),(1261,136905506963634),(1265,136905507012824),(1267,24181431293125797785845777),(1269,1085494517078286505),(1270,26599578080260235488075790),(1271,1044962120432017583),(1272,13208413754460270542886),(1273,121508115734677),(1274,116560246309013),(1275,85768349671451),(1277,14508844000472858901004302),(1278,1117025214175502509),(1280,16711983288),(1282,1085498366644265136),(1283,3481969),(1285,8523395675534191083655),(1286,11806208971939372072977),(1289,1035927975893524519),(1290,12549775403),(1291,102816753819802),(1293,2028404384168011861222355525255174),(1294,13872496542762679066649),(1295,455616342022563348727372857480),(1298,136354006221005),(1300,13872496542762075086873),(1301,108202661326189092844003375),(1303,72846562344923268971364496),(1304,299601136617913825975664427040),(1305,96718529974000387191210001),(1307,13872496541113814548536),(1310,279794095952431733781381193750),(1311,113652014096591921078534176),(1312,1071952929991499918),(1314,958573),(1317,8892393620048958431377),(1320,684599925757370391),(1321,1121521666306441416),(1322,1657454966879428688),(1327,132504104665261),(1329,1026942225639637192),(1333,16624574910307145563291670),(1334,1116998273120706712),(1335,13872496542762007986201),(1338,106114684543121),(1342,8855306449626147848336),(1344,9150454355355659141272),(1347,1094477526070509718),(1348,1099011914909311159),(1349,133603213631642),(1351,12986944727638752886809),(1353,136905573990569),(1354,19647110851799450076315670),(1355,6715398548333900587023),(1356,95669055742095),(1357,16107044971),(1358,8154384215269987958920),(1359,26599578134303431016529942),(1360,120958829871278),(1361,29319845722898681519357974),(1363,1094498968359362743),(1364,16926990841650492131688462),(1366,36574286084320138514333728),(1370,29319698144468883111936022),(1371,106115221397657),(1373,62480206769723252257225476491819876377),(1374,134702725243050),(1375,1292586425275514912),(1378,1040449725517127830),(1379,69520872399639044158505094),(1383,26296202859679909463449626),(1384,12987052816778052313120),(1386,96),(1388,9187577559523492823249),(1389,1697919189174255696),(1390,999917878962176135),(1392,1950088878576943126),(1393,69521425955105635693084872),(1394,999917328870719577),(1395,111225344855148633803726895),(1396,73450729886136926427553966),(1397,10551929453568162258970),(1401,9187550532427432263849),(1402,1121530463808970968),(1403,16712098028),(1404,136905305268396),(1405,75264635363083714307678375),(1409,11437373169657520209951),(1410,102816283877533),(1413,1040450275608510671),(1414,1121528814205984976),(1415,10551893412126692425745),(1418,101167352135815),(1421,34155069322960336895287313),(1422,26599578134303431016529945),(1424,12618009843415447429145),(1425,1071959527463968938),(1426,36573216146123571549315086),(1428,1855604000876593208),(1430,999886538719502471),(1433,972895731106177177),(1434,125359158263965),(1436,1425454),(1437,11806353092076122865689),(1439,1085494518957662409),(1440,1085498367919333552),(1444,133605831139541),(1445,8191327264457341984921),(1446,133605830860978),(1450,29319845686869884500394006),(1451,1396214294534086678),(1452,1950157048700657686),(1453,133605830910133),(1454,102816082534539),(1455,1099011914909589718),(1456,123616354638624696635285538),(1457,12618036865563303231567),(1459,97318457401499),(1460,842270998732849323),(1462,1094477526137757862),(1463,289712427268365146958739079202),(1465,136902151168176),(1470,1121521666105204940),(1471,1121523315976560841),(1473,1121521666105114777),(1476,16711909557),(1478,1089973926376145066),(1485,10551785325185745502233),(1486,129757674610888),(1488,53199119357155448965939336),(1489,16376537261),(1491,9187573055373639614641),(1492,15503966415),(1494,34156139337730741036646417),(1495,36574286124867380446691360),(1496,16175055055),(1503,1950160347168391206),(1505,9187564043225576104141),(1506,131954348826784),(1507,106114684543133),(1508,1094477525197996179),(1509,12987052816778589241376),(1511,15973671119),(1515,819754099772031030),(1517,1117025764602445996),(1519,10588976097642378879001),(1523,1094477524124123270),(1525,16926990841650492131713038),(1526,16309256373),(1528,8191178615430451503246),(1530,116009685147786),(1531,1022413884181561479),(1534,6715331001493094449206),(1535,819690869933482013),(1536,1116992773347090489),(1539,819684821210210321),(1540,2031736),(1544,133605831155925),(1548,119311374639250),(1549,8781695141208057569449),(1551,819741997224173593),(1554,106114483224721),(1555,133603213394067),(1557,14765400237),(1558,1121529913046163637),(1559,1040428282691272873),(1560,12550750355),(1561,869296444452053046),(1563,1040455773166624934),(1570,842269347921715334),(1572,4827778040735130712100415426609286),(1573,71939609680754869359984774),(1576,1896045683048497174),(1579,16376299676),(1581,15369437304),(1584,1445686270402904102),(1586,13873054991866326212696),(1587,1035927976296177703),(1588,9187564047074940698790),(1589,716156463526002778),(1591,927828394320977935),(1593,12617969311018801094687),(1594,106115020071065),(1595,26296202859679909463449614),(1599,71939498851661743459262606),(1600,68915892971992665942253714),(1601,8191142586633432539271),(1602,55012618834602977764950150),(1604,1071959527463968941),(1605,106114214731921),(1606,810742502202261534),(1607,136355684122804),(1609,824256600088977543),(1611,532370741000900062143799582873),(1614,1121530463808970936),(1617,121510397894802),(1618,9003105604190109843602),(1620,134156459008138),(1623,102816082665626),(1624,102816753819818),(1625,1080977166776803345),(1626,716157561896435770),(1628,1116976276981891161),(1630,15503966383),(1631,36574175471427282584936465),(1633,11437373169657520111647),(1635,8191142586083341156487),(1641,999901932352168075),(1642,16175194339),(1643,136905506529451),(1644,131957301805227),(1645,16376529068),(1646,16107643061),(1648,100949106403997718168330257),(1649,9150454355355390812312),(1651,8781442908838773792903),(1653,1071953480082710663),(1658,13577348635934797389872),(1659,65289410570967669760229521),(1663,1121528814205984944),(1665,1294366),(1670,1117024664621260968),(1671,1085495067505451184),(1673,1121502422369714342),(1674,9150404799260976144438),(1676,136353804386393),(1677,7896134288640320413774),(1679,106115221545133),(1681,65289927187896921448718471),(1682,8117342099539577962640),(1683,1071984816164249742),(1686,255044967790932805512935505942),(1688,1657386791521091632),(1689,7121262966551994310710),(1690,716156463526002742),(1691,58337386136415646721384502),(1695,136905507012792),(1697,1094475325906346131),(1698,75264635363083714307678358),(1699,7084252339176946802713),(1700,106115221414045),(1701,927820695659610193),(1705,711654513434615946),(1706,102816284000428),(1710,16175038637),(1712,130304678707373),(1713,124806650757288),(1716,106115221545129),(1717,9150548930945954291766),(1718,13872496542763753201720),(1720,123615100178952994481725446),(1723,13023946315373113827416),(1724,1094477526137757831),(1725,1094498966681591986),(1729,8560311685525890449543),(1736,1076490618572988554),(1738,102816082665619),(1739,1026919682631098536),(1741,927840490828922958),(1742,8486430115490425069607),(1744,123314123386407213708361757),(1747,968367938397724810),(1748,786491),(1750,16711983320),(1751,71937986182620551457398954),(1755,1076485117055426698),(1756,14362820694),(1757,3427974836415235819003942357270562),(1760,8781442908838773768327),(1761,6457081089160232771719),(1762,4503224818710384533219968612876374),(1763,999901932352168093),(1766,1035927981732978822),(1767,1071953480082833423),(1768,16175055023),(1770,7896075754493575372886),(1774,67),(1775,963817603619627037),(1776,16712098012),(1777,14765465781),(1779,1085495067438227601),(1791,102816216883354),(1796,8781582520977380917383),(1806,463043373625888188816462962702),(1809,9150233632238566301712),(1810,1080977169931051089),(1813,871584749912597875665628561425),(1817,995398333932773533),(1818,9187577548526832779416),(1820,8781492448434943303822),(1823,10551893420373096783894),(1824,86441406191725022686732313),(1832,134702188167317),(1833,136904835883177),(1834,12550856883),(1839,1982560),(1840,589329584920792334981152489639),(1842,242),(1860,2040044),(1861,1687630),(1863,1572928),(1864,711654513434574991),(1865,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568226 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32189c44308d9 0xc7e1498caf1482 0x151a135c26b08c9 0x244021432782fa) (w 0x2692021c66300fa 0xfb4477432987d2 0x340048c488657 0xce66588b8c8667)) (q (w 0xd9e2d682751a1d 0xdbe3ca8107107d 0x2bca1b9cc010d75 0x16b44f185cf07aa) (w 0x283421d86e88717 0x226c36782eb1052 0xd1c67f846f0eee 0x21c46cd85c704fe))) (q (q (w 0x18ac1c585cf028e 0xd1e383836315ea 0x242e28b7f1019 0x2c346b1800f001a) (w 0x18ac1a3848304fe 0x2bd40a3838b0ad6 0xd9c3158998801b 0x17c432486430b8e)) (q (w 0x36a007c5d113c6 0x16b42e882250b8e 0x399206dce89001e 0x2cd462b855b0c26) (w 0x16ac2e882251712 0x18ac323833b001e 0x2cd462b400f81b6 0x36006800e81b7)))) (q (q (q (w 0x120c3148ad91739 0x1572007c4871b5a 0x3c00641479336 0x174c1758c88801b) (w 0x40c0ea89a2801f 0x9fe0ea86ec844b 0x161a1a3c2430c81 0x198c38e810b1a4e)) (q (w 0x198c63f82cc8217 0xe461be8d6886cf 0x347c1c88297078d 0x17442fa42318462) (w 0xff44c142978912 0xe460018b2d0c42 0x1f6a1e8cddf10e5 0x7840eb87bb07ae))) (q (q (w 0xf241c48799115a 0xf2a1c4cdb90392 0x30941c4880305fe 0xf461e883898392) (w 0x2740de811b1889 0x1e643ed839102ee 0x1eec45681ed03ba 0xe246dc887307a2)) (q (w 0x18046e243898392 0xc0ed87db0392 0x21cc0f287bb1baa 0x22b4038877903de) (w 0xec46dc43918712 0xe444c1806500ce 0x1f6c6ea80031382 0x21cc0f287bb03b6))))) (q (q (q (q (w 0x22b4038877903de 0x36e21c8c1c90712 0xe4408d82bf02ee 0x1eec3ed8dd50006) (w 0x79403881db10e6 0xe243bc88ad03de 0x18fc1a0839880e3 0x63c0148156857f)) (q (w 0x32601e80c9018e 0x151a1c4c6e312a5 0x173c2fb40a18142 0x177c2a943918b46) (w 0x1b8c39086390786 0xf463508907123e 0x1b720cbc0f3032d 0x190a1eac29d04c2))) (q (q (w 0xb9c59143d78af2 0x2e0c71a43e3851a 0x16ec179440f938a 0x1a8c50386bf0bca) (w 0x3b425242db85b6 0x10ee18c82368873 0x4ae165812b0591 0xce2164c4810aa1)) (q (w 0xce615082a515ee 0x180a221c4750aa5 0x34c4164444984a6 0x8b457c42c98902) (w 0x116655e865a889f 0x146a236c2690e75 0x1d8450b44738982 0x1334651447b9962)))) (q (q (q (w 0x189c243c65d0c22 0x329224bc3190913 0x368224fc4cd0632 0x186c25244a98d06) (w 0x131e1d784b18c2a 0x355221cc4bd0871 0x118a282c319045a 0x34d40e04445888a)) (q (w 0x215c51b884e88c7 0x1b8c3a98aba8a17 0x12b42fe861c8a53 0xc922aac74f09a2) (w 0x159e1e583c904ea 0x9722bcc4fd0aa5 0x70212ec2cf1482 0xcd450d459797fa))) (q (q (w 0x5041338015053a 0x6a40a183c3019a 0xa764bb8cda802b 0xefa19accdd17b5) (w 0x125458e4015802a 0x168648583be8b37 0x9445fa855b154d 0x21d22d4c29316da)) (q (w 0x66443b45ab8db6 0xabe16c82ae8333 0x16b63b3836d0f11 0x8c201cc2670071) (w 0xa346d7423186ee 0x99e3318d1f05ce 0x2452211c4230925 0xf021d3c5bf074e)))))) (q (q (q (q (q (w 0xe9c1d283a902ce 0x33da0b3c2d90122 0x285c2b343a583fa 0x5dc1d881f51a92) (w 0xc3c1b58a3083eb 0xea60bb83b0874f 0x298a075c0eb1d21 0xf060aa81590856)) (q (w 0x5a215c1071479 0x15442a984110952 0x2614159845b0172 0x1ba449487030d0e) (w 0x5e23b86e30dce 0x37c461846f1415 0x2614158894b0aa6 0x2e637186e91252))) (q (q (w 0x2a8a06fc9af1641 0x3fa249c1d71972 0xda41a840ff831a 0x1fc4cb8a0c8953) (w 0x75c05a455185ae 0x75c3d040b587da 0x6622dfc7e5119e 0x1e743ef819983aa)) (q (w 0x15c3d045c186aa 0x230c3f288b3119e 0x177e2e78c688bbb 0x73c0ec817b0289) (w 0x352c46941458392 0x22b22f1ce250bc3 0x90c0b24105820a 0xec3f841658462)))) (q (q (q (w 0x5944e6863d1016 0x5964e3835d162a 0x18bc1c08d1318b6 0x5941ad42319caa) (w 0x15320b2c99b1caa 0x99e1be837704ce 0xddc286803b1065 0x4144ab450d86fa)) (q (w 0x8d42c1807d09da 0x186c543831b153a 0x36428e804d01da 0x14fc1dc8d53040a) (w 0x197c3128e330882 0xa0c4e6865b191e 0x1e740e482a10546 0x159c0d887df06fe))) (q (q (w 0xeb41be8377075e 0x39544cd82670a1a 0x6c4080823102ca 0x266c1d783ad0ace) (w 0x2ce40b28e5506ee 0x39540b2899b04ce 0x198c5e780128203 0xd6c18a8e64820b)) (q (w 0x8c6080895c82cb 0x2072133c3811a3d 0x365a18ac8d1086a 0x146a18dc26f142e) (w 0x327438384c3140a 0x41c26a43778b9e 0x17221ac4fd06ff 0x8c433244c38462))))) (q (q (q (q (w 0x40402e450d8bb2 0xcfc68f82068a37 0xd7c1ae8d450486 0x81e02e83810c5e) (w 0x366a133c26700b9 0xe041218afb0c56 0x16d2133c26700ba 0xcfc3228429197a)) (q (w 0x28041768c810296 0x17468980e70702 0x1741c08267078e 0x1f7a073c50d040e) (w 0x52e46988fd13f6 0x4b2103c61f0939 0xa1c02e412d81ce 0x39a096c231025a))) (q (q (w 0x397a073c12d0202 0x2dcc44d8ba915d2 0x40402e803b0702 0xa1c0738b39025a) (w 0x39e096810100ba 0x40633285d11d15 0x4b60198031150d 0x2722015c02b04c5)) (q (w 0x1f344a842319ac6 0x15642c083ce84c7 0x18f41b08a8b0c36 0x1992133c31d000e) (w 0x9c618e836104e2 0xd7e55384390cbd 0x325c32f853d01b1 0x65431f83a112b6)))) (q (q (q (w 0x254434785db06be 0x2a2c332812d04aa 0xd042b5836104de 0x65618e835d0c1e) (w 0x39c0ca80510429 0xd8433282670202 0x2542080c31d04e2 0xc741b081010586)) (q (w 0x156411b41018cca 0x98c0998665063a 0x8da0cac10100a2 0x14418e82271b6e) (w 0x36dc6bd423792a2 0x3552133ca6d0742 0x65411b826719ae 0x98c6bc81210266))) (q (q (w 0x1994080805112a2 0x254a080c0e7063a 0x13ec31941959246 0x99e6308952846f) (w 0x14b4138c4fb0a9d 0xd6e72a835a8587 0xd7e0a08189077d 0x926124838506b5)) (q (w 0x19721adc5d10b31 0x156c10d877f093e 0x1441a08a89099a 0x16a41ae43619cca) (w 0x25446aa8361079f 0x134a1b0c22d1cca 0xc0a214c8b504b6 0x1f9c01581d50b36))))))) (q (q (q (q (q (q (w 0x49c13188b504b6 0x2a1c00f88f50f46 0x90c1c2838310fe 0xa341e7841906fa) (w 0x2544028836111b6 0x7e7328a8b02c2 0x49e7328af70741 0x484093803b11a1)) (q (w 0xee732805104c6 0x159c04881c912e1 0x228a073c28301ce 0xad44788091052e) (w 0xa5c4784127855e 0x1b8c04889531146 0x1e0c093892912e6 0x21fc1b184850aa2))) (q (q (w 0x2a2c0b088db01ce 0x8d402886af0506 0x2544151803b150e 0x7c59c8d55044e) (w 0xe82093ce6506c2 0x206464b854300ba 0x85c57b82550ab6 0x2a1c09387e702fa)) (q (w 0x14454583610076 0x355415182271672 0x7e7328951003e 0x7c6bc826306b9) (w 0x98a00fce6500a2 0x394732403b80a2 0x21d42d585a080a3 0xe0428d40e58fba)))) (q (q (q (w 0x17b468685cc824f 0x127c5fb89ef0cc2 0x2d341bd82950ab6 0x144114822d0c4e) (w 0x3994015812d000a 0x9d411882b683ab 0x2fdc40c42438576 0x1441ac82950486)) (q (w 0x39940158007000a 0x96e216813303aa 0x14412d812714d9 0x15a434741218242) (w 0x4841248af7024f 0x4cc2168e6503aa 0x4ce1188d968243 0xee73281210075))) (q (q (w 0x4865ad89db0741 0xe820eac0911c39 0x8b457b81010006 0x2ce414a82a303aa) (w 0x1ac14187dd046a 0x144543826f12a2 0x1944732803b1516 0x156c5a641d5803e)) (q (w 0x9bc14682510266 0x144732803b150e 0x7540ee88bc8463 0x254411887dd10ea) (w 0x39c732801f0ca2 0x8c414a8b39045a 0x1f74460895100d6 0x2a1c11a801f0ca2))))) (q (q (q (q (w 0x399401d8a8b02c2 0x150c02e8120803f 0x44c40c89db192e 0x7c0bf817d12a2) (w 0xec5438a8b04de 0x7e4ae8e6500a2 0x1b6201dc0d50e3d 0xec58286c10ca2)) (q (w 0x2f12028cad512ba 0x1ac357856705ea 0xeb41e5899b075e 0x1464ae81c900a2) (w 0x141202ec61f0c19 0x4fc0cc40d58ba6 0x44e0828b5e81cf 0x2702090c54504c9))) (q (q (w 0x175c60d419983e2 0x8c61ed870c83ab 0x1bba124c99b1739 0x1764189425b83b6) (w 0x9962b0846c84c7 0x11ea064c1fd0191 0x75c02b4297845a 0x1261ee804880af)) (q (w 0x131a15ac17f063d 0x175435342bb8c26 0xc4e09f84928607 0x177218fc1df06bd) (w 0x59c14443598b7e 0x5e041801682cf 0x8c212bc50704ad 0x1234024423187be)))) (q (q (q (w 0xa2605182b48093 0x18da00bc1e5002d 0x18420f2c4d30a72 0x1e8c24a8a6f0c2e) (w 0x23d42678e650852 0x17640568dc0856b 0xd8608d8cc686bf 0x19921bdc3db0b65)) (q (w 0x20621bec9db1b6e 0x9dc09943818ab2 0xfa430880350c4e 0xe165908435092a) (w 0xbdc6f087390ee9 0xd24296847705ea 0x1c84221854f0aa6 0xe1438b89af0dd6))) (q (q (w 0xb3c166828d05a2 0x156c10d84fd04a6 0x6dc40c8ad51d16 0x7c2a281b9104a) (w 0xe04255817f00a2 0x399426783af02fa 0x12e406782bc85ef 0x28a40a0834f0662)) (q (w 0x1a54280810706da 0x26bc3a987170dae 0xb3413c8132819f 0x2a4129858b0c4e) (w 0x399439788e90c22 0x9e43138370857b 0x162c054861117ee 0x230c4ea82530b1a)))))) (q (q (q (q (q (w 0xfb415e86511182 0xfa424a862d1d16 0x140406784d509a6 0x17ec146837d1812) (w 0xe040bf83a300a2 0x41c73284cf02fa 0x1cba15ec01f104a 0xaf41d643318ca2)) (q (w 0xaf61d784ab05ee 0x1d6c4c28a8f15a9 0x33c21482b50a3e 0xa8c57b8c0906da) (w 0x17ec32883ad052a 0xe8c26780511cca 0x7c4128107057a 0x22f215ac17f0956))) (q (q (w 0x1a544c2831f151e 0x18dc3ae875b0dd6 0x3a3c24a86110c2e 0xdb406783c709a6) (w 0x2bdc604839f0a02 0x17ec35782950546 0xaf41d180511cca 0x12ac00f8825020e)) (q (w 0xad458287bd02fe 0x275215ac3af075a 0x197215ec17d0662 0x185c17bc6110872) (w 0x19443e28531175e 0x20941b580511cca 0x399218fcc09003e 0x11fc6dd42f785ee)))) (q (q (q (w 0xedc1da85350a6e 0x2ab45d7892f1b2e 0x1dec17b86170c4e 0x201444588bf0f7a) (w 0x13ec1b5831f1182 0x320c0fc8ad51d1e 0x14421383af057a 0x209415a8b05099e)) (q (w 0xa4c1be8c09003e 0xcc21bece65051a 0xdf408a8c6b0236 0x14ea198c2b50526) (w 0x2a414681330486 0x90c31382f68487 0x2a45fb8b050362 0x20642ad8253075a))) (q (q (w 0xad41d78e65000e 0x90e26783ad0662 0xa4c12182bd075d 0x2ac7454243875a) (w 0xb5c51980b9002e 0x222c45f87bd0ef6 0x133c02884fb063e 0x7c412813f160a)) (q (w 0x5fc15e8b2d1672 0xad41218003075e 0x399457b8ad51812 0x5c2068e8e802f) (w 0x90c15a8d550546 0x90c5b440178506 0x5e4ae83ad002e 0x8f405cc5910cfd))))) (q (q (q (q (w 0xa1c10383ca827f 0x13ec5d742439cca 0xd8c6048ad5056b 0x187c30b8051078e) (w 0x399426784870a5a 0x36dc15c8c7e85ef 0x88215cc2a10d5e 0x162c016845f064e)) (q (w 0x9bc13e866506ce 0xa8c0938d911aaa 0xae41e382f70cbe 0xebc035899b0ab6) (w 0x133c2438627075a 0x18941d784b11cca 0x257473284cf090e 0xf9c02c865c85ef))) (q (q (w 0xeba02cc61f0b4a 0x187c267865d0872 0xc7e6048e6512ba 0x399418f897b1811) (w 0x168c17885f2863f 0xc9e2e28d5d1ac6 0x992198c9491c7d 0x18dc1df8417065a)) (q (w 0xb6448f86e30c6a 0x1a84483820d05a6 0x38fc3f5891b18ee 0x24ba1bec1110122) (w 0xfba1c0c4750e8a 0x37426b43858ade 0x7434c4385870a 0x330c58183b500a6)))) (q (q (q (w 0x1b5c1df859515d6 0xe1200ec6eb1292 0x1b1c25983110002 0x19d433686f90e9e) (w 0x98419683b7043e 0x330c58183bf0786 0x1a8448386770dc6 0x7921c2c36b0222)) (q (w 0x13fc1db83a184c2 0x1b8c1c283bf0786 0x49448387170eba 0x5a43e7801d159e) (w 0xf521e7c11106d6 0xefc196c3c3065a 0x49457589070dc6 0xf5648e8111159e))) (q (q (w 0x14473285fb079e 0x20941b5895d0746 0xc7c17b8e8f003e 0x236440980171a06) (w 0xf521e7c651111e 0xdac4ae83a300a2 0x340c18f82f71d1e 0xf7e00f8825002e)) (q (w 0x103632888d91026 0x14cc218849b0a55 0x79436487470622 0xedc13086ad043e) (w 0x1b8c1df83c3076a 0x241c38b871b0eba 0x1f3c00e8acf024a 0x223c1e7840d02d2)))))))) (q (q (q (q (q (q (q (w 0x17ec328881311b2 0x25741d180511cca 0xc7c17b8e8f06d6 0x209400b8d030222) (w 0xdf411f4169803e 0x406e84d707da 0x1ad427b861d0622 0x1aa40f2874f0d92)) (q (w 0xf0c13086750d5a 0xed41db89070dc6 0x394567812515d6 0x60c45f88050222) (w 0x222c00e875d0e2e 0xebc4ae41e586d6 0x17ec0f2821f82c2 0x25741d180511cca))) (q (q (w 0xbdc747801f104a 0x5a400b8d03063e 0x25741d1805107aa 0xc7c17b8e8f06d6) (w 0x7c41280171a06 0x7960b488bf100a 0x5a445f880507bd 0x13fc1d083c286fb)) (q (w 0xedc48383850dc6 0x394567812515d6 0x7438b875d043e 0x22fc0f2837d0306) (w 0x4440b488051116 0x2094747836b1a06 0xbdc4ae83a3063e 0x39942fd801f002e)))) (q (q (q (w 0x153c56a401780a2 0x19d43a7861d096a 0x1d4c31c863704d2 0xf0c73285fb0e42) (w 0x128c1dc401d80a2 0x15b42ad861512ba 0x1ad41a682ab047e 0x19e42fd86a90cde)) (q (w 0x5ba072ce65002e 0x194454d895d001e 0x8e42ad8233169a 0x97c73285fb0ada) (w 0x32245f6813282d3 0x19e44ae8013075a 0x11ac2eb8e65002e 0x1b24379816907d6))) (q (q (w 0xb544b48b390622 0x39412f826105c2 0x3f4084810d00fa 0x267439981a5034e) (w 0xedc168801d120e 0x17ec1df83c3076a 0x5c33c89cb00a2 0x760d081831cca)) (q (w 0x2b44298888b0f59 0x3a2c0438ad50a9e 0x185c307855b08d6 0x3f4084810d00fa) (w 0x26140d281a70c6e 0x1b943748907123e 0x272c028801d0dc6 0x7673280170cf2))))) (q (q (q (q (w 0x7446c8651117d 0x7600f8211104a 0x1ad44a98001047d 0xedc35482650cde) (w 0x158420b8269076a 0x18d41a783bf0786 0x241c48f86770dc6 0x60d281250d42)) (q (w 0x116c043c2d11b9d 0x1a8c48387050c62 0x8240ae40e588ea 0xb3c19282ef04ee) (w 0x69c03e8043059a 0xf9c193834901ca 0xfa41fc858315aa 0x13b425586630006))) (q (q (w 0x407e810309d6 0x15b45858e8b0026 0x185430b86270ab6 0x11c402885fb0c22) (w 0x399400b86791396 0x20940d081830776 0x13cc4ae83a3003e 0x60c1dc4001803a)) (q (w 0x85200ec95d0342 0xb340998293048a 0x3962e989fd0596 0x4262e884830a91) (w 0x19e400084a30039 0x2012000ce65002e 0x600088130ca2 0x7600f836b1049)))) (q (q (q (w 0x185c3028ae50c6d 0x254c372891f0cba 0x17542bf8b390026 0x20841a48665197a) (w 0x14473285430ab6 0x43600b8679003a 0x197c2e189ab15a9 0x281c4a18e8b0026)) (q (w 0x18d40ca87591672 0x3552099ce650b22 0x4c0b4c65f0b8e 0x4cc1a48dd10212) (w 0x272c2388051025e 0x150c00e862f1cca 0x257468180170cf2 0xaf41d9410987d6))) (q (q (w 0x5fc1d7412f842e 0x25746818109025e 0x8d427285888213 0xa0c03382af038e) (w 0x1c04097817f0766 0x24a448f863709e6 0x254c2c786e30dca 0x32f41a48b39032a)) (q (w 0x185c25181091042 0x150c086860f0c2a 0x144000895d1a06 0x7473280170cf2) (w 0x257458288908003 0x18543c983ae80cf 0xeba084c95d1cca 0x424251872f02f6)))))) (q (q (q (q (q (w 0x257473280170cf2 0x4362ec8bce8213 0x1e0c2e982f119cd 0x4be23a84770692) (w 0x1e0c099c52104b5 0x194403e8099103a 0xbc40f5834882df 0x112c064417b85a2)) (q (w 0x5ec4f383e70f06 0x5bc01a83e907f6 0x141c2558123007e 0x1944097892f09e6) (w 0x2b540868e8b048a 0x197430b86270012 0x23b414683af0cbe 0x19e44e5847100a2))) (q (q (w 0x257400e8e65002e 0x22443288109000a 0xeb400080671a06 0xf440d240c992ba) (w 0xd6c08185070692 0x8c456a84370956 0x2cd429e810507fe 0x42400280c90026)) (q (w 0x272c23880510ca2 0x7473280170cf2 0x19c681801f104a 0xc4a064c0011122) (w 0x8c456a84ab0206 0xd3a084c52d166a 0x241c33b86e3065a 0x9fc0d281250d42)))) (q (q (q (w 0x98c550412f8206 0x13cc0c981a700fa 0x15041ff810909de 0x22443178e651396) (w 0x4bc2558123000a 0xe8c0648805117e 0x20940338d0312ba 0x19e4028801d0002)) (q (w 0xc92084c01f002e 0x2fc0cf82ef01ea 0x249c0ab40bf83fa 0xebc05f818f00ee) (w 0x2ce40fe803d075a 0x2c3c03e80910ef6 0xd2203bc123034e 0xfac07286350b22))) (q (q (w 0x183c5a6879f0c2e 0x399400b867917ee 0x2fe003895d0c5e 0x2b4428184330ca5) (w 0x2b5412d873f0d0a 0x2fc03e80990ef6 0x1c14350891f118a 0xf0c16887210d46)) (q (w 0x4c03b89070dc6 0x4bc25581091d16 0x20941d18805117e 0x19c68188910192) (w 0x39944e5895d0002 0x14400f80170cf2 0x5a41a4401d803a 0x4c00e8b3902ce))))) (q (q (q (q (w 0x5c33c81091d16 0x32440288bf1cca 0x40338d0312ba 0x263c1d7401d80a2) (w 0xe8c44880c9003a 0x2e6a000c00112ba 0x25fc2558ad517be 0x4c1e3865f0546)) (q (w 0x185c3138ac50572 0x128c30d86110ab6 0x201c68187bd1aa6 0x19e44e589d5131e) (w 0x7c4128e65002e 0xeb41d7806b0746 0x760008e8f12ba 0x12047458bb10691))) (q (q (w 0x1dec65c892f08ee 0x189c2b381fb15aa 0x150c3328ca90c2e 0x2b52033c62f1cca) (w 0x32a430b8077943a 0x4143a28a1c817f 0x247c05f866515aa 0x340c08181a50d42)) (q (w 0x3994255836d00ce 0x7fc2b3406780d6 0x243453e40bf98ea 0x2cb40548a990ace) (w 0x3262a1865503f2 0x1c03380bf0772 0x19e44e58051003a 0x7c4128e65002e)))) (q (q (q (w 0x474783af075a 0x32406c401d92ba 0xa8c4bf4067817e 0xae400983c70cbe) (w 0x18442ad8627158a 0x19c39784a30c36 0x5c33c89cb1b4e 0xeb41d7806b1cca)) (q (w 0x247c03b406792ba 0x18440d286170d42 0x1cbc68184a30206 0x5c33c8051057a) (w 0x1ac00f88251cca 0x12ac4ae83ad075e 0x3a3c00e865100ce 0x141c39f406b8002))) (q (q (w 0x364100878315aa 0x32cc0bc40779a06 0x374456a87830692 0x75403b854303f6) (w 0xf1c745827d1b06 0x355412282ed021a 0xebc02882a3024e 0x194403384ab06da)) (q (w 0x159c0358825003a 0x4747895d075a 0x7c00b86791396 0xe7c4e340519cca) (w 0x197c313805080d7 0x355408680130cba 0x74328806700d6 0x19e4732895d1d1e))))))) (q (q (q (q (q (q (w 0x4317801f002e 0x378429e8c568003 0x156c02c89e316fa 0x460489db0c3e) (w 0x5c33c89cb08e2 0x64ae891d1cca 0x7668f8dd10b99 0x15a447180130cb1)) (q (w 0xc744ae40518ad6 0x2dcc261401f803e 0x130c1038e6480b3 0x166261828700b2) (w 0x1e72033c3bd10c1 0x56a035c5250396 0x9c0168033056e 0x2c8a013c12309da))) (q (q (w 0xa4c33186b31b9a 0x564101804a80ef 0x2a041aa404b82b6 0x9e417240bf8392) (w 0x161a064c24703aa 0x17143a885a30d3a 0xe02072c6631aba 0x3a2c412836d0a0e)) (q (w 0x3d62558c090692 0x42618e81050a82 0x42459f80e507cd 0x2fc14f8b49020a) (w 0x13b205fc543063a 0x191a072c60d0c76 0xe5c07284d90c12 0x198c2c28c4b07c6)))) (q (q (q (w 0x4d414f84f50ea2 0x3962a18321063a 0x2fc07284e300b9 0x197c1528c88817f) (w 0x1d4400181050cc6 0x32405f829f01cb 0x2fe33180bf0006 0x3260ea8279185d)) (q (w 0xa7c001829301ca 0x39619080bf1016 0xf8c43b83690161 0xfa416f845c8163) (w 0x2c459c8c4b0122 0x1a8c48387050dc6 0xa444fb806b034a 0xa7c33187510b92))) (q (q (w 0xc8440585411136 0x2124072879d0206 0x150c05f87df063a 0x724540814480d7) (w 0x4142a18b391c7e 0x2c414980c88163 0xdb41a786d50cf6 0x40c03584f511ae)) (q (w 0x202c072879d01f2 0x2fc3ef889b1092 0xc3c5a485430a82 0x39a035c321063a) (w 0x38fc3df80550932 0x1f7c3ce81030eae 0xb441e388768163 0xd2c159836306d2))))) (q (q (q (q (w 0x1a8435186770d7e 0x1e7404881030162 0x1f7c45e889b1092 0xc3c4d98e3e8163) (w 0x67205fc10303ae 0x31bc3dc816100ea 0x19ec4ba8757034a 0x2fc44c828b0daa)) (q (w 0x4142a185410206 0x75c331858d046a 0x3e4255831d104a 0x1d4405883211692) (w 0x163411a829f049a 0xc59c86630806 0xc3c18e806b0f3e 0x150c68185410a86))) (q (q (w 0x1d66b0865e80d7 0x16142c6827308aa 0x198c035861509c6 0x1ae4ae829f020a) (w 0x2c672884f101f5 0x2fe25183210c29 0x32607c80e109e1 0xf1c17c81b30bc1)) (q (w 0x3960b6888481c3 0x39e32f8a55078d 0x197207cc1051bc1 0x18240004109820a) (w 0x12403c41098212 0x12611385c507ce 0x1fa43b5836d197d 0x1f943e987ed0f1a)))) (q (q (q (w 0x2b6c6b640798fbe 0x49e49789111226 0x1ea43c481331635 0x49e03c81271196) (w 0x49c47c8917125d 0x226a093ce2500de 0x4be3ef88bd062a 0x171438c841b0921)) (q (w 0x197a099c5f30bee 0x51620d83e70896 0xc0a6802705c9 0x15042fd80510cc6) (w 0x1732013c61512ba 0x536002840907b6 0x49c4698d4b025d 0x30c63783b102c2))) (q (q (w 0x4140e48145004e 0x2a9c07c806b1692 0x2ce41b1860d0c2e 0x17ec0288663056e) (w 0x9e2a1895d0a82 0x9c00183cb0735 0xf9c15b8451052a 0x5344b283fb005a)) (q (w 0x1ac5a486630266 0x3e42a085fb00a2 0x170c4ae8aa70c2a 0x49c5548848804f) (w 0x354c100807918de 0x49e0e480fd02c2 0x150c09382950761 0xd8c035895d0a82)))))) (q (q (q (q (q (w 0xe6c5408b390b86 0x2aa4412412781f2 0x17dc38c8c6f1a06 0x2ce454081c9024e) (w 0x198c0918ceb0736 0x17ec0288b490a86 0x185c30a830f0a82 0xd8c07c895d154e)) (q (w 0x9c27680fd0c1a 0x10c26e8aa8824f 0x1b843ff89b512fe 0x150c09381351016) (w 0x2fc2a085fb00a2 0x25745538615061e 0x9c27680fd06c6 0x1acc00181348087))) (q (q (w 0x9c2768043000a 0x9bc13e827b0cbe 0x2fc082854304ea 0x25740848aa7044e) (w 0x18544b2895c804f 0xc09180770087 0x25740848aa700d6 0x1241bd85cc8247)) (q (w 0x89c14a83b11aa6 0xf1c16682810cbe 0x17ec02881050cc6 0x9c03580f90a82) (w 0x145a480c909ce 0x4d40118029005e 0x2fc0848aa70246 0x2b52024c54312ba)))) (q (q (q (w 0xc1c093c1c901ea 0xf9c27c84510616 0x2d24331855f085e 0x3e42a085fb00a2) (w 0x4be082865f00d6 0x31bc4fd80f518cd 0xc0417f81c900f2 0x1504082812f1502)) (q (w 0x3f403580f9044e 0x4d4011802909ce 0x257405f8aa70246 0x2ce4024827905a2) (w 0x102011c5430212 0x1bc692804181ea 0xbbc1b980550416 0x124011836705e2))) (q (q (w 0x32409a802f0052 0x2d2408285430246 0x2fc2a085fb00a2 0x25740848aa7044e) (w 0x102011c06b01f2 0xeac02a806f033a 0xb46e082cf05de 0x17344b284510066)) (q (w 0x197c3318227029a 0x16bc099404186e6 0x1262e282f107ce 0x10402acc81078d) (w 0x150c331865f0092 0x15042fd8051020a 0x25745538615017e 0x13b4013806b01f2))))) (q (q (q (q (w 0x2d2406481090046 0x2fac0488e8a8083 0x12ac1aa88251a06 0x49a03ccad506e6) (w 0x1e454083c70602 0x150c2a080411672 0x2a9c30a830f020a 0x42401380f912ba)) (q (w 0xdac71281ea8083 0x2b5460488250692 0xb4417780c99d1e 0xb469182cd0392) (w 0x1240a689650066 0x2a9c11381050cbe 0xc02a866300d6 0x9c01184ed0082))) (q (q (w 0x2fc07c81090c2a 0x15042fd805112ba 0x36403b40239692 0x136402140278302) (w 0x5541b181868083 0x249c04c85c50412 0x10401f8245006a 0x13cc2fd8051039e)) (q (w 0x3e430b84df09c2 0x2c42a081050cbe 0xec41498b490c1a 0x8c26c8aa7004e) (w 0x25742a1806b017e 0x89c4bf8d68804f 0x76416880c88087 0xeac0a7819c8093)))) (q (q (q (w 0x16cc0248b230502 0x249c04c85c508a2 0x10401f8245006a 0x1444021802716ba) (w 0x17ec028806b0a86 0x185426f84e101f2 0x197c01184d9154e 0x198c2a0895d020a)) (q (w 0x17341788a04804f 0x198c013851d07b6 0x8c11380f91692 0x1732013c1050cbe) (w 0x197c1138663140a 0xc28e83db020a 0x8c07c8b49004e 0x10e11385cc8083))) (q (q (w 0x104021830100f1 0xc59c851d07b6 0x2a9c187865f004e 0x150c01184d90c2a) (w 0x25742a08b49020a 0xc941d6402381f2 0x9c6158750804f 0x2ce41e38078804f)) (q (w 0x4187831d073a 0x4aa013c003004e 0xa3418e865f054a 0x8c013855d00ea) (w 0x1ac028895d01f2 0x150c2a086630bf6 0x181c32e4023820a 0xbbc3318ce6804f))))))))) (q (q (q (q (q (q (q (q (w 0x10e1048a1e8083 0x3552024c36b0701 0x9c0004051861e 0x2fb2011c023020a) (w 0xfaa013c023020a 0x15611a823d186e 0x20943a987451451 0x25747328001063a)) (q (w 0x1d63f18a1280d7 0x182432e4077847a 0x2c6732800100f3 0x69459c81611889) (w 0x12ac5998d031c7e 0x267433d8753143a 0x2b7418e88250daa 0x183430b83f31d16))) (q (q (w 0x278c60483f90ab6 0x13ac07e84e9083e 0x257400083190046 0x176a05fcad51cca) (w 0x199400e83c70bd2 0x20941b1836b1d1e 0x25747328001063a 0x2ce43b78890803b)) (q (w 0x152c68181c503a2 0x1d4c0e4863719a6 0x1b4c4ce80bf0e0a 0x185c32f801d069e) (w 0x3a2c4f1860d1812 0xfe41f9841f0ab6 0x2b5418e8825061e 0x3f41908add0432)))) (q (q (q (w 0x2c427483e909d6 0x257400083190046 0x15fc33240c99cca 0x3241f38b490ab6) (w 0xc6401180b109d2 0x266c732895d0002 0x176c02a8b388163 0x3994000831d104a)) (q (w 0x27c41f540c992ba 0x1541a986d30e6e 0xc3c571810d1672 0x13ac07e831d104a) (w 0xc6401184e907d2 0x3e6732895d0002 0x3a3c255838f01cd 0x281c3a98ae7143a))) (q (q (w 0xc7441286d3133a 0x3784604895d0002 0x170c32e86171cca 0xcc2082c4750cbe) (w 0x2ccc3a58d0306ea 0x12ac55b80e71916 0xd8c1b5836d1d1e 0x3a2c23a8105069e)) (q (w 0x3e465e89911672 0x13ac1a4875101fa 0x111c22585c50b96 0x197c60486090c0e) (w 0x2c41ed8de10cba 0x209418c8023061e 0x25747328001063a 0x340a058cad51336))))) (q (q (q (q (w 0x72401d81dd1b8e 0x2c2a01dce8f12ba 0xb3a082c55b0c16 0xffc1314109861a) (w 0x4241498965015a 0x418c80230642 0x4a091ce6512ba 0x1992086ce65021a)) (q (w 0x257400083190046 0x36a097ce65024f 0x13ac277860907e6 0x8c187835301fa) (w 0x257418e88250632 0x4c0828b491336 0x36e73280010162 0x2bdc30480f91811))) (q (q (w 0x4141ed844d0cb6 0x17441a485d50002 0x3e673280b10026 0x196c0d28cd9129d) (w 0x13bc3048d0301fa 0x14fc1f980bf03ea 0xc6401180f907ce 0x4145a4899b12ba)) (q (w 0x4c09785d10002 0x1b5433d8e650162 0x271460440bf81b6 0x3a3c133836b06c6) (w 0xc74412830f017e 0x43459c895d0002 0x4c09785d10692 0x13a205fce650162)))) (q (q (q (w 0xf9c24e83f30c12 0x72401d80f90796 0x8c09785d1017e 0x2b544cd895d0632) (w 0x2c400981051692 0x48a05fce650002 0x8d402a8b390bb2 0x2c40098105017e)) (q (w 0x3994000831d104a 0x3784604405592ba 0x418e88250092 0x13cc732801312ba) (w 0x12656a8e8b00aa 0x187c1e5815301e9 0x3a3c32e8c8101ce 0x110c3928a070092))) (q (q (w 0x418e83190642 0x154279899b12ba 0xd2423a8e650026 0x2c67458ad50ba6) (w 0x72401d8c810795 0xc6401183210162 0x266c732895d0002 0xe3c54040b195aa)) (q (w 0x19743a8861f0792 0xc640e4803b1326 0x25747328001063a 0x9d43a840bf9336) (w 0x36e4c983c90796 0x54c07a85cf00e9 0x2c459c823d00aa 0x2b5405f831d104a)))))) (q (q (q (q (q (w 0x37844ae83190046 0x3994009812f0002 0x110c39380e680eb 0xf1c2f4834908ea) (w 0x13cc4cd80db00ea 0x2b5405f8e8b00aa 0x257400083190046 0x3994009812f0cbe)) (q (w 0xc7403b882480eb 0x1de4ae8e650002 0xd2402480751d1d 0x2ce405f80771042) (w 0xc6401180130162 0x2b54732895d0002 0x156c0644075825e 0x1d42ea85d90ba2))) (q (q (w 0x2efc1e34075825e 0x4a431982d10eba 0x197460485c30c2e 0x20941878de10cbe) (w 0x25747328001063a 0x12746328c088163 0x153c0e483cb0486 0x1b544ce89850ea6)) (q (w 0x20941878363069a 0x25747328001063a 0x3261a480b10a5a 0x302430b8d770a9d) (w 0xf245d3849d0392 0x2c429680c9078e 0x2c61f583491cca 0xda460485130955)))) (q (q (q (w 0x3a3c01d826706d6 0x209418c8023061e 0x25747328001063a 0x32603a805515aa) (w 0x12407cc5d91671 0x8c747803b0192 0x39944ae80010632 0x281c073404995aa)) (q (w 0x154c07a872502a6 0x11d405f8de101b6 0x2c42ea8e8b0026 0x8c18e83490092) (w 0x39944ae80010632 0x1542798ad51336 0x2674035404980ea 0x249c00e84ab069a))) (q (q (w 0xa1c32f8c090b8a 0x266c18e8825061e 0x173c03a805509e6 0x8c02485d10026) (w 0x39944ae80010632 0xdac4ce8b28803b 0x143c02f40b192d2 0x7474780b11812)) (q (w 0x33542e88b490026 0xc74412830f0092 0x13cc4ae8e650002 0x8c332807500aa) (w 0x39944ae80010632 0x1b541f48088803b 0x12628488a48047 0x134c42781070f41))))) (q (q (q (q (w 0x78c3be405596c6 0x17e09d87bf10ee 0x1d6440847510e1 0x22608d80a90069) (w 0x2c601e81f702ad 0x8ec0f68da900cd 0x33d445440678afa 0x2fe2f284751142)) (q (w 0x3232064c2f1068d 0xec206dc2e905de 0xf45d040e7858a 0x35ac28540f58132) (w 0x4360028262820b 0x48e1d880eb0759 0x1f6c28080cf09a9 0x4a63e9808f0f1a))) (q (q (w 0x2099c61f1525 0xc041c84135861e 0x236099808c8277 0x1a320a2c9b10355) (w 0xdc07883ef0d62 0x5040a184af065e 0x2c9435080dd0d22 0x50a01bc5010352)) (q (w 0xdc35080190d22 0x14040818beb0352 0xc642b3403786da 0x206ec3af0762) (w 0x1efa078ce650632 0x2b3c412414d83be 0x1f7a0a7c6791a06 0x53a0abc849159e)))) (q (q (q (w 0xc3c19183b102c2 0xcc086414f86c6 0x151405782cf158e 0x4862348120821b) (w 0x177c67f826d0ccd 0x59e0138e6482b3 0x6fa0b4c61f081d 0x39920b6c0970236)) (q (w 0x1fc3f441018202 0x15c3be416f8f0a 0x1de43bd876b0ece 0x7e00f8e6482f3) (w 0x2a9c40c80ed1515 0x15c3f640ed863a 0x22ec46b87a91196 0x1405386b882f7))) (q (q (w 0x5d404981be814f 0x61e1eb84e882eb 0x64e1ee89f50839 0x21243ce867f11ad) (w 0xfb427d84d4832b 0x67e1b68350833b 0x17d20d5c50106fd 0xd720d9cb410492)) (q (w 0x1c8416441cb870e 0x2a45f341d58e82 0xeac00041df835e 0x24bc42441e39646) (w 0x336c429861708f2 0x7241e3836300b2 0xfb406541e58796 0x1dc40f289eb13da))))))) (q (q (q (q (q (q (w 0x4c45f58d1510ae 0x19e418781171336 0xd8c1e581c9024e 0x5aa0f2c059078e) (w 0x1b5438a84d50b16 0x1fb43e98501069e 0xb405e811703ca 0x259413e8ce71c12)) (q (w 0x78c1d78765061e 0x7241b1807d0582 0x19e459182930796 0xf1c4cd83e30262) (w 0xb60938059011e 0x9bc1d58489028d 0xb2098c99b0636 0xa4c09882cd03be))) (q (q (w 0xf1c1f18b23024e 0x4a43f6402d8796 0x4a633c83ed024f 0x2fac68a81a30ee1) (w 0x32c05e80990252 0xc3c4b2808f022e 0xeb40b081af00ca 0x19e403e82c501ce)) (q (w 0x17640e485fb0746 0xf6c20240658bae 0x88432f80350b9a 0x51c1d5861b0576) (w 0x34544f6409996b6 0x2f633c811717d6 0x2063b880811085 0x1b5438a8d1909a9)))) (q (q (q (w 0x19e405e80811606 0x49c02c808f0392 0xd41f484050c96 0x2641d7830f12ca) (w 0xd8c2fd83a3026e 0x25fc02c83cb0392 0x9ec1378cdb0c3e 0xd61e38b5b028e)) (q (w 0x2ad2040c099038d 0x3f456a892f0656 0x34642f1806f0102 0xb1c149803514ea) (w 0x187c137827b00ca 0x25fc66d81470c2e 0x7241e383630cf2 0x174c2ec86630796))) (q (q (w 0x1642eb855916b6 0x378421c805c806b 0x1be21c807880cb 0x1941cf81f9029d) (w 0xa346ca83b1075a 0xf1c02c8559006a 0xb201ac3cb0392 0xf1c01a83e312fe)) (q (w 0xb9c1e98146805b 0x399401682f505da 0xa8430f8ce2805b 0x2a0201ac05912ee) (w 0x1641e483cb0672 0x15ec6714065845a 0x89c02c865f1bc2 0x1464010896480f3))))) (q (q (q (q (w 0xeb432d84410c4a 0x159c1c982a513e6 0xf241e58cd301ba 0x266c0fc81f51326) (w 0xb40018e65045a 0x215c56787ec8043 0x235a040c157056a 0x2663f6878903b6)) (q (w 0x1dc431b89371605 0x51205ec1db09f6 0x1df4581811100fe 0x251a05ec0bd1092) (w 0x2f43ef893f09f6 0xc3c30b80810132 0x58429683ad0cb6 0x159c1b18393054a))) (q (q (w 0x243406e8c251326 0x266c33c83c90796 0x16459c8e65045a 0x69a04cc021005a) (w 0x2b3c4a480bd952e 0x18dc6ae893f0eba 0x20427d852d125e 0xb433c813502ae)) (q (w 0x26410181c90042 0x20602c839306c6 0x1df43ef807f18ed 0x197c29682b51092) (w 0xec41d782a3061e 0x2ce433c808102c2 0x80c0e48021005a 0x20602c83630132)))) (q (q (q (w 0x1fa206ecacf0179 0x3741f8876b175a 0x9c427d872b1292 0xc3c1d8816102ae) (w 0x121c4bb85c30a5a 0x185c32d865d1746 0x2ce473286790102 0x724010802d00b2)) (q (w 0x2061b180990406 0x273c179882111f1 0x1afc1d68cc30506 0x1a84351830f0cee) (w 0x44403f81a91552 0x20442b87ed0f12 0xc33c83630726 0x8401680591672))) (q (q (w 0x20604c82030392 0x3763c48e2b11ad 0xb6c63385d501c1 0x2344469811106a6) (w 0x37413888490efa 0x1a8448386770e42 0x2bac05e40dd80b2 0x2f659c805901ba)) (q (w 0x1f942dd85d50f91 0x7542c88bad1252 0x24fc3f3818509f6 0x1dac3f487df0fda) (w 0x5842968665017a 0xa941d8865f15ee 0x297c18782d10542 0x80c04089c7078e)))))) (q (q (q (q (q (w 0x2ce401080990392 0x399401686790006 0x12ac1b688248043 0x185c6048ad5056a) (w 0x196c57b852d0103 0x297c17c82a500f2 0xb402c8679078e 0x399401080650392)) (q (w 0x15fc2c0804e80f3 0x6b433284410436 0x2dc0d8817f035e 0xec40c68c31044e) (w 0x19945aa84c8809f 0x30c2bb846f091e 0x3ac260804d13c6 0xf1462b844101b2))) (q (q (w 0x2bdc2e582a70a5a 0x13c0c68205011e 0x1bc02e861f0ab6 0x8b41ce82871bc2) (w 0x1e41d88161044e 0xd41d680650392 0x55c02c8e650042 0x378402e855b009e)) (q (w 0xc3c03c8363073a 0xeb40e4816100de 0x8401a80650762 0x19e411682271cca) (w 0x187c66d402180b2 0x399401ac2870042 0x90450a8aa8809b 0x1d8c05c8780809f)))) (q (q (q (w 0x5bc03f87670f12 0x8f41b687a080cb 0x1944fd804f139e 0x1fb409f87e4809f) (w 0x1be3c687d30fd2 0x8f433b83631985 0xb441f286a1078e 0x1bc032804f0352)) (q (w 0x19dc14c404f80b2 0x6a44ab86a10506 0x121c7324065847a 0xf2454083410676) (w 0x2e203cc04d00b2 0x228445487971b3a 0x399204cc8a51086 0x16440ca40b9892e))) (q (q (w 0x235c63388cf11a6 0x30e02b8846817b 0x149c5098353108d 0x1b5c4d781a509a6) (w 0x153c39587211292 0x232a06ec06f017a 0x267429187530c6e 0xf1c1b18b03159e)) (q (w 0x164037804f05fe 0x13c0618790809f 0x374296865d0c2e 0x1e40e48d19061e) (w 0x2f401080b9028e 0xb459c806f011e 0x13e02c8679009a 0xd640bd8237118d))))) (q (q (q (q (w 0x14b428f865d0c2e 0x241c48f87210a9e 0x5840d28a9f0d42 0x23c037804f075e) (w 0x2f403c81c91a32 0x19e4026802d1672 0x2945f3404f80b2 0x112c23280ab035e)) (q (w 0x197c5ed85cd088e 0x20466d406f8042 0x84037852d0103 0x19e402680b90392) (w 0x1be027807900b2 0x120411e85ad06a1 0x17ac0fd80591a6e 0x1c5c4d786d70e42))) (q (q (w 0xfa455a84d5127a 0x2f40e48d1900de 0x19e4026802d1672 0x7ec4cd81f500b2) (w 0x214a052c079009e 0x1e82055c7a5020e 0x3763d487670b62 0x215c42785b10ee1)) (q (w 0x1dea070c0dd020e 0x13442a789950a3e 0x1d043a489af130a 0x1bc1f480ab01c2) (w 0x2f40e48d19014a 0x19e4026802d1672 0x1e402781fb00b2 0x29607080aa80df)))) (q (q (q (w 0xf945148a45017d 0xfb406e884f11de 0x247c0528ab50092 0x154c3928723140e) (w 0x7ec03780990bc6 0x19e459c80bd009e 0x1e40e48d1900b2 0x1992024c02d009a)) (q (w 0x1be2e8804f8a8a 0x1c0c67080998f2e 0x1d9c0e485530e42 0x2ce43d0808f03f6) (w 0x13468c80790092 0x29601680590cf2 0x1d9c05284770131 0x16404781fb0092))) (q (q (w 0x41c41240a580f2 0x29602c8679014a 0x19e40528a511091 0xe44a540a580b2) (w 0xec433582830d02 0x1940b0805300fe 0x226c03787df024a 0x344208801907da)) (q (w 0x5040a184d509a6 0x1b5435f86930e2a 0x1e741b683510da6 0x233c404888d1092) (w 0x2ce40e488d718ce 0x13468c80790092 0x29401680590cf2 0x163c6f381788033)))))))) (q (q (q (q (w 0x12459c823d0cfe 0x51a01cc02d0cf2 0x379c1e3827d052e 0xe43c04053860a) (w 0x8401680530f12 0x153a01cc049009a 0x1b546b889851b42 0x1ee42c98351024a)) (q (w 0x80433f836d0116 0x221c3fe889d00ca 0x36743bb88a11152 0x2ce40e480390fb2) (w 0x19e40268d1900f2 0x64052802d00b2 0x22e0328d028073 0x22e045807f1a05))) (q (q (w 0x23bc03f803713d9 0x8140c1808b0fca 0x2ce40e480390166 0x19e40268d1900f2) (w 0x2aa201bc0a5005a 0x23bc048836d00a2 0x340a01ccb390fca 0x135438b89490f56)) (q (w 0x8401b803907da 0x346403c8b390392 0x2940168679009a 0xd4467085ac806f) (w 0x1c5c38986d70e0a 0xe611e83ed09aa 0x1461b6806f1151 0x1d4c0378a3f1151)))) (q (q (q (w 0xd4436a899d130a 0x72411e803900a2 0x13468c80491672 0x64052802d0cf2) (w 0x14603c803703f6 0x154c6aa8b590e55 0xdb403788a108ee 0x7ec02888ef0f02)) (q (w 0x1240e48021006e 0xb40268d1900f2 0x26201bc019014a 0x6405281fb0072) (w 0x12459c80370f42 0x19e40268d1900f2 0x14c3b34039805a 0x194048807f0f2e))) (q (w 0xdc3d080390f1a 0x12459c81c90042 0xde052802d00f2 0x1e4401cc0c30fa5) (w 0xdc02c80190cf2 0xa3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,14966702233),(4,1026919682631073927),(6,9187564034978701901902),(7,132503701938349),(8,657604719695413264),(9,133605495595214),(10,239478555724302879372056982676053456799775627191435274),(11,1458263),(12,8486466150342073712736),(13,562165413741641321675455296180960576946210),(14,215),(15,183),(16,117660697714861),(17,1400728891425480726),(19,16309280983),(21,1094477526070321287),(22,117660697714863),(26,1121529912240906427),(27,8486466150342073712695),(28,6715326464903554187289),(29,122058676379681),(32,1004398935513636999),(33,31905204307911225325734336770589458568),(36,8855473100955577704600),(37,4381495708741934918596408827347078),(38,136903560536251),(39,15973605535),(40,8486466150342073761944),(42,846820506821127387566534443087),(43,436899197472727065),(44,1581239),(45,255039526444008785631066185753),(46,136905506963666),(47,105563586428961),(48,279803768576604373966018437152),(49,13208332681419566997542),(51,105565599760417),(52,8781650092566125314246),(53,1855604000876593177),(54,1523808),(55,16174932127),(56,14362001441),(58,8855365002463449587776),(59,15435423783),(60,963876435680034968),(61,1121530463137374361),(64,614090801750115039635690938400),(67,1071952929722081295),(68,59848285179034902077702279),(70,9187573048775630291116),(71,963870386419859479),(74,68915671611059932532818076),(77,8117346603139205382289),(80,8228211723412589125775),(82,8486466150342073712663),(83,8486434621845811880075),(88,65287861012938631364616327),(90,255044967790932804961032200217),(91,106114483216529),(92,14362828981),(98,1026941673333424296),(100,8892335047412259610793),(101,4665484102188652763256395961466894),(102,708186330525489717430808944659),(103,849263441162063704976221536281),(105,1121530461996646552),(106,1094507216642728117),(107,247616118703174372530829410332),(108,86871888846983),(109,6641625099887354978334),(111,15237447501882203758617),(114,1116998271308333089),(118,1094498968627798199),(120,1532085),(122,435807790716356108556700885127),(123,12483428368),(124,16040714286),(127,66800826086393288456257672),(128,122058341539918),(130,7626800098753644282063944331755574),(132,71938724025357503626002578),(133,5030631862748276263157399928823974),(134,71939572701689532458025119),(135,11843201539279130247199),(137,1099011914909606109),(140,55617266144289887205113992),(143,8892357570357997478059),(144,71939277558301695554011275),(145,842266599411122319),(149,71939572589096243238879400),(150,1094484123408851079),(151,1949911),(153,136905506881705),(154,51),(156,963870386017198219),(157,1085494517749522601),(159,36574175471421784959868953),(163,102816418201768),(164,1121528813870227632),(165,39880369404051088863440824376135696398),(166,702614322790277145),(168,255041945181199821217651351566),(172,75264524664630714949877934),(177,13758734493),(178,101167352160422),(179,1827031),(180,75264598415572714405855416),(182,67101286662872519668801671),(184,8117382631936224346265),(186,67101286662874168734916747),(188,963857191877607440),(189,1117010365936500856),(195,616567892562534070508934848722),(197,74960485190077466081837190),(201,60755865068537200627622038),(203,66496823744058005826723980),(204,999886538988003475),(205,819741997962543137),(206,103367622153040725921095702),(207,11437526291493953937430),(213,12618117929805699014681),(217,132507124990128),(226,12322785372643577421855),(229,1121496924475826326),(230,72544146395566073649102998),(231,105563720744993),(233,927847086958428193),(234,15200626076824098832401),(236,105563720646689),(244,105563317993505),(249,1085463729074946190),(250,1026926830463213725),(264,59),(269,124804368777350),(270,113643491624268673533354039),(272,92918531571846),(273,95117554827398),(274,2398324453952576544793),(277,53198639728292136364368008),(288,14508844018487257410486286),(292,15839404232),(293,5030428814283527379512238442545182),(295,14508844018487257410486289),(299,164715609380834053906844411840907626881046),(300,1035927981531660455),(302,71939572589095693147291782),(305,8191286722713302974602),(309,8154397743114857177230),(312,12987052816778924843040),(322,1040450275608486038),(323,16712081601),(324,71939498824640145560690827),(327,8892118868581690892434),(331,102816753819822),(333,34155733468823776454246414),(334,16376529067),(342,58035339139943329654644769),(343,11142342363015744405542),(346,36574286124867380379582496),(347,589328374371474593181169139854),(350,842260551895695494),(351,9039881982802352586920),(353,12987503189936136970272),(366,10588822942266880737311),(369,15973335193),(377,11142342353119804121105),(385,614090803558058118686878875786),(402,1026919682966642856),(404,60147306544628731920924694),(409,71939498793112199188775054),(410,1117025764602486956),(420,1966192),(427,58034896418080613427060769),(431,932341891634372743),(432,8191142586083341181063),(434,279803768576604364068803043350),(439,7084369463005371957271),(440,8966144558197707735208),(441,1116998272919207993),(443,75264524642103368145567896),(452,15200626059232449781792),(453,1121528813870317737),(456,1085494517749383337),(466,65289410557456870878118033),(467,54103894832584708849975328),(468,102815747006621),(480,564567458592767445992035500180),(486,8486466127797655748697),(492,72846562074686396581355654),(496,119311374590104),(501,1884262),(506,1040450824827379878),(507,7674777890850203615367),(510,8191196629278802469009),(515,963885233048445062),(521,1080963428250927248),(528,8486466157489234174016),(529,1080983221607956624),(530,1117024664621293736),(533,279800745413397015364444094489),(534,12550856874),(538,12618009843414642122777),(541,1094498968627798197),(542,58035339135439730027274273),(544,14832705692),(546,71939277616849043687317702),(548,1040445325121503367),(551,16712073397),(556,129754922918058),(560,102816619511962),(561,67101286662872519668744246),(562,936862535504150670),(563,70124486651089690659840030),(569,995414829023428760),(574,842257802512646278),(577,1085492868750647503),(588,106114483200145),(590,16376529073),(592,8486367051903113371681),(595,134700644655253),(596,11437274089914821189654),(597,1245208),(605,455612715245090992391564951686),(622,58034269170230913495998497),(650,12359863518272464486432),(651,279807093454708262015361998880),(660,8356949515742184425547805761994777),(663,299610809352780439751368302624),(682,123323051700608133906350132),(685,1884387),(696,1499290),(698,1085497268139065425),(700,12986944724889504055321),(702,12886425664),(714,10551929453568162258958),(715,549700389471175569932198920246),(718,1080969473349263407),(731,74962293209714411527602344),(732,1117024664621220008),(736,105563720712225),(740,8412557569709195894923),(742,131957301805228),(753,131955220938833),(755,1085463728873529489),(767,222109201236019),(781,133605830647955),(784,999886538987937931),(790,932353986262196362),(793,13872496542763753201752),(807,963870386016215063),(819,75264524642109965081100456),(820,1860017436120989718),(824,122406174417886809864421391),(827,3449143),(828,1753174),(829,3514655),(836,105563720204321),(837,702640713217318928),(840,3449113),(841,3514649),(843,58035080944080237218766879),(847,932333094467477639),(850,1116998272918749241),(855,97318457401482),(863,3481903),(871,927847086018904097),(872,79171951271969),(875,3547447),(876,105563720335393),(879,105563317682209),(885,3547457),(888,869297543963713689),(894,1035908187906162790),(897,3383631),(898,3481935),(904,3449175),(906,3514711),(921,3383655),(922,3449191),(923,3481959),(929,14832697501),(938,3088737),(943,7896026202252887867535),(945,8486322008206566809616),(946,8966144543353965183130),(951,1094477525533565062),(981,86441110935733452277014553),(985,614076596982460083579682824349),(986,842269349062525062),(1000,8855473083357954695207),(1018,4503145590547870250863577975439414),(1021,864771402066083904),(1023,927821796849270862),(1029,80273610948704),(1034,133605831188693),(1036,1094498968627724434),(1040,16175128798),(1042,1490998),(1054,12483739702),(1075,100952906816085069752877070),(1096,1277980),(1151,100949475365906288218857546),(1152,125359158403281),(1153,8781650092015966339210),(1155,3383583),(1158,132504104575136),(1165,19647110820264355939139598),(1167,3449209),(1172,3383599),(1176,12986944725439260139551),(1179,3088695),(1186,13624746122),(1188,3547423),(1189,11142297321521979711530),(1193,11806425149669892284448),(1198,186),(1201,106393368057717874364260432),(1202,1094477525801844870),(1204,11437526296992653131814),(1213,136905506832562),(1215,869297544836251801),(1218,3514721),(1226,12987016787981636993041),(1229,229),(1230,3383607),(1231,1445722008624758840),(1238,26599578080272879938953242),(1239,3383639),(1242,819735405792378934),(1245,29319845722928921377816598),(1246,8191286716664982528139),(1249,8191196629828960985235),(1255,9150620988537844391975),(1259,932341340804694166),(1261,136905506963634),(1265,136905507012824),(1269,1085494517078286505),(1273,121508115734677),(1278,1117025214175502509),(1282,1085498366644265136),(1295,455616342022563348727372857480),(1298,136354006221005),(1300,13872496542762075086873),(1301,108202661326189092844003375),(1303,72846562344923268971364496),(1310,279794095952431733781381193750),(1317,8892393620048958431377),(1321,1121521666306441416),(1327,132504104665261),(1333,16624574910307145563291670),(1338,106114684543121),(1344,9150454355355659141272),(1347,1094477526070509718),(1354,19647110851799450076315670),(1355,6715398548333900587023),(1364,16926990841650492131688462),(1370,29319698144468883111936022),(1375,1292586425275514912),(1383,26296202859679909463449626),(1386,96),(1392,1950088878576943126),(1409,11437373169657520209951),(1413,1040450275608510671),(1428,1855604000876593208),(1430,999886538719502471),(1434,125359158263965),(1436,1425454),(1437,11806353092076122865689),(1444,133605831139541),(1445,8191327264457341984921),(1450,29319845686869884500394006),(1451,1396214294534086678),(1454,102816082534539),(1456,123616354638624696635285538),(1459,97318457401499),(1463,289712427268365146958739079202),(1470,1121521666105204940),(1473,1121521666105114777),(1478,1089973926376145066),(1488,53199119357155448965939336),(1489,16376537261),(1492,15503966415),(1505,9187564043225576104141),(1507,106114684543133),(1508,1094477525197996179),(1509,12987052816778589241376),(1515,819754099772031030),(1523,1094477524124123270),(1528,8191178615430451503246),(1534,6715331001493094449206),(1535,819690869933482013),(1536,1116992773347090489),(1539,819684821210210321),(1540,2031736),(1544,133605831155925),(1548,119311374639250),(1551,819741997224173593),(1554,106114483224721),(1555,133603213394067),(1558,1121529913046163637),(1560,12550750355),(1561,869296444452053046),(1570,842269347921715334),(1576,1896045683048497174),(1587,1035927976296177703),(1591,927828394320977935),(1593,12617969311018801094687),(1601,8191142586633432539271),(1602,55012618834602977764950150),(1604,1071959527463968941),(1609,824256600088977543),(1617,121510397894802),(1626,716157561896435770),(1630,15503966383),(1642,16175194339),(1645,16376529068),(1648,100949106403997718168330257),(1651,8781442908838773792903),(1665,1294366),(1674,9150404799260976144438),(1676,136353804386393),(1677,7896134288640320413774),(1683,1071984816164249742),(1686,255044967790932805512935505942),(1689,7121262966551994310710),(1690,716156463526002742),(1695,136905507012792),(1697,1094475325906346131),(1699,7084252339176946802713),(1700,106115221414045),(1706,102816284000428),(1710,16175038637),(1713,124806650757288),(1738,102816082665619),(1739,1026919682631098536),(1742,8486430115490425069607),(1761,6457081089160232771719),(1763,999901932352168093),(1768,16175055023),(1774,67),(1776,16712098012),(1777,14765465781),(1791,102816216883354),(1809,9150233632238566301712),(1820,8781492448434943303822),(1823,10551893420373096783894),(1824,86441406191725022686732313),(1832,134702188167317),(1833,136904835883177),(1834,12550856883),(1840,589329584920792334981152489639),(1842,242),(1860,2040044),(1861,1687630),(1863,1572928),(1865,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568226 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14e1f684771569 0x1dc4029806f1085 0xdc427805103f6 0x72402480a50032) (w 0x13433c8d1900f2 0x1754027401980b2 0x1e4433c80390032 0x16442480591086)) (q (w 0x114c4338846806f 0x11dc2a987210e06 0x13433c8d151092 0xb402c88230106) (w 0x2a0201cc1c9006e 0x1dc401c83c9052e 0xe6026802d00b2 0x11bc14b813b028d))) (q (q (w 0x1c841828553078e 0x38fc1b2890710a6 0x7ec424808f0fa6 0xdc01c80790392) (w 0x16433c8d151046 0x640268021005a 0x13541f4858a806f 0xc3c1a786d50e2a)) (q (w 0x162201cc5cf1aaa 0xc3c303834f0046 0xd8c6aa8cdb066a 0xd8c137827d0072) (w 0x51a011c2ff078e 0x346404780230172 0x13400c803703f6 0x16433c802d0042)))) (q (q (q (w 0xd8c13780388047 0x51c18085a3078e 0x8401686790172 0x13468c8019006e) (w 0x6408384aa8033 0x153a00cc0370cf2 0x28a201cc9950d16 0x12ac30b80390eaa)) (q (w 0x336c56a8c090692 0x844cd8d0303ea 0x346401181c9006e 0x12aa01bc019009a) (w 0x6a4483817b00d6 0x5e4040807f0a5a 0x193c0d08d190cf2 0x640e480211672))) (q (q (w 0xdc0168059009a 0xc2200cc0790046 0x16413682591042 0xf240018203078e) (w 0x64016802112fe 0x6401682e28047 0x56c06c813c806f 0x336c2e68e51144a)) (q (w 0x1f7c233824a8093 0x3142026c7e50fd2 0x2d54350884918ce 0xa4135846f034a) (w 0x14b40b080fd027a 0xacc2a78c66809f 0x1a8c48386bf0e42 0x2404135807d034e))))) (q (q (q (q (w 0x134027815b09e6 0x27cc30385890bb6 0x12432f865b0a5a 0x2ce4378899b0cf2) (w 0x5840fc81c905a2 0x9dc13c80370046 0xeb41878c310612 0x104c02c8b8d006a)) (q (w 0xf2410183c7005a 0x8e00c802112fe 0x1df4088807f0295 0x26b2024c84918ce) (w 0x13e54b807f1c46 0xacc3e881d50ec5 0x69c35189070d7e 0x1640268049009e))) (q (q (w 0x7241e382d11672 0x7543bb40498792 0x1c140e2889b114a 0x178c0d386a3120e) (w 0x1f64233829a809b 0x31bc02687e90fbe 0x8c1f480490baa 0x2ce433c8b8d006a)) (q (w 0x7e40e482d100b2 0x9e4209803702c2 0xb41e482030612 0x8400c897f078e) (w 0x25fc1e3802d16ce 0x1162011c0190042 0x17a40a38d550756 0xf1c01b80230602)))) (q (q (q (w 0x64016802112fe 0xbcc49481d48047 0x17543b18a6a806f 0x1dc4088824118de) (w 0x214c01b88488093 0x164024824f0222 0x31bc2ea87e4806f 0x75449482b11296)) (q (w 0x1f4c3b587e90fbe 0x2ce43328059006e 0xc3c1d8828305a2 0x13040254037875e) (w 0x1429f8441027a 0xcf432d85c50d5e 0x47c062833f062e 0xec41d780370602))) (q (q (w 0x80c0fc80030046 0x25fc1e383c90392 0xb401080190de2 0x1602c86791336) (w 0x6669f8e5300b9 0x2432010c6151cc9 0x8b41138a5f0f66 0x82011c28700b2)) (q (w 0x161a016c4950aae 0x25ec73240379cc2 0x12e1878ae08093 0x3992026cbc91cc9) (w 0x1c000804f92ca 0x44c6f0400b8016 0xc1cb40518c3e 0xa942e58c8902d2)))))) (q (q (q (q (q (w 0x198c6b1865d0cb6 0xd601380350aca 0x12ac2c581070651 0xe54279836304de) (w 0xd409980190b4e 0x1443058607104a 0x19e418780f10cc6 0x9c000895d063a)) (q (w 0x642ad80508033 0xbbc34b80da8033 0x284001402785d2 0xbbc1748332806b) (w 0xe0c06440518cc6 0x1963118e6480a7 0x3992035c60f1cc9 0x1844732406f8c1a))) (q (q (w 0x1fe3038e6480f3 0x3992040c61f1cc9 0xc8473240838c4a 0x2665438e648117) (w 0x3992050cb491cc9 0x304473240a5902a 0x2ce6168e648157 0x399205ecc271cc9)) (q (w 0x378473240bf93b6 0x31640c8e648187 0x3992064c61b1cc9 0x1dbc73240138026) (w 0x3663b28e6481a3 0x399206dcbe71cc9 0x17473240dd86e2 0x3864f18e6480bb)))) (q (q (q (w 0x3992073c43b1cc9 0x17ec73240d581aa 0xae0158e6481d7 0x3992089c12d1cc9) (w 0x4cc732408d811a 0x3b60768e64822f 0x399208fcd431cc9 0x1ed41d840198032)) (q (w 0x34d42cb4125817a 0x1dc461286f0824f 0x76c41f87b10f22 0x7240ee81d103ae) (w 0x390427e8abe8253 0x1ec40f08848825b 0x4ce0fa883c8263 0x7843e9883f0f62))) (q (q (w 0x212442681d703da 0x30cc1e441378f22 0x301c3b840b7816e 0x4ee09b81c9016e) (w 0x1f4a0a2c1d11091 0x2ffc41f81450276 0x1f4c099883e8277 0x212442681db03de)) (q (w 0x26d2099c13b0f62 0x3ce0ba83a501e6 0x2cd407986211a69 0x6441d240f3909a) (w 0x2cd4079816d0236 0x25c07f40f3909a 0x1cc69a414782da 0x53e0df80c10297))))) (q (q (q (q (w 0x2ff40a7809308c5 0x11c0798901028e 0x6f2079c84d166a 0x3fe07f80c10296) (w 0x6f408d8c451079 0x6dc1d24147813a 0x3fc48081470322 0x11c0798003013a)) (q (w 0x30ca023c84d166a 0x66c41f83c90932 0x1ec40998771008e 0x11e0e481370276) (w 0x21243e981291079 0x2ff40cb89b481e7 0x70c05d8093012e 0x2ec5968bfc8177))) (q (q (w 0x197413a82be8177 0x63c69a80b102aa 0x3040a7807317fa 0x1ce05d80b7018e) (w 0x1cc0498097024d 0x26c0b88bd680e7 0xf601e804517fa 0x6f4028822b1a69)) (q (w 0x2f5a022c09d02e2 0x25e42680511742 0x10404b8de30231 0x2740228bfd036e) (w 0x3cc01e80730006 0xf642680470392 0x51441f80b70fa5 0x72401e87b117fe)))) (q (q (q (w 0xf40988790807b 0x29d46f18d32808b 0x7b442440739a92 0x1e440238073107e) (w 0x1e4460f8045007a 0x4cc3b8403d807a 0x15d422b403d807a 0x28ac2b985bd0b1e)) (q (w 0xd3436987050e6e 0x233c1f68017061e 0x1a94468889b18ce 0xbf40d94045868a) (w 0x19a023c5c70cc6 0xbac19280030752 0x7640b18545145e 0x198c486804700be))) (q (q (w 0x171c1178227045a 0x7bc07b40478392 0xc941d4857d00da 0x8bc113822d05f6) (w 0x17442e7804480cf 0xec59c85c70366 0x19c5e38dd1008b 0x17c0ec80470cf2)) (q (w 0x16da033c1c9121a 0x1b629f84410916 0xbf433c89fd0089 0x724486804700ce) (w 0x19c17e806d1496 0x20c32f822f044e 0x4a022c5c70cb6 0x171c097865f0ba2))))))) (q (q (q (q (q (q (w 0x171c7444045808a 0xad2022c045008f 0x2b54747867906d6 0x14b40228067803a) (w 0x171c32d86170cbe 0x8e01180471812 0x197c22082490b6d 0xbec14385c7044e)) (q (w 0x19c60440238046 0x8c0228d5d0a5a 0x2e8a011c5c71d12 0x12011c0230c2e) (w 0x7b40a64045803a 0x11c6a38876808f 0x38c01040478956 0x132c1a18e5101f6))) (q (q (w 0x2a41ab880a8043 0x94c147406d8146 0x1fea039c0070012 0x46008880b03de) (w 0x20e0548253059d 0x25e28c814907cd 0x220204dcd1b1135 0x328c32e40a383ba)) (q (w 0x7407484a5097e 0x2de2a289bc8163 0xf9a05dc3b112b9 0x266c00440c19336) (w 0x31e4cd8b7c8013 0x2e0a071c99b14a5 0x266c24140e99336 0x2564cd809481e7)))) (q (q (q (w 0xada07bc99b1b2d 0x266c06c40fb9336 0x3fe4cd85c881b3 0xa2206ec99b01b9) (w 0x266c1e041199336 0x2364cd808c824f 0x1ca028c99b00a1 0x266c04b40739336)) (q (w 0x4a6083819e812f 0x2c0a098c30f017d 0x59c00241338d4a 0x2c2c0588284826f) (w 0x151a09dcbc3018e 0x4bc002414582ce 0x51e17882cc825f 0x6a2009c0130185))) (q (q (w 0x1bac4a483c3010e 0x3260648180810f 0x51e2eb8247028d 0x162a069c08101a5) (w 0x135403e83e91a4e 0x1c844a489af0b2a 0x44412386630e56 0x19dc09a834e8293)) (q (w 0x53600c8d188297 0x203a0a7c52d0185 0x18e106821300c6 0x18da0abc6290181) (w 0x94408f415b926e 0x5a611e8128823f 0x19c206bcddd01ad 0x377400d416b9bba))))) (q (q (q (q (w 0x5b66ee82568037 0x39a00acddd0029 0xab421e40e782ce 0x4862a2812082df) (w 0x62a096c1d70259 0x1764084405980b2 0x2d627e80b48213 0x5c607081170399)) (q (w 0xf0a051c0a30fd1 0x1441664175933e 0x10407a800880a3 0x73c0ec84dd004e) (w 0x233a004c0030392 0x9e43e878103de 0x2d2a07ac4a1119d 0x1144ae417982ce))) (q (q (w 0x36402087b4808b 0x5dc01d83a90006 0x79c3e2895d0116 0x21fc36c86df0da2) (w 0x162a01dc001008a 0x25720bdc26d04f2 0x2d5c03c4183800a 0xad439586170dae)) (q (w 0x10fc06b40798a9e 0x6161468b3881af 0xb20a6c1670299 0x8f45158353061e) (w 0x62e0a58722805b 0x1e4390849501bd 0x11bc29440798a9e 0xc3c3348b2881bf)))) (q (q (q (w 0x408380790a5a 0x19e40a68c09104a 0x1e600f8c0102ce 0x257403c80051d1d) (w 0x3a3a002cad502ce 0x140f68079808a 0x52002c4ab15aa 0x56349867b0dc6)) (q (w 0x536043823506a1 0x592002c0190009 0x596002825106f2 0x532029c0530009) (w 0x117c4f5414d8dae 0x198c0a6418f828e 0x47c14780dc829b 0x59c128816500a6))) (q (q (w 0x2e60b380b880a7 0xbac22481231909 0x7c05c8095051a 0xc0a2895d031e) (w 0x2e44ae411f800a 0x129c10484ba8173 0x36409e8e39093a 0x112461881230596)) (q (w 0x198c1cc8095051a 0x25740a2801f02ce 0x14204ac0050006 0xc0b38663006a) (w 0x52401c4035800a 0xd244128c0909f6 0x19e412380351a06 0x14001801f02ce)))))) (q (q (q (q (q (w 0x2540e7811f0172 0x37201ac11f0172 0x5140c780b9001e 0x59c002800312ba) (w 0x16e44a28464801f 0x2b4129858b084a 0x8a45ae80d10802 0x112406840398cc6)) (q (w 0xe40b380dd051a 0x10040bd835e8073 0x3c01c80d10cc6 0x140018145006a) (w 0x131404b400f92ba 0x6ec0ae8155140a 0x179c0f983d9036a 0x374039828d05d6))) (q (q (w 0x25740b386630732 0xd6002800300a6 0x27ac1c880a9080d 0x2e401a814705e2) (w 0x1514002800302ce 0x5f40264035801e 0x37414680830446 0xe6331811902ce)) (q (w 0x13c03f829d0105 0xe4123810b0002 0x198c01a80b90232 0x2574002800302ce) (w 0x3e00c800f0a8a 0x10b201ac55b01cd 0x36540c04039851a 0xe4053812b1bfe)))) (q (q (q (w 0x59c33180dd051a 0x156c076404d806a 0x2f4110405182ce 0x14405382f106be) (w 0x10dc21183f680a7 0x57c51280ab0a32 0x10c058806f0042 0x10401f82750412)) (q (w 0x59c110835f015a 0x2c0028003028a 0x29c2ad80c900a6 0x51401a804d00a2) (w 0x3c4ae80050006 0x11840be821a8043 0x59c0768e551926 0x9450f4041800a))) (q (q (w 0x6dc0d8825d059e 0x4ac6ff817d0372 0x37414680410732 0xd408c800502ce) (w 0x46411040258cc6 0x3c0128663006a 0x84002800312ba 0x2e005895c8083)) (q (w 0x3ec04481930809 0x46c0548245007e 0x156c00580c50082 0x842a28035004a) (w 0x1400181670cc6 0x8600c800f12ba 0x197c0c8818d024d 0x424017800502c6))))) (q (q (q (q (w 0xeb406c83990446 0x4ac15280ff1b2a 0xa3433181450072 0x8401a816701ba) (w 0x14001895d001e 0x5343ae40258032 0x44427d836b0c66 0xd2441280791812)) (q (w 0x127430b8d0307d6 0xd7c17881670cf2 0x6401a80090442 0x5140128051014e) (w 0x14001895d001e 0x2400380d08013 0x14001895d0042 0x3446e180048013))) (q (q (w 0x8400481f102ee 0xe4ae80050006 0x2b52002c0f112b9 0xe4ae81370006) (w 0x1652004c49500b9 0xc410400f85ba 0xc22280688033 0x96345877c8043)) (q (w 0x1e52017c0031751 0xc33240358356 0x2ce40018cbc8073 0x8341578816807f) (w 0x10e38288fe8083 0x136032838d0c89 0x172028c0031ba1 0xc0c340538ab6)))) (q (q (q (w 0xee01d88d080cb 0x1a638b86d702d1 0x702037c003038d 0xc0e140738006) (w 0x20e00189c280ff 0x320a044c0030fe9 0xc59640958006 0x2a60018902812f)) (q (w 0x98a055c00307f9 0xc0cc40b98006 0x3260018100817b 0x2fc2073c00306c1) (w 0xc6e340f18006 0xe001817081f7 0x2ce207fc07d00fd 0x91459c40ad815a))) (q (q (w 0x27604e8b388203 0x2ce2057c0af1671 0x18b459c410b85de 0x25604a8b388233) (w 0x199a08dc9d71671 0x14459c411f8552 0x36606c8b3880a3 0x2ce205cc0b91671)) (q (w 0x42459c40e781ce 0x48e6738b388213 0x2ce2093c2a902b1 0x29c59c410d821a) (w 0xde1548036814f 0x2ce2068c0d11671 0x49459c412b8f6a 0x1b60368b38824b)))))))) (q (q (q (q (q (q (q (w 0x1c2043c0871671 0x4540394071803a 0x16940ab8646822b 0x1cc3af807e826f) (w 0x45209ec01d0392 0xd208ac05f02e6 0x7dc09c40358842 0x3a409b8648828b)) (q (w 0x1b408a81e8826f 0x145a036c09d0392 0x30c744852d0b86 0x4dc0638376813b) (w 0xdc2e2838b04de 0x173c2c38127023e 0x4ec00940378b3e 0xe0588002818f))) (q (q (w 0x3e405c80a90815 0x2c665180c28153 0x14c2ad806b01de 0x53c2a740538102) (w 0x2c6058805c80d7 0x2572077c12f12b9 0x5fc4ae404f809e 0x47e1d5895c822b)) (q (w 0x2572093c17712b9 0xeb44ae412f82fa 0x51e72a895c8277 0x25720a4c18512b9) (w 0x20c4ae408b8116 0x22610880888107 0x257204cc09912b9 0x2cc4ae414d9862)))) (q (q (q (w 0x53e1088cb48167 0x25720aac47d12b9 0x3644ae40ab8156 0x36e06d895c81b3) (w 0x257206ac0d512b9 0x84406740c98192 0x55e15e895c819f 0x2572015c02b12b9)) (q (w 0x29c4ae41138226 0x3b6076895c814f 0x257207dc0fb12b9 0x3444ae415982de) (w 0x4ae095895c81a3 0x2572092c12512b9 0x42c09140b7816e 0xce01980b88217))) (q (q (w 0x44410e80870eb9 0xdac33c85910202 0x741f5812b01ee 0xd2441280791a06) (w 0x52407c800b000a 0x42c06c40059812 0x3bc0e781d901a2 0x21c0028ad4810f)) (q (w 0x34b2002c0bb01f2 0x11d433c84fb0222 0x3024745801d07d6 0x141a488251a06) (w 0xec3288688800b 0x2b5402280050077 0x1408f8000800b 0x4240568032810f))))) (q (q (q (q (w 0x29c09d814d009e 0x2b3c33c4033810e 0x340c00e830f06d6 0x30240008079104a) (w 0x10a002c00502c2 0x6744dd87130a42 0x11d41f68d030222 0x1a2405181d309f6)) (q (w 0x60c03880e501ea 0xcc002801d007a 0x2c058400595aa 0x10e2ad801d0067) (w 0x1600f8051000a 0x1c2ad811f0189 0x2bc05480310236 0x3e40868119003a))) (q (q (w 0x6aa018c005014e 0x39c092404f819e 0x15540318b6080a3 0x26bc39983c312d2) (w 0xed42b186eb0dae 0x19c3958721076e 0x418782710a5e 0xfac1f6807906d6)) (q (w 0x1c844b1406389f6 0x14d423b88050036 0x254031868b0a62 0x4540ab8891012e) (w 0x13c2558051024e 0xfac60483ed09f6 0x7433c88251d16 0x14022803101d6)))) (q (q (q (w 0x5640a7401b95aa 0x11c03f80950063 0x72402280fb00da 0x10c00f80050036) (w 0x6e0828852800b 0x212201ac0351109 0xfc00240438266 0xfe08783be800b)) (q (w 0x1fe2016c02d09ad 0x2f2a020c20f0082 0xdb40ad405180ea 0x552033c1290a02) (w 0x1ba036c07f0126 0x5540fb80930272 0x51403f408780da 0x12037c09300de))) (q (q (w 0x12a43cb4037806e 0xfb401640939b3a 0x7a405e8010805b 0x1fc014809f00be) (w 0x460e480b700e6 0x32c42480b50f21 0x16c43e40299552 0x1e543eb883f10e2)) (q (w 0x1e5403a812c80b7 0x210a039c87710e2 0x214a04ac79706d2 0x246c35082d90296) (w 0x27e00280911c7e 0x141b4802d0f41 0xb639a87110cee 0x21243c880b5109d)))))) (q (q (q (q (q (w 0x1471f86a1005a 0x21f40348034805b 0x6403940358f2a 0x143eb801d0cf2) (w 0xdcc098835280d3 0x156c43e805b047a 0x40c350867700d2 0x20fc43887950f56)) (q (w 0x16e2e080050fae 0x214a034c1351479 0xd8c00c8b0312a6 0x1ce33c800501a6) (w 0x173c3c880df10ad 0x10c04f8b031262 0x1c8403983731a32 0x241c18786770dc6))) (q (q (w 0x1471f80170d42 0x6445240438cf2 0x10c3cb884300d2 0x1704002801d011e) (w 0xc3c014404380b6 0x14048802d002e 0x52014c08f0cf2 0x3c36a899d010a)) (q (w 0x367404a809b0126 0x22743fe87971086 0x7433c808f0052 0x16c2e080050086) (w 0x11a007c01f1a06 0xd8c069401581f6 0x5c36b830f069e 0x1e5443b85790e56)))) (q (q (q (w 0x4f400380da8053 0x11c0f4812700de 0x5c0258716800f 0x21f4210823d086a) (w 0x1c01480750032 0xdbc41f8005001e 0x1e5443b801d0cf2 0x21dc0c580508053)) (q (w 0xd40038019110a 0xdbc0148373110a 0x14007801d0cf2 0x1a2014c01f107e) (w 0x1e74424802d820e 0xe5c1138cda806b 0x4c040844f01a6 0x1e5c01688428087))) (q (q (w 0x34641a4803500c2 0xdcc00e8679000e 0xa400780050086 0x26bc390806a805b) (w 0x125408b84f300aa 0x19e4069805d072e 0x1c01c80d519aa 0x3c01680190026)) (q (w 0x62425b80d6806b 0x154c59d8651082a 0x1b8c0a181410a9e 0x1b544ce8693130a) (w 0x228c04d81070126 0x22743cb8843012a 0x1c33c8005006a 0xb400c80290026))))) (q (q (q (q (w 0x2426b4035801e 0xfb41a886d50e2a 0x319c467810706d2 0xd43ce889b1092) (w 0x6466a80130cf2 0xb401480050072 0x12ac1f6804e8013 0x641f58c091d16)) (q (w 0x19e4003882501d6 0x3c0168009003a 0x12ac187842a800f 0x1a004c0170692) (w 0x156c0764007803e 0x21dc02b8874801f 0x221200bc7d70f2a 0x20fc440887d027e))) (q (q (w 0x5ac2ff40298f2a 0x134c256891b019a 0xf340ba87e50f42 0xd3c1a889cf047a) (w 0x247c34880410036 0x241c494899d135e 0xb644a986e30dca 0x19e41b98029011e)) (q (w 0x17426d80208037 0x1744229800d0186 0x38a006c0a101e6 0x45c1fa83e108e6) (w 0x324069839704de 0x74227800708a6 0x21240b688568043 0x14425879110a6)))) (q (q (q (w 0x19e400b800901d6 0x740108005011e 0x5e00384530192 0x2dba010c01d00a6) (w 0xb5463984ad066e 0x1404067806705a6 0x23e43e88225007e 0x214c3d288dd102e)) (q (w 0xdcc014801b0fd2 0x19e400280170042 0x1c22980c9003a 0x174401c401781d6) (w 0x170400380170037 0x740048678802f 0x1a004c079000a 0x2092004c0090036))) (q (q (w 0x1c00484530192 0x72400a8016800f 0xe2003c045000e 0x1e2004c03719aa) (w 0x2b3c4ce8e930712 0x12433c830f1606 0x30405284bd00ca 0x3841b185a50e86)) (q (w 0x3a2422680e9026e 0x1400380810186 0x8c03d80dc802b 0x167c0268081018e) (w 0xa00ac015000e 0x17404580b10a26 0x156c001c007017e 0x3062010c015002f))))))) (q (q (q (q (q (w 0x174046808b0a26 0x2cc0038023017e 0x5600a855b0042 0x214c04e802f1085) (w 0x26004883f000a 0x22c058800d0025 0x242ad8003017e 0xe68180151092)) (q (w 0x26744c282c31651 0xc3c58184fb0daa 0x456a836b0cf2 0xc03c8c09003a) (w 0xec00f8d03104a 0xd2404e8e8a8007 0x1401c85d515aa 0xc0a004c01900f2))) (q (q (w 0x17545e5846f0242 0x3f43748e8b130a 0xb6454a895300c2 0xd2433c836b09f6) (w 0x2b5400e88251812 0x4187800b000a 0x64004800300f2 0x4434f80308013)) (q (w 0xc4043400b8392 0x7407d805f012e 0x1c00481c90106 0x3600b80098006) (w 0x22403e847502a1 0x1bc03f86fd0ffe 0x2ac04b81f7000a 0x1bc4058679000e)))) (q (q (q (w 0x1c0f880fa8023 0x1b408a8156802b 0x1c0fb80970156 0xe9c41240178006) (w 0x60008c0900ee 0x3400b859d00f2 0x42006c009000a 0xb640188007012e)) (q (w 0x1404b83491d1e 0x20c005801d0012 0xc003800d0392 0x54409380fe8023) (w 0x167402f86cf0bc6 0xf40058011004e 0x1400681c900e2 0x2e0048003000e))) (q (q (w 0x242ad80130065 0x11dc28a8ce0801b 0x21f43ba8871110a 0x94031401190ee) (w 0x456a889105ae 0x546048e8b104a 0x7433c80110006 0x140048017001a)) (q (w 0x3ea000c00b0036 0x5c000805f0392 0x5e400740018006 0x44c12a80f102a6) (w 0x45409780590056 0x2642b8835d0396 0xc0008147023a 0x45000e))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568226 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,Z817,Z1791,Z2922⟩,⟨⟨Z309,Z4075,Z309,Z309⟩,Z1021,Z2031,Z3352⟩,⟨Z517,Z1226,Z2233,Z3651⟩,⟨(R Z666 u109 109),Z1427,Z2633,Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u98 Z1829 98),Z2994⟩,⟨⟨Z336,Z4108,Z336,Z336⟩,(R u82 Z1103 82),Z2093,Z3463⟩,⟨Z546,Z1280,(R u61 Z2284 61),Z3758⟩,⟨Z724,Z1446,Z2679,Z3934⟩⟩,⟨⟨⟨Z176,Z4036,Z176,Z176⟩,Z941,(R u34 Z1923 34),Z3117⟩,⟨⟨Z401,(R Z4126 u109 109),Z401,Z401⟩,Z1167,(R u98 Z2154 98),Z3542⟩,⟨Z588,(R u82 Z1329 82),(R u127 Z2425 127),Z3826⟩,⟨(R Z773 u95 95),(R (R Z1630 u31 31) u64 64),(R u61 Z2720 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4056 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),Z2003,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1200,Z2203,Z3613⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z790,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3999 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z827 u112 112),(R Z1795 u97 97),Z2948⟩,⟨⟨Z316,Z4081,Z316,Z316⟩,Z1039,Z2047,Z3397⟩,⟨Z524,Z1231,Z2247,Z3688⟩,⟨Z690,Z1432,(R Z2644 u123 123),Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z907 82),(R u98 Z1839 98),(R u126 Z3003 126)⟩,⟨⟨Z343,Z4112,Z343,Z343⟩,Z1129,Z2117,Z3488⟩,⟨Z551,Z1288,(R u61 Z2296 61),Z3763⟩,⟨(R (R Z749 u31 31) u47 47),(R u61 Z1467 61),Z2683,Z3938⟩⟩,⟨⟨⟨Z186,(R Z4041 u112 112),Z186,Z186⟩,Z951,(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z405,(R Z4130 u109 109),Z405,Z405⟩,(R Z1177 u95 95),(R u98 Z2161 98),Z3559⟩,⟨Z597,Z1349,Z2446,Z3831⟩,⟨Z777,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2795,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z983 18),Z2008,Z3318⟩,⟨⟨(R u65 Z447 65),(R Z4153 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,(R Z2217 u123 123),Z3618⟩,⟨Z622,Z1400,(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨Z794,Z1746,Z2889,Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4006,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z320,Z4095,Z320,Z320⟩,Z1057,(R Z2059 u112 112),Z3434⟩,⟨Z531,Z1260,Z2258,Z3719⟩,⟨Z704,Z1438,Z2652,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z914 82),Z1854,Z3091⟩,⟨⟨Z349,Z4117,Z349,Z349⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3495⟩,⟨Z557,(R u18 Z1297 18),Z2333,Z3774⟩,⟨Z754,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2693,Z3944⟩⟩,⟨⟨⟨Z194,(R Z4045 u117 117),Z194,Z194⟩,Z961,(R u98 Z1950 98),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4136 u112 112) u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨Z608,(R (R Z1366 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),(R u127 Z2840 127),Z3963⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4067,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z999 82),Z2013,Z3325⟩,⟨⟨(R Z484 u2 2),(R Z4158 u117 117),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1215,(R Z2222 u123 123),Z3633⟩,⟨Z643,Z1412,(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨Z804,Z1770,(R Z2906 u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4010,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1814 34),Z2968⟩,⟨⟨Z332,(R Z4104 u109 109),Z332,Z332⟩,(R u18 Z1081 18),Z2076,Z3449⟩,⟨Z542,Z1268,(R Z2270 u112 112),Z3726⟩,⟨(R Z720 u94 94),Z1442,Z2665,Z3929⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4031,(R Z164 u2 2),(R Z164 u2 2)⟩,Z926,Z1905,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z378,Z4121,Z378,Z378⟩,Z1158,(R u34 Z2137 34),Z3524⟩,⟨Z562,(R u18 Z1308 18),(R Z2354 u62 62),Z3792⟩,⟨Z765,(R Z1525 u62 62),Z2699,Z3949⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4050,(R u1 Z211 1),(R u1 Z211 1)⟩,Z965,(R (R Z1982 u47 47) u55 55),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4143 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1191,Z2197,Z3582⟩,⟨Z614,Z1375,Z2513,Z3862⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),(R u127 Z2852 127),Z3969⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4071,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1009 82),Z2021,Z3335⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1222,Z2228,Z3642⟩,⟨Z650,Z1423,Z2623,Z3907⟩,⟨Z809,Z1780,(R Z2911 u128 128),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3996,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z820,Z1792,(R u61 Z2930 61)⟩,⟨⟨Z310,Z4076,Z310,Z310⟩,Z1023,Z2040,Z3359⟩,⟨Z518,Z1227,Z2235,Z3680⟩,⟨Z671,Z1428,Z2636,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z902 82),(R u98 Z1836 98),Z2995⟩,⟨⟨Z340,(R Z4109 u117 117),Z340,Z340⟩,(R u82 Z1109 82),Z2106,Z3464⟩,⟨Z547,Z1282,(R u61 Z2286 61),Z3760⟩,⟨(R Z746 u47 47),Z1447,Z2680,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z177,Z4038,Z177,Z177⟩,Z948,(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z402,(R Z4127 u109 109),Z402,Z402⟩,Z1168,(R u98 Z2157 98),Z3543⟩,⟨Z590,(R u82 Z1334 82),(R u127 Z2427 127),Z3828⟩,⟨(R Z774 u95 95),(R (R Z1631 u31 31) u64 64),Z2753,Z3955⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z972 18),Z2005,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,Z2207,Z3614⟩,⟨Z619,Z1394,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z791,(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4000 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z828 u112 112),(R Z1796 u97 97),Z2958⟩,⟨⟨Z317,(R Z4083 u109 109),Z317,Z317⟩,Z1048,Z2053,Z3399⟩,⟨Z525,Z1232,Z2252,Z3697⟩,⟨Z692,Z1433,(R Z2645 u123 123),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z909 82),(R u98 Z1840 98),(R u126 Z3004 126)⟩,⟨⟨Z344,(R Z4114 u109 109),Z344,Z344⟩,Z1135,(R u34 Z2122 34),Z3489⟩,⟨Z554,(R u18 Z1290 18),(R Z2298 u47 47),Z3764⟩,⟨(R (R Z750 u31 31) u47 47),Z1490,Z2690,Z3940⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4042,(R Z190 u66 66),(R Z190 u66 66)⟩,Z952,(R u98 Z1943 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z406,(R Z4131 u109 109),Z406,Z406⟩,(R Z1179 u95 95),(R u98 Z2163 98),Z3560⟩,⟨Z598,(R Z1362 u31 31),Z2453,Z3832⟩,⟨Z778,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u126 Z2799 126),Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z984 18),Z2009,Z3319⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,(R Z2219 u123 123),Z3619⟩,⟨Z631,Z1401,(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨Z795,Z1754,Z2897,Z3978⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4007 u117 117),Z88,Z88⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),(R Z2962 u123 123)⟩,⟨⟨Z328,Z4097,Z328,Z328⟩,Z1063,(R Z2063 u112 112),Z3437⟩,⟨Z536,Z1262,Z2259,Z3721⟩,⟨Z706,Z1439,Z2655,Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R Z916 u66 66) 82),Z1855,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3496⟩,⟨Z558,(R u18 Z1299 18),Z2338,Z3784⟩,⟨Z757,(R (R Z1499 u95 95) u125 125),Z2694,Z3945⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4046,(R u1 Z205 1),(R u1 Z205 1)⟩,Z962,Z1958,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z417 1),(R Z4137 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1184,(R (R Z2193 u47 47) u59 59),Z3577⟩,⟨Z610,(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3858⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),(R u127 Z2841 127),Z3964⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,(R u82 Z1000 82),Z2016,Z3327⟩,⟨⟨Z486,(R Z4159 u117 117),Z486,Z486⟩,Z1216,Z2223,Z3635⟩,⟨Z645,Z1413,(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨Z805,Z1777,(R Z2907 u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z2969⟩,⟨⟨Z333,(R Z4105 u112 112),Z333,Z333⟩,(R u18 Z1082 18),Z2077,Z3452⟩,⟨Z543,Z1273,(R Z2271 u112 112),Z3741⟩,⟨(R Z721 u94 94),Z1443,Z2670,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4032,(R Z165 u2 2),(R Z165 u2 2)⟩,Z934,(R u34 Z1910 34),Z3111⟩,⟨⟨Z383,Z4122,Z383,Z383⟩,Z1159,(R u98 Z2145 98),Z3536⟩,⟨Z563,(R u82 Z1316 82),(R u126 Z2374 126),Z3794⟩,⟨Z768,Z1606,(R u61 Z2709 61),Z3950⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4053,(R u1 Z212 1),(R u1 Z212 1)⟩,Z966,(R (R Z1983 u47 47) u55 55),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4144 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,Z2198,Z3586⟩,⟨Z615,(R (R Z1389 u95 95) u123 123),(R (R Z2537 u97 97) u117 117),Z3863⟩,⟨Z786,(R u98 Z1735 98),(R Z2855 u117 117),Z3970⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4072,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1010 82),Z2025,Z3337⟩,⟨⟨(R Z510 u66 66),Z4165,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1223,Z2229,Z3644⟩,⟨Z652,Z1424,Z2627,(R Z3908 u109 109)⟩,⟨Z811,Z1781,Z2912,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3997 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z825 u112 112),(R Z1793 u97 97),Z2946⟩,⟨⟨Z314,Z4077,Z314,Z314⟩,Z1027,Z2041,Z3378⟩,⟨Z519,Z1228,Z2240,Z3684⟩,⟨Z679,Z1429,(R Z2641 u123 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z903 82),(R u98 Z1837 98),(R u126 Z2997 126)⟩,⟨⟨Z341,Z4110,Z341,Z341⟩,(R u82 Z1115 82),(R (R Z2112 u97 97) u109 109),Z3465⟩,⟨Z548,Z1285,(R u61 Z2293 61),Z3761⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 Z1456 61),Z2681,Z3936⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,Z949,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z403,(R (R Z4128 u109 109) u117 117),Z403,Z403⟩,Z1171,(R u98 Z2158 98),Z3547⟩,⟨Z593,Z1341,(R u127 Z2428 127),Z3829⟩,⟨(R Z775 u95 95),Z1649,(R u126 Z2793 126),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z973 18),Z2006,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,Z2211,Z3616⟩,⟨Z620,Z1395,(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨Z792,(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4004,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z318,(R Z4085 u112 112),Z318,Z318⟩,Z1051,Z2056,Z3412⟩,⟨Z529,Z1233,Z2253,Z3706⟩,⟨Z701,Z1436,(R Z2646 u123 123),Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R u98 Z1841 98),Z3015⟩,⟨⟨Z345,(R Z4115 u112 112),Z345,Z345⟩,(R Z1150 u31 31),(R u34 Z2125 34),Z3491⟩,⟨Z555,(R u18 Z1293 18),Z2329,Z3765⟩,⟨Z751,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2691,Z3941⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4043,(R Z191 u66 66),(R Z191 u66 66)⟩,Z953,(R u98 Z1948 98),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R u1 Z411 1),(R Z4134 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1180 u95 95),Z2166,Z3561⟩,⟨Z603,(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3848⟩,⟨Z779,(R (R Z1657 u95 95) u128 128),(R Z2802 u117 117),Z3961⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),Z2010,Z3321⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,(R Z2220 u123 123),Z3620⟩,⟨Z633,Z1404,Z2594,Z3899⟩,⟨Z796,Z1763,Z2898,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4008 u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1812 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z330,Z4099,Z330,Z330⟩,(R Z1072 u117 117),Z2064,Z3439⟩,⟨Z539,Z1265,Z2265,Z3722⟩,⟨(R Z718 u94 94),Z1440,Z2656,Z3925⟩⟩,⟨⟨⟨Z139,(R Z4029 u117 117),Z139,Z139⟩,Z917,Z1866,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z374,(R Z4119 u117 117),Z374,Z374⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3500⟩,⟨Z559,(R u18 Z1305 18),Z2342,Z3787⟩,⟨Z759,Z1512,Z2696,Z3946⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4047,(R u1 Z206 1),(R u1 Z206 1)⟩,Z963,Z1965,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u1 Z420 1),(R Z4138 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1187,(R (R Z2195 u47 47) u59 59),Z3578⟩,⟨Z612,Z1369,(R Z2461 u64 64),Z3860⟩,⟨Z783,(R u34 (R u1 Z1669 1) 34),(R u127 Z2849 127),Z3965⟩⟩,⟨⟨⟨Z287,(R Z4069 u109 109),Z287,Z287⟩,(R u82 Z1007 82),Z2019,Z3328⟩,⟨⟨Z497,(R Z4160 u117 117),Z497,Z497⟩,Z1217,Z2224,Z3639⟩,⟨Z646,Z1418,(R (R Z2620 u55 55) u59 59),Z3903⟩,⟨Z806,Z1778,(R Z2909 u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z890 18),(R u98 Z1827 98),(R Z2990 u62 62)⟩,⟨⟨Z334,Z4106,Z334,Z334⟩,(R u18 Z1087 18),Z2080,Z3460⟩,⟨Z544,Z1274,(R Z2275 u112 112),Z3745⟩,⟨(R Z722 u94 94),Z1444,Z2673,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,Z935,(R u34 Z1912 34),Z3112⟩,⟨⟨Z388,(R (R Z4124 u109 109) u112 112),Z388,Z388⟩,Z1161,(R u98 Z2148 98),Z3539⟩,⟨Z564,(R u82 Z1322 82),(R u126 Z2375 126),Z3800⟩,⟨(R Z771 u95 95),Z1617,(R u61 Z2717 61),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4054,(R u1 Z213 1),(R u1 Z213 1)⟩,Z967,(R (R Z1984 u47 47) u55 55),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4145,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1197,Z2200,Z3602⟩,⟨Z616,(R (R Z1390 u95 95) u123 123),(R (R Z2539 u97 97) u117 117),Z3864⟩,⟨Z787,(R u98 Z1736 98),Z2859,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z300,Z4073,Z300,Z300⟩,(R u82 Z1011 82),Z2026,Z3339⟩,⟨Z512,Z1224,Z2230,Z3645⟩,⟨Z656,Z1425,Z2630,(R Z3909 u112 112)⟩,⟨Z814,Z1789,(R u61 Z2918 61),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3998 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z826 u112 112),(R Z1794 u97 97),Z2947⟩,⟨⟨Z315,Z4079,Z315,Z315⟩,Z1038,Z2043,Z3395⟩,⟨Z522,Z1230,Z2242,Z3686⟩,⟨Z681,Z1430,(R Z2642 u123 123),Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z906 82),(R u98 Z1838 98),(R u126 Z2998 126)⟩,⟨⟨Z342,Z4111,Z342,Z342⟩,(R u82 Z1121 82),(R (R Z2115 u97 97) u109 109),Z3467⟩,⟨Z550,Z1286,(R u61 Z2295 61),Z3762⟩,⟨(R (R Z748 u31 31) u47 47),(R u61 Z1457 61),Z2682,Z3937⟩⟩,⟨⟨⟨Z185,(R Z4040 u109 109),Z185,Z185⟩,Z950,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z404,(R Z4129 u109 109),Z404,Z404⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3553⟩,⟨Z594,Z1343,(R (R Z2430 u109 109) u112 112),Z3830⟩,⟨(R Z776 u95 95),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u126 Z2794 126),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4060 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z982 18),Z2007,Z3317⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1210,Z2214,Z3617⟩,⟨Z621,Z1399,(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨Z793,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2884 u55 55) u64 64),(R Z3976 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z319,(R Z4093 u117 117),Z319,Z319⟩,Z1052,(R Z2058 u112 112),Z3424⟩,⟨Z530,Z1235,Z2257,Z3716⟩,⟨Z702,Z1437,Z2647,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4025 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z912 82),Z1850,Z3071⟩,⟨⟨Z346,Z4116,Z346,Z346⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),Z3493⟩,⟨Z556,(R u18 Z1296 18),Z2330,Z3771⟩,⟨Z752,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2692,Z3942⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4044,(R Z193 u66 66),(R Z193 u66 66)⟩,Z960,(R u98 Z1949 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z414 1),(R Z4135 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1181 u95 95),Z2170,Z3572⟩,⟨Z607,(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),(R u127 Z2837 127),Z3962⟩⟩,⟨⟨⟨Z247,Z4065,Z247,Z247⟩,(R u82 Z998 82),Z2011,Z3324⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,(R Z2221 u123 123),Z3632⟩,⟨Z634,Z1407,Z2604,Z3900⟩,⟨Z797,Z1769,Z2901,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4009,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2965⟩,⟨⟨Z331,Z4103,Z331,Z331⟩,Z1076,Z2065,Z3445⟩,⟨Z541,Z1267,Z2269,Z3724⟩,⟨Z719,Z1441,Z2664,Z3928⟩⟩,⟨⟨⟨Z159,Z4030,Z159,Z159⟩,Z922,(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z377,Z4120,Z377,Z377⟩,Z1156,(R u34 Z2135 34),Z3521⟩,⟨Z561,(R u18 Z1306 18),Z2344,Z3789⟩,⟨Z763,Z1514,Z2697,Z3947⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,Z964,(R (R Z1979 u47 47) u55 55),(R u126 Z3220 126)⟩,⟨⟨(R u1 Z421 1),(R Z4139 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z613,Z1370,Z2488,Z3861⟩,⟨Z784,(R u34 Z1721 34),(R u127 Z2850 127),Z3966⟩⟩,⟨⟨⟨Z288,(R Z4070 u112 112),Z288,Z288⟩,(R u82 Z1008 82),Z2020,Z3333⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1218,Z2226,Z3641⟩,⟨Z647,Z1421,Z2621,Z3906⟩,⟨Z808,Z1779,(R Z2910 u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R u126 Z2992 126)⟩,⟨⟨Z335,Z4107,Z335,Z335⟩,(R u18 Z1093 18),Z2089,Z3462⟩,⟨Z545,Z1277,(R u61 Z2282 61),Z3756⟩,⟨(R Z723 u94 94),Z1445,Z2678,Z3933⟩⟩,⟨⟨⟨Z175,Z4035,Z175,Z175⟩,Z940,(R u34 Z1916 34),Z3113⟩,⟨⟨Z400,(R Z4125 u109 109),Z400,Z400⟩,Z1165,(R u98 Z2151 98),Z3540⟩,⟨Z565,(R u82 Z1323 82),(R (R Z2377 u109 109) u112 112),Z3823⟩,⟨Z772,(R (R Z1629 u31 31) u64 64),(R u61 Z2718 61),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4055 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,Z2002,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,Z2201,Z3603⟩,⟨Z617,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z789,(R u98 Z1737 98),Z2878,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z308,(R Z4074 u117 117),Z308,Z308⟩,(R u82 Z1012 82),Z2029,Z3341⟩,⟨Z513,Z1225,Z2231,Z3649⟩,⟨Z658,Z1426,Z2632,Z3911⟩,⟨Z815,Z1790,(R u61 Z2919 61),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
