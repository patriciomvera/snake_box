import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 1504246261309063238) (lf 133052584837166) (lf 1161964990027153418)) (node (lf 102815008792731) (lf 12839352759550854397980) (lf 102815008792731) (lf 102815008792731)) (node (lf 1400875) (lf 3187075) (lf 1400875) (lf 1400875)) (node (lf 1531963) (lf 3252619) (lf 1531963) (lf 1531963))) (node (node (lf 1171471) (lf 1728595) (lf 15369453626) (lf 1171471)) (node (lf 87421510402190) (lf 1612345848116297798) (lf 87421510402190) (lf 87421510402190)) (node (lf 96768768688294) (lf 3277107) (lf 96768768688294) (lf 96768768688294)) (node (lf 532511) (lf 9664225296) (lf 532511) (lf 532511))) (node (node (lf 5570256915) (lf 1761367) (lf 15369683030) (lf 5570256915)) (node (lf 88521357598865) (lf 1630361895557480490) (lf 88521357598865) (lf 88521357598865)) (node (lf 102816619602099) (lf 3473751) (lf 102816619602099) (lf 102816619602099)) (node (lf 125358554317000) (lf 117658213859356) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 14429659287) (lf 729161) (lf 14429659287) (lf 14429659287)) (node (lf 11745435815) (lf 134706483585203) (lf 11745435815) (lf 11745435815)) (node (lf 101167352135830) (lf 3408231) (lf 101167352135830) (lf 101167352135830)) (node (lf 129207314800843) (lf 133051511095326) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1630351) (lf 114363102478534) (lf 113261912113206) (lf 1630351)) (node (lf 1286173) (lf 193519952724000) (lf 1286173) (lf 1286173)) (node (lf 129205167055019) (lf 3293443) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366643826858) (lf 3506553) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11745239183) (lf 50033618214931) (lf 13825065024) (lf 11745239183)) (node (lf 4362346527) (lf 127558852821158) (lf 4362346527) (lf 4362346527)) (node (lf 1450033) (lf 3178821) (lf 1450033) (lf 1450033)) (node (lf 450607) (lf 102264782405656) (lf 450607) (lf 450607))) (node (node (lf 10182981059645553156114) (lf 1540278906820018198) (lf 126458467762266) (lf 10182981059645553156114)) (node (lf 417827) (lf 129207784521898) (lf 417827) (lf 417827)) (node (lf 7852171315) (lf 3440987) (lf 7852171315) (lf 7852171315)) (node (lf 56630687948871) (lf 128653330300956) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 118209782210711) (lf 1558296054712647754) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282355879) (lf 134156727763122) (lf 12282355879) (lf 12282355879)) (node (lf 4362543159) (lf 3391851) (lf 4362543159) (lf 4362543159)) (node (lf 5436448843) (lf 14630469667) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 891803995751956616) (lf 1712209) (lf 15369420854) (lf 891803995751956616)) (node (lf 2080595991) (lf 133606435250403) (lf 2080595991) (lf 2080595991)) (node (lf 11879686315) (lf 3522833) (lf 11879686315) (lf 11879686315)) (node (lf 35738221977629) (lf 3416479) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 13892837519) (lf 133055269994707) (lf 1876032) (lf 13892837519)) (node (lf 2214830097) (lf 860263) (lf 2214830097) (lf 2214830097)) (node (lf 4362477585) (lf 3440973) (lf 4362477585) (lf 4362477585)) (node (lf 11806208974138999439392) (lf 119856968712216) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 47830433718291) (lf 118761685827734) (lf 128658296356966) (lf 47830433718291)) (node (lf 1876137) (lf 202317388120112) (lf 1876137) (lf 1876137)) (node (lf 16443187381) (lf 3375457) (lf 16443187381) (lf 16443187381)) (node (lf 15503909063) (lf 10603724830) (lf 15503909063) (lf 15503909063))) (node (node (lf 84628054252200188107210772) (lf 121510733439131) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7046766631) (lf 7852679221) (lf 7046766631) (lf 7046766631)) (node (lf 4362543129) (lf 3441009) (lf 4362543129) (lf 4362543129)) (node (lf 7315529805) (lf 11677491246) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 24740957888523) (lf 5436465169) (lf 12482773050) (lf 24740957888523)) (node (lf 88521357615247) (lf 1876195) (lf 88521357615247) (lf 88521357615247)) (node (lf 15906250925) (lf 3195173) (lf 15906250925) (lf 15906250925)) (node (lf 12685107357) (lf 95667175669776) (lf 12685107357) (lf 12685107357))) (node (node (lf 82209907429036952849055752) (lf 14564368595) (lf 13825065027) (lf 82209907429036952849055752)) (node (lf 4362346521) (lf 128108407095464) (lf 4362346521) (lf 4362346521)) (node (lf 97318457376912) (lf 3457359) (lf 97318457376912) (lf 97318457376912)) (node (lf 811075) (lf 95667980976156) (lf 811075) (lf 811075))) (node (node (lf 10671562903) (lf 729175) (lf 10671562903) (lf 10671562903)) (node (lf 125356406571176) (lf 1666395641519816786) (lf 125356406571176) (lf 125356406571176)) (node (lf 101717107859607) (lf 3490145) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033081294923) (lf 10604027934) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 7969822186296669536392) (lf 120410617757850) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15637749927) (lf 206715971371064) (lf 15637749927) (lf 15637749927)) (node (lf 101717040857256) (lf 3359091) (lf 101717040857256) (lf 101717040857256)) (node (lf 15906480331) (lf 11677769774) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1630345) (lf 1504246261309063182) (lf 102266795671606) (lf 1630345)) (node (lf 120407194837147) (lf 14832853149) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816082665643) (lf 3195139) (lf 102816082665643) (lf 102816082665643)) (node (lf 3959840811) (lf 3375481) (lf 3959840811) (lf 3959840811))) (node (node (lf 43433863553039) (lf 50033618231379) (lf 126456320278586) (lf 43433863553039)) (node (lf 1318945) (lf 1612345848116297766) (lf 1318945) (lf 1318945)) (node (lf 96768768688270) (lf 3309875) (lf 96768768688270) (lf 96768768688270)) (node (lf 483383) (lf 86871619387416) (lf 483383) (lf 483383))) (node (node (lf 15944596496403) (lf 1540279456911474758) (lf 128657222615126) (lf 15944596496403)) (node (lf 88521290514584) (lf 129207851638955) (lf 88521290514584) (lf 88521290514584)) (node (lf 133603213631667) (lf 3539287) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630279) (lf 119857237147676) (lf 1630279) (lf 1630279))) (node (node (lf 118209782161559) (lf 729113) (lf 118209782161559) (lf 118209782161559)) (node (lf 127005338443943) (lf 133605898215603) (lf 127005338443943) (lf 127005338443943)) (node (lf 101167352037526) (lf 3424615) (lf 101167352037526) (lf 101167352037526)) (node (lf 119860593524939) (lf 11677319203) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 1368215) (lf 114363102478478) (lf 117659958689846) (lf 1368215)) (node (lf 51131384569877) (lf 1585317652275527712) (lf 51131384569877) (lf 51131384569877)) (node (lf 128654538801323) (lf 3482023) (lf 128654538801323) (lf 128654538801323)) (node (lf 103366643826842) (lf 3539321) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 96217938927759) (lf 63228026183699) (lf 14362001472) (lf 96217938927759)) (node (lf 35736342732825) (lf 127558852591782) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362477615) (lf 3195205) (lf 4362477615) (lf 4362477615)) (node (lf 450591) (lf 10201071640) (lf 450591) (lf 450591))) (node (node (lf 116560313385109) (lf 119311441748167) (lf 128657491050586) (lf 116560313385109)) (node (lf 10773348927599370633250) (lf 1941613) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12416622771) (lf 3473755) (lf 12416622771) (lf 12416622771)) (node (lf 15503794375) (lf 95668115193886) (lf 15503794375) (lf 15503794375))) (node (node (lf 14429905047) (lf 1558296054712647706) (lf 14429905047) (lf 14429905047)) (node (lf 127005875364007) (lf 133605831098546) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825655833) (lf 3457387) (lf 3825655833) (lf 3825655833)) (node (lf 6241755211) (lf 100067235512366) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 40133852274697) (lf 5436465225) (lf 126456051843126) (lf 40133852274697)) (node (lf 2080595983) (lf 128658297356515) (lf 2080595983) (lf 2080595983)) (node (lf 12684992683) (lf 3178773) (lf 12684992683) (lf 12684992683)) (node (lf 35738221912093) (lf 3383707) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 13892968591) (lf 133055538430163) (lf 15435874368) (lf 13892968591)) (node (lf 4362346525) (lf 7047274569) (lf 4362346525) (lf 4362346525)) (node (lf 97318524526737) (lf 3359055) (lf 97318524526737) (lf 97318524526737)) (node (lf 581699) (lf 15369175064) (lf 581699) (lf 581699))) (node (node (lf 47830836387863) (lf 118211594469526) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482925) (lf 202317387923504) (lf 1482925) (lf 1482925)) (node (lf 31339772796951) (lf 3408225) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047028745) (lf 10603749406) (lf 7047028745) (lf 7047028745))) (node (node (lf 84628054252200188107210760) (lf 121510733373595) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7046766601) (lf 16443662517) (lf 7046766601) (lf 7046766601)) (node (lf 3825541145) (lf 3457393) (lf 3825541145) (lf 3825541145)) (node (lf 100344827939109294114947084) (lf 113261375242286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)))) (node (node (node (lf 24740957921293) (lf 663625) (lf 12482797626) (lf 24740957921293)) (node (lf 87971601793174) (lf 1908965) (lf 87971601793174) (lf 87971601793174)) (node (lf 8707709976289488486540) (lf 3309861) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 532539) (lf 100065222246416) (lf 532539) (lf 532539))) (node (node (lf 114910844690577) (lf 14832804051) (lf 14362001475) (lf 114910844690577)) (node (lf 4362346513) (lf 1925227) (lf 4362346513) (lf 4362346513)) (node (lf 97318323159184) (lf 3359063) (lf 97318323159184) (lf 97318323159184)) (node (lf 11953940565911115726914) (lf 100066027552796) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 100615985504407) (lf 5973401625) (lf 100615985504407) (lf 100615985504407)) (node (lf 1368103) (lf 1666395641519816754) (lf 1368103) (lf 1368103)) (node (lf 100617327796375) (lf 3514795) (lf 100617327796375) (lf 100617327796375)) (node (lf 58829979639883) (lf 15369224222) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1269787) (lf 1810525) (lf 1269787) (lf 1269787)) (node (lf 12416589993) (lf 206715166064696) (lf 12416589993) (lf 12416589993)) (node (lf 101717040857240) (lf 3391859) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832771277) (lf 15369355310) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1237135) (lf 1504246261309030414) (lf 12214337590) (lf 1237135)) (node (lf 120409073901723) (lf 193520221224992) (lf 120409073901723) (lf 120409073901723)) (node (lf 129204361732267) (lf 3227907) (lf 129204361732267) (lf 129204361732267)) (node (lf 103916399648923) (lf 3424633) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 9961448981879765196810) (lf 63228026200147) (lf 133053390143546) (lf 9961448981879765196810)) (node (lf 35736342749213) (lf 1612345848116068390) (lf 35736342749213) (lf 35736342749213)) (node (lf 96768768655502) (lf 3522881) (lf 96768768655502) (lf 96768768655502)) (node (lf 483375) (lf 95667712540696) (lf 483375) (lf 483375))) (node (node (lf 29139004497941) (lf 1540279456911474710) (lf 14630559834) (lf 29139004497941)) (node (lf 88521156264080) (lf 129758144512170) (lf 88521156264080) (lf 88521156264080)) (node (lf 133053390684339) (lf 3359067) (lf 133053390684339) (lf 133053390684339)) (node (lf 47834058006599) (lf 15369207836) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 12282224791) (lf 119311240331416) (lf 12282224791) (lf 12282224791)) (node (lf 12282306727) (lf 134156727894226) (lf 12282306727) (lf 12282306727)) (node (lf 100617260679318) (lf 3457383) (lf 100617260679318) (lf 100617260679318)) (node (lf 128656686547147) (lf 12214255651) (lf 128656686547147) (lf 128656686547147)))) (node (node (node (lf 1630359) (lf 114363102445710) (lf 119858981978166) (lf 1630359)) (node (lf 8117414155484147122316) (lf 1859683) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128655344107691) (lf 3547567) (lf 128655344107691) (lf 128655344107691)) (node (lf 103366643761306) (lf 3187075) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 113810124972175) (lf 133605361377491) (lf 14630469696) (lf 113810124972175)) (node (lf 2214830105) (lf 127008761233574) (lf 2214830105) (lf 2214830105)) (node (lf 3288719377) (lf 3227973) (lf 3288719377) (lf 3288719377)) (node (lf 385055) (lf 10201096216) (lf 385055) (lf 385055))) (node (node (lf 116560313417877) (lf 118761685926086) (lf 15436914790) (lf 116560313417877)) (node (lf 1417385) (lf 59930564993069) (lf 1417385) (lf 1417385)) (node (lf 16443154611) (lf 3244381) (lf 16443154611) (lf 16443154611)) (node (lf 14430101703) (lf 100066161770526) (lf 14430101703) (lf 14430101703))) (node (node (lf 1253401) (lf 1558296054712582170) (lf 1253401) (lf 1253401)) (node (lf 15503581351) (lf 2007157) (lf 15503581351) (lf 15503581351)) (node (lf 35737953542169) (lf 3285391) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315497035) (lf 102266258800686) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 1812062219) (lf 663631) (lf 128655075131446) (lf 1812062219)) (node (lf 2080563215) (lf 133056343867619) (lf 2080563215) (lf 2080563215)) (node (lf 15906218155) (lf 3522841) (lf 15906218155) (lf 15906218155)) (node (lf 12685107381) (lf 83572547584016) (lf 12685107381) (lf 12685107381))) (node (node (lf 113811198828687) (lf 7852433491) (lf 15704342592) (lf 113811198828687)) (node (lf 35736342700049) (lf 860233) (lf 35736342700049) (lf 35736342700049)) (node (lf 97318524493969) (lf 3408207) (lf 97318524493969) (lf 97318524493969)) (node (lf 614467) (lf 126454038577176) (lf 614467) (lf 614467))) (node (node (lf 47832447000599) (lf 1777753) (lf 47832447000599) (lf 47832447000599)) (node (lf 1876141) (lf 202317119488048) (lf 1876141) (lf 1876141)) (node (lf 101717107957927) (lf 3440993) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399367) (lf 113260301500446) (lf 14027399367) (lf 14027399367))) (node (node (lf 119307817394313) (lf 120960977617050) (lf 119307817394313) (lf 119307817394313)) (node (lf 11879653543) (lf 1103514964915290292) (lf 11879653543) (lf 11879653543)) (node (lf 101717107974297) (lf 3482023) (lf 101717107974297) (lf 101717107974297)) (node (lf 14027432139) (lf 117659421818926) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 112160656195725) (lf 663569) (lf 113262180548666) (lf 112160656195725)) (node (lf 87971601793166) (lf 2007269) (lf 87971601793166) (lf 87971601793166)) (node (lf 3154436111) (lf 3211559) (lf 3154436111) (lf 3154436111)) (node (lf 532535) (lf 102264245534736) (lf 532535) (lf 532535))) (node (node (lf 1812127763) (lf 16443416787) (lf 15435874371) (lf 1812127763)) (node (lf 88521357631641) (lf 1630362445917470794) (lf 88521357631641) (lf 88521357631641)) (node (lf 1466419) (lf 3408215) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 10469507100) (lf 1679561) (lf 1679561))) (node (node (lf 118208171548823) (lf 5973401625) (lf 118208171548823) (lf 118208171548823)) (node (lf 10846928735012546469922) (lf 1666395641519685682) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 828762948696850582) (lf 3539297) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 50033081278475) (lf 126454441230366) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 50029725442067) (lf 6241869909) (lf 50029725442067) (lf 50029725442067)) (node (lf 15637815465) (lf 134156258083004) (lf 15637815465) (lf 15637815465)) (node (lf 101717040758936) (lf 3424627) (lf 101717040758936) (lf 101717040758936)) (node (lf 14027432077) (lf 126455514972206) (lf 14027432077) (lf 14027432077))))) (node (node (node (node (lf 1368207) (lf 1504245711217672206) (lf 12214362166) (lf 1368207)) (node (lf 119859250954395) (lf 193520221159456) (lf 119859250954395) (lf 119859250954395)) (node (lf 129205167038635) (lf 3260675) (lf 129205167038635) (lf 129205167038635)) (node (lf 102816351084699) (lf 3449251) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10671497359) (lf 63228026216531) (lf 548928) (lf 10671497359)) (node (lf 2214846481) (lf 1612345298024710182) (lf 2214846481) (lf 2214846481)) (node (lf 96218677297294) (lf 3547567) (lf 96218677297294) (lf 96218677297294)) (node (lf 483359) (lf 100065759117336) (lf 483359) (lf 483359))) (node (node (lf 46731190542357) (lf 1540279456911376406) (lf 15369715802) (lf 46731190542357)) (node (lf 319523) (lf 129758144315562) (lf 319523) (lf 319523)) (node (lf 3825639475) (lf 3391835) (lf 3825639475) (lf 3825639475)) (node (lf 56630687899719) (lf 126454307012636) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14429708439) (lf 1794139) (lf 14429708439) (lf 14429708439)) (node (lf 127005875314855) (lf 134156727894194) (lf 127005875314855) (lf 127005875314855)) (node (lf 1515577) (lf 3359083) (lf 1515577) (lf 1515577)) (node (lf 128657491853515) (lf 524323) (lf 128657491853515) (lf 128657491853515)))) (node (node (node (lf 1630375) (lf 113813011087502) (lf 12214640694) (lf 1630375)) (node (lf 1302559) (lf 63229100089443) (lf 1302559) (lf 1302559)) (node (lf 1417261) (lf 3244303) (lf 1417261) (lf 1417261)) (node (lf 102816283967642) (lf 3219847) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11745353871) (lf 119861130461395) (lf 827456) (lf 11745353871)) (node (lf 35736342732817) (lf 1908841) (lf 35736342732817) (lf 35736342732817)) (node (lf 3288670225) (lf 3293509) (lf 3288670225) (lf 3288670225)) (node (lf 4362543153) (lf 117657945423896) (lf 4362543153) (lf 4362543153))) (node (node (lf 1237015) (lf 118761685926038) (lf 16242221170) (lf 1237015)) (node (lf 1482921) (lf 15906726061) (lf 1482921) (lf 1482921)) (node (lf 12685090997) (lf 3318163) (lf 12685090997) (lf 12685090997)) (node (lf 15503843527) (lf 102265185058846) (lf 15503843527) (lf 15503843527))) (node (node (lf 84628054144109948558278664) (lf 1558295504352788506) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15503646887) (lf 7852679253) (lf 15503646887) (lf 15503646887)) (node (lf 35737953443865) (lf 3375473) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241787981) (lf 11677466670) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 2885804043) (lf 5436465169) (lf 133053121708086) (lf 2885804043)) (node (lf 88521357615255) (lf 133056612303075) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685025453) (lf 3244315) (lf 12685025453) (lf 12685025453)) (node (lf 12685107373) (lf 86871082516496) (lf 12685107373) (lf 12685107373))) (node (node (lf 1187857) (lf 5704933397) (lf 16241279040) (lf 1187857)) (node (lf 2214797329) (lf 860201) (lf 2214797329) (lf 2214797329)) (node (lf 97318457409680) (lf 3440975) (lf 97318457409680) (lf 97318457409680)) (node (lf 680003) (lf 128653061865496) (lf 680003) (lf 680003))) (node (node (lf 47832446984211) (lf 5973401673) (lf 47832446984211) (lf 47832446984211)) (node (lf 1876149) (lf 1990771) (lf 1876149) (lf 1876149)) (node (lf 101717107957911) (lf 3473761) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663051) (lf 117658348077086) (lf 1663051) (lf 1663051))) (node (node (lf 119309428072601) (lf 120960977551514) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416524455) (lf 206715971502136) (lf 12416524455) (lf 12416524455)) (node (lf 101717107875993) (lf 3506545) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832738507) (lf 119858445107246) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 112161729937549) (lf 114912858316945) (lf 117660227125306) (lf 112161729937549)) (node (lf 87971601760398) (lf 1892455) (lf 87971601760398) (lf 87971601760398)) (node (lf 97318524510375) (lf 3309863) (lf 97318524510375) (lf 97318524510375)) (node (lf 532527) (lf 9664200720) (lf 532527) (lf 532527))) (node (node (lf 3422740499) (lf 14295916693) (lf 119861129461846) (lf 3422740499)) (node (lf 88521357631633) (lf 1630362445917470762) (lf 88521357631633) (lf 88521357631633)) (node (lf 92484965266054652776169490) (lf 3424599) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1745101) (lf 10469531676) (lf 1745101) (lf 1745101))) (node (node (lf 12282175639) (lf 729173) (lf 12282175639) (lf 12282175639)) (node (lf 100617059377319) (lf 1666395090623021106) (lf 100617059377319) (lf 100617059377319)) (node (lf 101167352135846) (lf 3359079) (lf 101167352135846) (lf 101167352135846)) (node (lf 58829174300683) (lf 128653464518686) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 85231410240267290920763402) (lf 6241869853) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15637881001) (lf 3162371) (lf 15637881001) (lf 15637881001)) (node (lf 101716906541208) (lf 3473779) (lf 101716906541208) (lf 101716906541208)) (node (lf 1695823) (lf 128654538260526) (lf 1695823) (lf 1695823))))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114e096813107dd 0x114c1cc812b073d 0x115610a820088a7 0xd7a030c06104a1) (w 0xc34192435f8726 0xc961c38384861b 0xdc61c2838706e1 0xfaa22bc00504a1)) (q (w 0xd5222cc19f033a 0xe161c2845b870e 0xd7c1c1445d8512 0xd96185836488bf) (w 0xe4c1b74461854e 0x11960ce841488c7 0x3a4233c109024d 0x11ae074816288d3))) (q (q (w 0x50c0c4446d80be 0x11c602c809e88df 0xf42239c1a507dd 0x1740d5c4050356) (w 0x10ac1d5824f00c6 0x18e12a825904c6 0x98c21580610755 0x100a030c25504b2)) (q (w 0xfb223ac19b033a 0xf0223bc19f0336 0x10fc1d7827f017a 0xa24143825904c6) (w 0x3b415543af8146 0x10fe03480a08783 0xb4617d837105a1 0x10621b8c0eb0551)))) (q (q (q (w 0xd420444798332 0xd6c1ac447b87d6 0xce61ba833888fb 0xd441a2c3930689) (w 0x12061c3833e88ff 0xf4219dc3930675 0xcda0d3c19b034e 0x3ac0b244838902)) (q (w 0x121e12c840a890b 0x362244c33b06a1 0x6741e6448b8882 0x123e14e82e6891b) (w 0x482248c0850141 0x6a41f744938212 0x10a420280350353 0x67c0ce847a892b))) (q (q (w 0x424163447b892a 0x125e01a80a0892b 0xd44199c3930665 0xd1a24dc2050933) (w 0x127619e83478722 0xaaa24fc387066d 0x3ac09344a181d6 0xf440cf83ca8947)) (q (w 0x6840d683ee8797 0xa3c1ef41ad8796 0xc2c1b943cb87c2 0xfd21b9c2d50617) (w 0xe4c1b343df84b2 0x33c0bd44a58706 0xe1c1be417b82fa 0xd9e231836682fb))))) (q (q (q (q (w 0x26a1bcc39306f1 0x7921bec05d017a 0xe1e13a827903ee 0x62a1c9c38305f5) (w 0xbfa231c14b029e 0xbbc17c438d871a 0x12a61c8837a894f 0xa9c1bd839106c1)) (q (w 0xbfc000437b85be 0x3410642ff8602 0x12ae088810c8603 0x27a14ac2990529) (w 0xe1417d44ad8062 0xac417d428b8516 0x12be0848122870b 0xdaa258c21d05a9))) (q (q (w 0x3d4091436b86ea 0xda61c8836881eb 0xa2a016c02d0189 0xbe2145c21d0562) (w 0xabc17d437585da 0x2c00782528723 0x12d601a820a8967 0x94a25bc0310851)) (q (w 0x3340bf44b9839a 0x4e406681368977 0x4e61478434826f 0x83a252c4a505f5) (w 0xe3419444bd806a 0x592194c1bb0002 0x50c0c7438d8286 0xa4e14c8292897f)))) (q (q (q (w 0xdda260c21d0511 0x774194435b86b6 0xb8417a437783b2 0x1224144414d829a) (w 0x88c19442e1848e 0x117417d43298452 0x49a22ec2b104c6 0x11fc14240f581ea)) (q (w 0xd6c1ac44c384d6 0xd6e0a182e686b3 0x131614484990401 0xcfe19f845b0509) (w 0xe6222dc2b10541 0xd3c18f44c7842e 0x407880dd0612 0xee2078c2a70542))) (q (q (w 0xbea18fc27f0332 0x132615882a108be 0x936126800d049d 0x82610580090411) (w 0x132e0af800b02c1 0xaa2266c47f050d 0xcb40dd44cf81ce 0xcbe19781ba865b)) (q (w 0xa1a268c027013d 0xa22269c2030932 0x21423b449b8936 0x127c1b144d5835a) (w 0xb0c107436388aa 0x11560e482008587 0xae217ac29d05e9 0xa740a642b98536)))))) (q (q (q (q (q (w 0x326064813e829b 0xdda06ec0c701b9 0x6dc194413f836a 0xc2618480008653) (w 0x2181c3030001 0xc1c0004305860a 0xc1e18c80ca8003 0x6ea065c31b0195)) (q (w 0xcc40f941bb8656 0xc46193831083e7 0xc0a18ac3270629 0xe3c1834303871e) (w 0x6ee1c781ba860f 0xcb2182c3810609 0xdb400043198702 0xc261a783088003))) (q (q (w 0xa5a18dc34f065d 0x8f40a642978532 0xc9e0ed8454829b 0x592195c3470669) (w 0x8f4175432d800e 0x744129423d85ce 0xcc6115813e865f 0x9121a7c32b04d1)) (q (w 0x9121b6c26b093a 0x19404f437780aa 0xe3e00482528703 0x93a22ac3fb01b1) (w 0xbcc173405d80ba 0x7bc0f5820085e7 0x54e0a980c883d7 0xa0618c834d0501)))) (q (q (q (w 0x94218cc06b065d 0x3bc0b2432f83a2 0x72e0e582ac869b 0x9da1c8c3910555) (w 0x50c0af41e583ca 0x135e0cb8454893f 0x5940b1814b0289 0x136e03280ef09b3)) (q (w 0x9b2112c2250661 0xa1a198c28508fe 0x7ec0e044dd86b2 0x7ee0a1818a8383) (w 0x135a26fc0850319 0x50c26544d7829e 0xdde12d83768997 0x94a1acc35905a5))) (q (q (w 0xc405044e18442 0x32619080c889c7 0x942190c2390465 0x89c12244e58016) (w 0x13a6113824289cf 0x922275c2b105a9 0xc9a24ec269093a 0x1302276c1db069e)) (q (w 0xbea1acc21d06b2 0xb520b9c2b702e6 0xfd210dc21b056a 0x8fc02642b784b6) (w 0xe9c23883cc809b 0x29605180ab014a 0x94211fc4eb0825 0xf0422c43cd839a))))) (q (q (q (q (w 0xabc1588413039e 0x6bc17d447185aa 0x49407684130562 0x11c4094812b07d6) (w 0xd5c1aa830b064a 0xfaa052c0a50512 0x6be094812b024a 0xabc15882ab0825)) (q (w 0xa241ab830b05aa 0x8542044471890e 0x30413183a689d7 0x13c60cf840489df) (w 0xa22279c109031d 0xbc1f544f584c6 0xac41b944f189e2 0x744144841306ae))) (q (q (w 0x746126825304aa 0xd5c076830b047d 0x92c03a82890022 0x1e2008c0a304aa) (w 0x4ec06780fb009a 0xc09381250222 0x7440088251001e 0x1164278809f0146)) (q (w 0x27c20280c50262 0x1012001c03709e2 0xc040801188ea 0x7740f683288007) (w 0x103413f826d0986 0x11d404080850776 0xd1418582d5056a 0xa241ac835106ae)))) (q (q (q (w 0x103c1f28487080a 0x27c051840b00f6 0x492026c00309e2 0x4b41f580758016) (w 0xf0420940798252 0x76c1078408825b 0x87c0f341d183ae 0x4b210fc20d041e)) (q (w 0xce416a8327055e 0x9b41a582150616 0x74410f840904fe 0x4241dd840d082a) (w 0x11d40938081010a 0x34205840508b2 0x1ec27880670016 0x13c40d7412d8736))) (q (q (w 0x4b4005823f880a 0x92e0428010825b 0x87c09584af07d5 0x3c0d7421f8252) (w 0x6be2788405043e 0xd1420a81d104d9 0x13d409183510212 0x3c095821507d6)) (q (w 0x1ec04381af0812 0x3041d384050146 0x2fc1dd827f0252 0x27c125840d047e) (w 0x4ae1cd84f1025a 0x13c409684ef013d 0x7b416941af8736 0x5cc065831b03d2))))))) (q (q (q (q (q (q (w 0x64c17c82350436 0x101c0b881b10322 0x130c136840f07ca 0xc341a2830b064a) (w 0xd741a8835706aa 0x1ec13f81af050a 0x2fc1dd80c1074e 0x28c1cd84050256)) (q (w 0x4ae278812d013e 0x1034042819b0805 0x4ae202812b025b 0x4ac10e84870006) (w 0x20423a4003812e 0x294026840882e7 0x4ac2788131043a 0xc04b81730776))) (q (q (w 0x9fc0b983ba8007 0x2960428474809b 0x5bc024801b0195 0xe4039806f02da) (w 0xc2417f80130626 0x102410b81dd027e 0x8a411181d7041e 0x29420684c304da)) (q (w 0xd441888315068a 0xf94203828506ba 0x1e4027807b081e 0x102c12d800d0256) (w 0x27c02c83a700ce 0x4b402684f10006 0x1641d34003880a 0xc051809f016e)))) (q (q (q (w 0x13aa001c4f10256 0x2840068211041a 0x8fc23884f10006 0x34005809d0146) (w 0x13c400180a100ce 0x4e13f84c28007 0x49a00dc0290249 0x83201cc1250956)) (q (w 0xcec1c94049806a 0x1be12282af009b 0x9a203cc1f503cd 0x78a052c28508fe) (w 0x4ae16482c503f2 0x362096c4990405 0x117c15241318822 0x5b60b882b105f6))) (q (q (w 0xac4160836705a9 0x5ce190825082df 0x9e413b823b0381 0x1e4106419183aa) (w 0x27a0c9c4bd00f3 0x3ac0b141af80ce 0x74603280a08383 0x9420eac37306fd)) (q (w 0x78e0e684b90472 0x64610781910415 0x7d600380090559 0x138a0fcc06502c5) (w 0x6a4202415782ae 0x4b414441a988b2 0x29c1cf412d842a 0x47415240a787a2))))) (q (q (q (q (w 0x724199835f040a 0x9fc266826c823b 0x86e21080d88417 0x16410fc02f013d) (w 0x8a612c84c28447 0x8d609180070241 0x8fe1ed80d90206 0x6ae0d581a10919)) (q (w 0x95412c824f07ad 0x5d411f81ac8497 0x6ac0d383cf02ee 0x7d40e483dc849b) (w 0xb1c1998297040a 0x4b426081d706a2 0x94c1eb824b0176 0xf5410c80090042))) (q (q (w 0x8ec119424b8066 0x53417e827184e2 0xe5c0a181270496 0x4cc0c480e900be) (w 0x9341e881110232 0x6b40d581a7079e 0x92e1ed80d8829b 0x44408b814d0319)) (q (w 0x5dc0ba824d0496 0x45e0d383cf0356 0x10c40a6c10301b1 0xb6c1628138849b) (w 0xde411a82950232 0xa7c15882f70706 0x10dc21880d9027a 0x4e612681890286)))) (q (q (q (w 0x86416d82af03a9 0xe7c214828d0556 0x4cc01981f50012 0x10cc11a81270252) (w 0x55409e81670272 0x50c21b843101b2 0x5d40bb824d0312 0x6ac0d38419035a)) (q (w 0x4b209cc1170342 0x125405381d700c6 0xbf4214829704e2 0x4cc010803303ea) (w 0x6b411a81270232 0x6240aa8143031a 0x4b60d581a70832 0x9c405380630515))) (q (q (w 0x4cc17e839f04f6 0x10cc09081ad0232 0x36409c82ed025a 0x6240c6814302aa) (w 0x5dc126843102ce 0x10640d681ab02ea 0x29e0d381170342 0x29a096c43101b1)) (q (w 0x4b40d38419032e 0x5d40bb81170342 0x17c0b240a78356 0x85c105405f81d2) (w 0xbc050411783b6 0x75603b809e8273 0x45c214405d80ba 0xef41cf842d0326)))))) (q (q (q (q (q (w 0x2f4060807b010a 0xaec11180a10146 0x45a138c059005e 0x5540bc42778162) (w 0x6a213cc0f70296 0x134a13dc0ef01da 0x106215ac21703b6 0x72421542c988e6)) (q (w 0x5d420242db8866 0xbfe20c812d0346 0x494084810501f6 0x41417f430b824e) (w 0x53c0c442ff8212 0x106413c81790623 0x3dc17f84050346 0x9e618580e90616))) (q (q (w 0xbfe07d80f70241 0x9e6053802f04f1 0x88411383190855 0x9b41a4817d05be) (w 0xa3414a81d704fe 0xef421b82c5058e 0x20409e8143085a 0x6340c4807b010a)) (q (w 0x4b408382cf032e 0x6940ba81770832 0x29c13c83ef0352 0x7dc17a82fc84f3) (w 0x1342163c1e7037e 0x7f410442f58182 0x46c08b801d0852 0xbd41cf81370162)))) (q (q (q (w 0x20421683bd058e 0x10d40c6807b010a 0x474215401d832e 0xa2412882b106a2) (w 0x1dc10a80610866 0x12dc00481f50146 0x740c380a10136 0x4b4053805b07de)) (q (w 0x50c14b817502ee 0xbc093401d84f2 0x29c0aa801d049a 0xa2a00ec17702ea) (w 0x1841cf827f0146 0xbd421683bd013e 0x2042198007001e 0x5940c5827b010a))) (q (q (w 0x29c02d8167003a 0x5d40bb812d032e 0xb4c13f84dc803b 0xe7c229821d0162) (w 0x8d421683bd05ea 0x4640c680850102 0x65c00e82cb022a 0x5dc09680a700b6)) (q (w 0x4bc065401d82ea 0x8740f682d50636 0x60c1cf82bf0582 0x88410f82df0182) (w 0x18c130825f05e2 0xdbc1c182fb05ee 0xd841af83690952 0x10bc213828f0546))))) (q (q (q (q (w 0xac40d283ef07ce 0x964128842a80c3 0x87415282890386 0xe241cf835f08fa) (w 0x28c06080770706 0xb9c176821f05ee 0xa4c1588061086e 0x59406d80eb0866)) (q (w 0x16c13c843502ce 0x5dc096810f014e 0x1860d283ef02ea 0x1840aa802f0071) (w 0x6941f780a704f2 0xdd200ec01d0832 0x89c1144061864a 0x32e230834a80c7))) (q (q (w 0x49c09280fb0499 0x45601781a8821f 0x43e08780f702f1 0x4ea08dc00f04e1) (w 0x16408d812505ea 0x45408780cf01a6 0x6a413c8435014e 0x7420281a30832)) (q (w 0x49c0828038803b 0x41613f82b48073 0x29a087c2cf0589 0xc941c8411b8272) (w 0xcbc1ef828906aa 0xf7c0e4849a823b 0x4741fe825107ea 0x47601080070012)))) (q (q (q (w 0x30403b8399042e 0xfcc0b3809b0146 0x740cf80a70062 0x1de05380a10236) (w 0x740ce8003014d 0x29c02c80768237 0x4be0a5831080ef 0x49a09bc2210985)) (q (w 0xbc08d817981d2 0x4dc1c74183814e 0x18c08e83f504aa 0x2bc200827f042e) (w 0x1c1f98399071a 0x1ec0b38031004e 0x13541fb811b00b6 0x29c23b80810772))) (q (q (w 0x60c00e819f00ee 0xbd42638286823b 0x4de135834506a2 0xba202ec05b00b9) (w 0x10041aa814300c2 0xfd41ef8227050a 0x9fc0b3822100ba 0x46c05984d507ee)) (q (w 0x29c23b80810772 0x18600e819f00ee 0x9541ef83cd07e5 0x2cc03084c3026e) (w 0x2041dc811d04fe 0x60c26a847707ee 0x1dc03d801d033e 0x476053811b00b6)))))))) (q (q (q (q (q (q (q (w 0x113c13f80b300c5 0x3641c683c5088e 0x67c22a805b01d2 0x122c10d80850102) (w 0x130a09bc07b0336 0x18413f80b307be 0xee404283f700f6 0x4dc081819f0102)) (q (w 0x46c0ba8177023a 0x186053801d00ee 0xfcc1cc80af022d 0xffc0308031004e) (w 0x41c08183f70772 0x1ec0cf80850102 0x5d40bb811d026e 0x29c00e80770236))) (q (q (w 0x2be017812480c3 0x444030847701d2 0x46c0ba8177026e 0x474053801d00ee) (w 0x1c0ea84e480c3 0x16c0c38165001e 0x17411680868223 0x88c0178145017a)) (q (w 0x44423b817500be 0x1dc08d811d00c2 0x4a00ec0a7003a 0x11dc164405d84c6) (w 0xee402e83a480bf 0x85c24d405d87ee 0x1de10e845c80c3 0x5fc074814b02c9)))) (q (q (q (w 0x17a053c01d00be 0x2be07d80f7015e 0x29a03bc0b700ed 0x101205bc0af00d2) (w 0x44623a84190346 0x44208bc1db0401 0xbc0d740b7816e 0x12cc00781728223)) (q (w 0x47600e817a8237 0x4de0b28187024d 0x28408e814581d2 0x47605b802f00ce) (w 0x4e604280670271 0x5920b9c4650869 0x67c22a417581d2 0xc7c261417b825a))) (q (q (w 0x4c1de418387ee 0x60c0cf818d885a 0x88412880a304aa 0x1c259800f013e) (w 0x62403d80850102 0x1a405b8155031e 0x3120c1c11d0352 0x284013809b0332)) (q (w 0x740348165030a 0x63e08e81a9016e 0x8120cdc0ff02fd 0xc14109830f004a) (w 0xd1413681dd044a 0x8ac14283510666 0xfcc1dc801304fe 0xfc41f183f70802))))) (q (q (q (q (w 0xacc112402587f2 0xd1419282fb04da 0x4c142835106aa 0x10a421b843304fe) (w 0x10bc1f3842d077a 0x9540e18025033e 0x93c12983190972 0xa1a012c1a902ce)) (q (w 0x9ac1a28351042a 0xef421481a584fe 0x6941dc41af885a 0x6bc0cf83f707e6) (w 0x94110823303c6 0x21404080c5006e 0x27c21f80a300f6 0x60c05b838d011e))) (q (q (w 0x4740d48069003a 0x8e40048250804b 0x137c1c7823300d2 0x60c1c6818f004a) (w 0x4740d48069016e 0x61c2598164804b 0x1a41298009087e 0x60e00e817e806f)) (q (w 0x6f400f82830119 0x60c06680c504ca 0x63c119814b0096 0x1c11c838d02ca) (w 0x284013800904a2 0x9401b80690136 0x7405b811d0352 0x6340cf805c803f)))) (q (q (q (w 0x27c0518255003a 0x594007800704a2 0x1ec0428081030e 0x9401b8221003e) (w 0x47405b81a900d2 0x961a78206803f 0xeaa01bc33f09cd 0x6a40018223033a)) (q (w 0x7740ec83288097 0x76c10a820a80bb 0x12e02581aa811b 0x27205bc0b10209) (w 0x204082c1a9005e 0x4ae084812a823b 0x4c6096819d0261 0x60e1dd819d0779))) (q (q (w 0x2ac0c9808d0811 0x119c0b9800d080a 0x214206809f0016 0x6360d4804b00f6) (w 0x139c11082eb086d 0xb04146825b06da 0xd2c1a4836b0902 0x40403d804b04da)) (q (w 0x76c0d48127030e 0x2c0c9842904fe 0x15415d809f001a 0x10ac042842d0096) (w 0x6a40c6819d0222 0x119c005809e8097 0xbc0c1804b02e6 0x12e082811d0352)))))) (q (q (q (q (q (w 0x6a082c00b08cd 0x6e081824b01c2 0x6e00d80290245 0x1d2014c04b0355) (w 0x34c11f404b800a 0x62203ac119019a 0xf72070c143032e 0x43417f41118546)) (q (w 0x120c1004119819a 0xfc0a9411d8486 0x76c1364147828e 0x5ce1b784b082a7) (w 0xeda0c1c25d0751 0x3e4092418d84b6 0x32c13740f981fa 0x10aa065c1db051e))) (q (q (w 0x6aa0c7c40b033a 0x1ac0ba41a588f6 0x45608a81aa835f 0x79a0c9c0350325) (w 0x141c741bd84e6 0x766113801283ab 0x460d181810021 0x1940fc80af014d)) (q (w 0x17c0d3801101d2 0x3a409240118302 0xaa40e582b880bf 0xac40268246814f) (w 0xb8c14a404d8392 0x60602d809a815f 0xcc20d1c0e903f1 0xcc18041a784fe)))) (q (q (q (w 0x72425083dc8397 0x1940ae41e38386 0x76c137415d81d2 0x7b60ed82c083cf) (w 0x3620fec01f02c1 0x50406c42018532 0x6c099824a8413 0x5840b1814101be)) (q (w 0x87600681628437 0x2c072820902c1 0x70400284a2843f 0xb1407082950447) (w 0x441e7810900ea 0x6ac025838c80eb 0x38600883cf035a 0xf6c104804b02c9))) (q (q (w 0x441e781ab0206 0xe0c1c24225835a 0x6ac0f180608453 0x8a20f1c3d5035a) (w 0x2427082df06f2 0x3a40d78125027a 0x6ac0b381ad0096 0x8ae0b383848453)) (q (w 0x6ac114837107b9 0xf3c08482d7052e 0x442116c1ad0022 0xe0c06d80eb06be) (w 0xabc07f82fb044a 0x4460b381ad0356 0x92c149815105cd 0x50c07080df01d6))))) (q (q (q (q (w 0x6b408181090356 0x8b2070c011079e 0x3ac1ee83cb0222 0x441e781090356) (w 0xe8c13182d7035a 0x98c1144111803a 0xf741e5801d0746 0x44414b812503ea)) (q (w 0x6b400883cf0212 0x2d40f1411185ae 0x3fc019801b072e 0x84112825d019e) (w 0x741d183d1024a 0xf5c0d68011079e 0xac4151401b8222 0x974115838306be))) (q (q (w 0x36c07583dd0796 0xf3c08481ab0036 0x741d181ad0022 0xf8408883d705ae) (w 0x59408f801b81c2 0x441e781ad0312 0x4460cb824a81c3 0x5040bf411f829e)) (q (w 0x78e00883cf003a 0x7bc04582370501 0x1c42738245050a 0xcec23e845d0362) (w 0xe0c1c4830d062a 0x132411581c70716 0xa5c15683dd0796 0x59c1ec83d307c2)))) (q (q (q (w 0x741d180b904ba 0x88403784a08117 0x22c17982e90526 0xf5c092825d0252) (w 0x5440d78005001a 0x42402781590496 0x78c0c480e10206 0xf3c1e881ad023e)) (q (w 0x741d181670022 0x3dc00d812080df 0x6ac03781ad01f6 0x1c00281628037) (w 0x37c0ca811080df 0x441e7815f035a 0x3d2045c1ab0036 0x6ac00d80e180de))) (q (q (w 0x6ac1ed81970412 0x6b400883cf0116 0x1d407082088117 0xf3c0d5801b07b6) (w 0x88a03ac1ad0022 0x1ba07ac1ab0036 0xe5a088c1ab0036 0xa8c10d835f02e6)) (q (w 0x44409380db02b6 0x1d41e582350252 0x6b407a83dd0562 0x22c23781890036) (w 0x1d600883cf0356 0x1bc0af80f90411 0x6ac00d83db01d2 0x441e781ad0206))))))) (q (q (q (q (q (q (w 0x5c403b408b80ea 0x4941048135072e 0xf74074806f02be 0x11b41d1808b06e2) (w 0xf440d5801b07b6 0x6b408482970206 0x132c03a8011079e 0x6ac00d8011079e)) (q (w 0x58c07382088037 0x1ac0b1407582c2 0x22e03481c080ef 0x3d600880290751) (w 0x43a088c44d01b1 0x68400d410f820e 0x56e0a182e8823f 0x7020b9c0d30975))) (q (q (w 0x3e405341958096 0x1bc02f40a78552 0x63c032817481f3 0x10ac0cf83f5023e) (w 0x6c601781d08343 0x67c1fa811f030e 0x107c0c781a10856 0xbfc0d141c78022)) (q (w 0x7be00e817283c7 0x71c0f182090346 0x67c08f83f50342 0x107c220842b031e) (w 0x8f4117418f8022 0xa3c16f41a185d6 0x78e07f84ce838f 0x130a10dc04f02c5)))) (q (q (q (w 0x84c170422384aa 0x49a109c1c504ae 0x96c1d542258066 0x40c09981228453) (w 0x5a40b583aa8247 0xeac0cf83a482d3 0x4d406f812482d7 0x10a4011839e845b)) (q (w 0xc1418b807e8047 0xa3415340418082 0x724147837a80ff 0x8ce23c83bc845f) (w 0xe8a11ac27f0779 0x5ea054c0a90172 0x96c1da4197832e 0x6360c68442846f))) (q (q (w 0x7e211cc06f013d 0x194268423d81de 0x6f60fb81bc847f 0x7920fbc06903f9) (w 0xe1c118823b037e 0x1a4042811a837f 0x79603482388237 0x11220c1c183083d)) (q (w 0x7f612384e70392 0x322118c0df0925 0x7c0d140018002 0x48608681208193) (w 0xda0f2c01f03c9 0xa0c13a403784fe 0x79c21442398442 0x6020f3c435085a))))) (q (q (q (q (w 0x89c0e340bd817a 0x7407b817e8303 0xb6c214423b88c6 0x2ec05c83948497) (w 0x49c07d814c8177 0x5a4202414d824a 0x936004845682d3 0x93e1d880ab0785)) (q (w 0x9a40a980150081 0xd4419983450406 0x560ed8217050e 0xa5a020c00502f1) (w 0x82407d81e30462 0x3ac0e0816502e6 0x20405f809a81d7 0x5e610a849a82a7))) (q (q (w 0x26a070c10901c1 0x68a016c0a1005a 0x54c11a4253803a 0x79c195820682a7) (w 0x2460ff8091012a 0xd1c103809303cd 0x9241a0833d0672 0x8d2048c1ff0122)) (q (w 0x2441e8809d017e 0xce41038021093a 0x79c03d81db0682 0x724124833d068e) (w 0x24e15d81ff04ce 0x24c04ac217073d 0x9241a08339022e 0x96408e40938392)))) (q (q (q (w 0x7240ed8217013b 0x45c0a9839e822f 0x2441e880110832 0x72413382bb03b6) (w 0x8a208bc093009e 0x2441e8809f0182 0x24c02782670576 0x120412180250042)) (q (w 0x76c08b82690692 0x45c27680950392 0xeac00e806e804b 0xb6c1cf806104b6) (w 0x8412084b7004e 0x8840ad8436804f 0x2b40a884c303b2 0x3dc1d5817b04b6))) (q (q (w 0x10ac0b08165003a 0x424083818703ee 0xef413f807b00ca 0x24e042842d0102) (w 0x4bc07b80e9032d 0x2b60c4816102ca 0x2b40a18063086d 0xef413f807b00ca)) (q (w 0x24c042842d0102 0x2c411f839e80c7 0x132c08d40938146 0x10ac00f80ad83f2) (w 0x2041de809300c6 0x10d402a840500c7 0x69c02e81db0426 0x214216825b0986)))))) (q (q (q (q (q (w 0x106405183e7085e 0x1b4061807b0022 0x132c0d540558112 0x1541d5801d0182) (w 0xbf202ac0110832 0xb4410782cb037a 0x17602682b10852 0xe0c110833b0489)) (q (w 0xabc14b82fb02b6 0x17421984a1055a 0x9740298165001a 0x118c0a781af0856) (w 0x534094820902a2 0x10c40918125045a 0x6b423381ab07a2 0x106400e83ab02ce))) (q (q (w 0x6b4092813b0022 0x10c40a680cf01a6 0x1760d680110832 0x1b60e184a105b5) (w 0x10d411881350129 0x1064103820503b6 0x24e0d581ad0022 0xcdc240821b0491)) (q (w 0x127c21b82270126 0x10640d581ad01be 0x3f40ca40938022 0x242036c2db00da) (w 0x84233843503b6 0x99c1e8806d0126 0x127c21b842b044e 0x10640d581ad01be)))) (q (q (q (w 0x1e4107406d8022 0x6b406f822480f3 0xcc0d640918356 0x24c10e80788127) (w 0x1b421480910212 0x6ac0d680df04ce 0x58a036c0110832 0x340d681ab01be)) (q (w 0x8440eb816e8123 0xcc0e581290322 0x57c0b1818701f2 0x10dc14781010862) (w 0x6ac0d680df093e 0xab421980110832 0x10d4036842d0122 0x6ac06f849f052e))) (q (q (w 0x2460d680110832 0x57c049c187037d 0x6b406f849f0122 0x10b400884190356) (w 0x1040d5406d80da 0x37c0b1806d035a 0x106407081ab035a 0x1dc0d581ad0022)) (q (w 0x1b60d581ad01be 0x6b203bc2270049 0x10ca048c1ab01d2 0x1de14b8077055a) (w 0x140068467086a 0x10dc0d680110832 0x132c048806b0856 0x2560d580110832))))) (q (q (q (q (w 0x254058c09102c5 0x2c40d540958356 0x119c04980408163 0x6ac0ff80e9000a) (w 0x57c0088419035a 0x2c4265806b01d2 0x4420c8095085a 0x57a020c1ab035a)) (q (w 0x3a411281030412 0x104214806d0862 0x4420c81ad0356 0x6ac04881648083) (w 0x59c12e804c80db 0x741e883ab00a6 0x17401984290082 0x6b421880eb0866))) (q (q (w 0x6ac03681550286 0x10400e80110832 0x9409584348067 0x4420c8267044e) (w 0x8ac02040538852 0x5040aa814c8123 0x6b40d5804100da 0x24e21880110832)) (q (w 0x8c41bc81c70869 0x5fc04880fb0706 0x9340ea82550442 0x10cc019842b0126) (w 0x50c0a0843701d6 0x1064218806d027a 0x740d581ad0022 0xcec12340338082)))) (q (q (q (w 0x14019406d8706 0x6ac019815900ba 0x1b417c40058082 0xb94176816904ba) (w 0x13c12082ad05b6 0x10a402c83ab0016 0x6a4002800d0326 0x10d403b84368067)) (q (w 0x10cc11080248083 0x10421a82ad0066 0x340d481930852 0x96002842d0016) (w 0xabc0b482590949 0x49c08082ab0582 0x76c012828d0526 0x3402c81930852))) (q (q (w 0x1408a81a90016 0xdda005c42d086a 0xa241a8833b0472 0x84401d80c504b6) (w 0x6a420281cb0096 0x2c01480970146 0x1641d580110832 0x854144400d800a)) (q (w 0xddc19d8351004b 0xa4051840504b6 0x1641d580110832 0x10a41c38221000a) (w 0x140148097001a 0x41400884190016 0x4420c81a9022a 0xaaa005c00500ca))))))))) (q (q (q (q (q (q (q (w 0x4b407380ff0012 0x284218807508c6 0x10640058005010a 0x7bc03740098022) (w 0x106404280a10012 0x26002800b0022 0x2404d80a3004d 0x1064042800b0142)) (q (w 0x28408a80050022 0x4420c842d010a 0x26a004c00b000a 0xd44137807b075e) (w 0x80c19a8333068e 0x99c0058241000a 0x3610b8009044e 0x106401480630135))) (q (q (w 0xeaa013c0050022 0xef409f80bd00a2 0xf9c217827f04fa 0x240ed843500c6) (w 0xce00280110832 0xbbc191814705b9 0x4409f8309094e 0xcc135404183ba)) (q (w 0x10402b803d080a 0x71419d832509ce 0xebc030835106aa 0x10bc12c80270146) (w 0x904002842707ce 0x10d411382670016 0x3410b800903b6 0xa2006c4a9068e)))) (q (q (q (w 0x140088419075e 0x9e00482670482 0xaac00e814b0335 0x9c13d823d02ca) (w 0xcd410281c30496 0x1410b800d06a6 0x360ff800b0482 0x102013c23f0009)) (q (w 0xde419284e9038a 0xa141a883550676 0x76413f807d014a 0x2fc12c83bd006e) (w 0x109c1f3842f0146 0xce0048227000a 0x106401980270051 0xa5402940278022))) (q (q (w 0x7fc16b80090866 0x119c14b80a68067 0x8c1f7803301da 0x9c1cf800d0042) (w 0xb5c008841903fe 0x73c2338192801b 0x4a011c03501da 0x1ec04083bd04b2)) (q (w 0xc425680a10146 0x2400580110832 0x89c0068429000a 0x50c196400d8012) (w 0x4420c81a90027 0xce074838c804f 0xd44095835f00fd 0x85c13b8287086a))))) (q (q (q (q (w 0xef413f8055073e 0x4420c807b0102 0x7fc0048267000a 0x10cc16d80a10146) (w 0xa412080db01da 0x1064002800b0066 0x9fc11940338022 0x3a408540378022)) (q (w 0x5cc07b817f025e 0x10640a1838d02c2 0x4c04f403d8022 0x1400884190052) (w 0x106401984668027 0xce0d481150022 0xe340b080630475 0x4420c80050286))) (q (q (w 0x282019c00b0066 0x2c0028041822a 0x2040d383bc8097 0x14008841900f6) (w 0x58400e803c80a7 0xf600884190286 0xa402580a300a5 0xcc21a81db007a)) (q (w 0x2c008841904b2 0xce00684370012 0x3c11281870341 0x26412080790526) (w 0x8c00684370026 0x99c01984290352 0x1064002800b0012 0x84410540238022)))) (q (q (q (w 0x12f4024803d83ae 0x6a40118467001e 0x26403d80a30012 0x10dc01984290026) (w 0x2041de800b001a 0x4e00280110832 0x68413d80630525 0x9040098143071a)) (q (w 0x4420c800904ce 0x2c0068437000a 0x125c01380a08013 0x10dc01984290012) (w 0x260058005001a 0x2e0e680990419 0x12006c1e50051 0x4e004842b00ce))) (q (q (w 0x12cc12882210445 0x1bc0504023801e 0x7c0a181630236 0x106400280090856) (w 0x104013c0130022 0x232014c0050026 0x3403d80338146 0x2041de80090856)) (q (w 0x140148085085a 0x12ca020c0110832 0x4ac233827b015e 0x6a40ff8041086a) (w 0xa404c8085004e 0x1064004842b001a 0x12f2020c0050022 0x734005803d807a)))))) (q (q (q (q (q (w 0xef421680410852 0xa403d8081010a 0x3405180270352 0x106400280090856) (w 0xf421640278022 0x2140e6800b077a 0x34051807b0102 0x7dc0d480110832)) (q (w 0x14004842b004e 0x4e00980a08017 0x7dc21481a50016 0x14004842b004e) (w 0x5401b818a8017 0x28c047842707ce 0x6a427984350016 0xe7c044802703ee))) (q (q (w 0x24215800d017e 0x5600280110832 0x8401580b7073d 0xef427984350016) (w 0x6a409c842d002a 0x24215802703ee 0x4c0088419000a 0xcc0054013800a)) (q (w 0x24215800d00f6 0x2142168081077a 0x4420c80050026 0x10d401184668017) (w 0xef4216827f0016 0x20404280970132 0x7dc0d4801300f6 0x10ac00680a3004e)))) (q (q (q (w 0x4420c80050012 0x26113826e800b 0x12005c2270491 0x85422e400d823e) (w 0x2e0e4800a8027 0xadc00ac19f0009 0x118c06c402382d6 0x674002402781ee)) (q (w 0x2040ec83b88053 0xce00883ed00f6 0xfda01bc1570315 0x2e401b80850066) (w 0x7c1d2802307ea 0x1400883ed003a 0xfd412c8032806f 0xfdc1dc80b3015a))) (q (q (w 0x441f680850102 0xc40e8403d800a 0x100401b803d0083 0x16c271403787e6) (w 0x124032802c8093 0xb600883ed0332 0x741fa80230065 0x61401e83f703ee)) (q (w 0xee4059802d010a 0xfb400280370332 0xb620083f30022 0x11ba019c04107e5) (w 0x39414984d70586 0xe340b080ef001e 0x2140d080650062 0xb40a181f70066))))) (q (q (q (q (w 0xfac1f9801107da 0x54016c0290036 0xa4001801a8063 0xde00d80650067) (w 0x59407d814b01b1 0x68c07481250072 0xe60088421006a 0x89400e818702b9)) (q (w 0xe404080c501d2 0xcc01b8497013e 0xde018801b006a 0xe608681e1010d) (w 0x49c01c818702e9 0x12d401a849701d2 0x27c05f81330076 0xdc02f8065006a))) (q (q (w 0xcc018801b006a 0x440a2841c806b 0x28401a80310066 0xc400d802f0036) (w 0x6e00d803300ca 0x6e00d808f0019 0xc606c80df0241 0x44c0138201091d)) (q (w 0x53c07b8143097e 0x50c0b0816503f6 0xce04281b0804f 0x6a01ac04d0035) (w 0x5c41d440378196 0x12240e482428073 0x7c415e403b804a 0x1c21f403d83d2)))) (q (q (q (w 0x1060ff801a800f 0x60a4803f0001 0xfe0fa80ed014d 0xbc07481370141) (w 0x97401a404980ca 0x12420b404b82e2 0x3400a819d0802 0x1260088425086e)) (q (w 0x3d2026c05b0381 0x28c05d80a9047e 0x15612d83b080a7 0xa5a02bc2910091) (w 0x50c024405985ae 0x17e16b829480bb 0x136a030c38d0091 0xb5c26c406385ae))) (q (q (w 0x1b6265804880cf 0x46a03bc35b0091 0x9c024407985ae 0x12616b8320804f) (w 0x1312029c0b900a5 0xac092407d842a 0x128a015c0e3026a 0x49a03fc485030e)) (q (w 0xfda043c02f01da 0xcec05084e9010a 0xb841a88021009e 0x2e410a802502f2) (w 0x9740e1808f005a 0xfbc07380ff0556 0x740b581a907ea 0x824032834c804b))))))) (q (q (q (q (q (q (w 0x960d483fb004a 0xfec012806500e9 0x42404340258352 0xb402c803e805b) (w 0x96c01d4025804a 0x6c12983b300a6 0x89c14d83710222 0x122c14c829d00ee)) (q (w 0x35400884210192 0xcc22380d101ae 0x5ec00680110842 0x35c068812d0262) (w 0xce10f802d81aa 0x116a016c02d0061 0x85404e403186c6 0x6dc0da81b30077))) (q (q (w 0x4420d403f8876 0xa4035840680a7 0x18201fc01b007e 0xa4203803f01de) (w 0xfc018843c807f 0x6c0dc81b50366 0x124128403180a6 0x20403384b3001e)) (q (w 0x101c03480310106 0x98c262400f8052 0xeb40da81b3042e 0x2fc1d080a306fa) (w 0x101c034800f0136 0x10e2007c01b0052 0x3c21d80410076 0x3e0db81b50366)))) (q (q (q (w 0x32421d825900f9 0x6cc00d819f07e2 0xa42038427036a 0x109c00783bf0166) (w 0xe04201400f801a 0xbc00680110052 0xc6006800508ee 0x59400e814b02fd)) (q (w 0x1407484768077 0xfe00880290806 0xfc032803b02c5 0xa40088403001a) (w 0x8640e182e08077 0x63c0c182ab016a 0x22c07e804f0752 0x46401681c1009a))) (q (q (w 0x37c06680cf0036 0xac1ce80290806 0xec0028477001a 0x18c02b402b8022) (w 0x3401581f903c6 0x1423b803b01be 0xae01480110806 0xe40c781830069)) (q (w 0x58c027805b00d2 0x100c01d80df001a 0x4400284770052 0x6a016c0110846) (w 0x28c00883a90026 0xb40b381770062 0x100c01d802b0846 0x32009c0290022))))) (q (q (q (q (w 0x1e4003402b847a 0x34034816300da 0x124400640078026 0x43c1ff402d8026) (w 0xb41fb8227045e 0x5840378033027a 0x3400d80db00ca 0xff400383f50026)) (q (w 0xb6015805f002a 0x13c02d804b02d5 0x14006802d02c6 0x541fe800707ea) (w 0x1b400940078056 0x34032846b000e 0xae032800c800f 0x81c16c80170001))) (q (q (w 0x76c14781ed0302 0x6c0e480290022 0x632000c00f044e 0x1c00e800d003e) (w 0xdac0be80008023 0x31c1a583490672 0x7240ed80370012 0x762000c2270036)) (q (w 0xf2400880098156 0x1ec0028001076e 0xa7c02f812b0102 0x7fc009800d010a) (w 0x6003801d0036 0x9ac0ed827f0791 0x2c19e834704de 0x20403d82270002)))) (q (q (q (w 0x21414f805f0256 0x6c0ff8013001a 0xf416681f28003 0xc1c00c81df03d6) (w 0x37418e83030376 0x114023804303a6 0x1c415382a101e6 0xce41b2836b00e6)) (q (w 0xd0c1a08481062a 0xa7c00a802903fa 0x3c147801b0392 0x1c00e80548017) (w 0x46009800d010a 0xd440ef835f01e1 0xa400d8289098a 0x112c14783e9002a))) (q (q (w 0x85400d400f801e 0x440058051001e 0xf0c1d8824f0896 0x4ac00083e9088a) (w 0x59c00281ff00be 0x2040428007003a 0x72414f800d0026 0x1740ba40018036)) (q (w 0x6009802b0002 0x18406d825d02d9 0x5ac00d81c9000a 0x2e0098007003a) (w 0x1c00e800902d5 0x7c011400f800a 0x46003801d001a 0xfdc1dc800b001e)))))) (q (q (q (w 0x1ec00a800100ca 0x340098081010a 0xee400880088003 0x1400a816b07ee) (w 0x21403d8007003a 0x2600680130102 0xf1c0ed80ab034d 0x1fc22883b50892)) (q (w 0x6c032802f08d2 0x1ec003801d000a 0x340098081010a 0x1403f8236800b) (w 0x340048065005e 0x4003801d0026 0x5d407783fc800b 0x1402e806500c2))) (q (q (w 0x3400980150002 0x1c006801f031e 0x40d8800c8003 0x7c00a83f5000b) (w 0x32004c00d000e 0x6a005c00103a2 0x3404d80a302f2 0x541fe81c90002)) (q (w 0x2412e801b0012 0x84003801d02d6 0x14006800b00ca 0x7c0f78024800b) (w 0x340328027000e 0x140008013002a 0x680290006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h31 h48 h55 h56 h59 h60 h67 h95 h97 h112 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1979 u47 47) u55 55),Z4031,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z647,(R Z2354 u62 62),Z647,Z647⟩,⟨Z1023,Z3318,Z1023,Z1023⟩,⟨Z1447,Z3854,Z1447,Z1447⟩⟩,⟨⟨Z300,Z2064,Z4058,Z300⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2615 u55 55) u59 59),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3559,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3904,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨(R u1 Z424 1),Z2170,Z4117,(R u1 Z424 1)⟩,⟨Z808,(R (R Z2726 u55 55) u61 61),Z808,Z808⟩,⟨Z1262,Z3721,Z1262,Z1262⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3950,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u67 Z547 67),(R u60 (R u48 Z2240 48) 60),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u67 Z949 67),Z2948,(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3786,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1892,Z3978,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z2005 u111 111) u119 119),Z4038,(R u67 (R u65 Z127 65) 67)⟩,⟨Z671,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z671,Z671⟩,⟨Z1064,Z3325,Z1064,Z1064⟩,⟨(R (R Z1495 u95 95) u125 125),Z3863,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z332 67),Z2077,(R Z4067 u96 96),(R u67 Z332 67)⟩,⟨(R u48 Z787 48),(R (R Z2642 u119 119) u123 123),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1182,Z3632,Z1182,Z1182⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3924,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z2196 u47 47) u59 59),Z4127,(R Z484 u2 2)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2752 u119 119) u125 125),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1297 18),Z3737,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1763,Z3956,Z1763,Z1763⟩⟩,⟨⟨Z557,(R (R Z2297 u47 47) u61 61),Z557,Z557⟩,⟨(R u67 Z960 67),(R (R Z2961 u123 123) u125 125),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u60 Z1401 60),Z3803,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u34 Z1906 34),Z3997,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z2011,Z4043,(R u67 Z139 67)⟩,⟨(R u31 Z736 31),Z2525,(R u31 Z736 31),(R u31 Z736 31)⟩,⟨(R u82 Z1103 82),Z3399,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1512,Z3875,Z1512,Z1512⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z2114 u73 73) u97 97),(R Z4072 u96 96),(R u67 Z344 67)⟩,⟨(R u48 Z792 48),(R u60 (R u56 Z2652 56) 60),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u56 Z1202 56),Z3674,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1632 u64 64),Z3930,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨Z516,(R (R Z2221 u111 111) u123 123),Z4153,Z516⟩,⟨(R u82 Z909 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u82 Z1329 82),Z3758,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u67 Z1792 67),(R Z3966 u96 96),(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨Z588,Z2309,Z588,Z588⟩,⟨(R u18 Z974 18),(R u60 Z2969 60),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u60 Z1413 60),Z3828,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R u34 Z1917 34),Z4020,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩⟩,⟨⟨⟨Z255,(R u56 Z2021 56),(R Z4050 u96 96),Z255⟩,⟨Z752,(R u98 (R u82 Z2577 82) 98),Z752,Z752⟩,⟨(R u82 Z1115 82),Z3489,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u126 Z1536 126),Z3900,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z379,(R u98 Z2145 98),Z4079,Z379⟩,⟨(R u48 Z796 48),(R (R Z2699 u120 120) u124 124),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R (R Z1233 u96 96) u120 120),Z3684,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3943,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u67 Z543 67),(R u60 (R u48 Z2229 48) 60),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2933 u59 59) u61 61),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1375,Z3762,Z1375,Z1375⟩,⟨Z1854,Z3973,Z1854,Z1854⟩⟩,⟨⟨Z615,(R (R Z2328 u111 111) u125 125),Z615,Z615⟩,⟨(R u82 Z1000 82),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1442 u96 96) u124 124),Z3833,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u98 Z1937 98),Z4026,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1982 u47 47) u55 55),Z4034,(R u67 (R u65 Z118 65) 67)⟩,⟨Z648,(R u126 Z2365 126),Z648,Z648⟩,⟨Z1051,Z3319,Z1051,Z1051⟩,⟨(R u31 Z1458 31),Z3858,(R u31 Z1458 31),(R u31 Z1458 31)⟩⟩,⟨⟨Z310,Z2065,Z4059,Z310⟩,⟨Z777,(R (R Z2616 u55 55) u59 59),Z777,Z777⟩,⟨(R (R Z1179 u95 95) u119 119),Z3560,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3919,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z460,(R (R Z2191 u47 47) u59 59),Z4119,Z460⟩,⟨(R (R Z826 u96 96) u112 112),Z2745,(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨Z1274,Z3724,Z1274,Z1274⟩,⟨Z1746,Z3951,Z1746,Z1746⟩⟩,⟨⟨Z548,(R u60 (R u48 Z2242 48) 60),Z548,Z548⟩,⟨Z950,Z2958,Z950,Z950⟩,⟨(R (R Z1392 u95 95) u123 123),Z3787,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3981,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z2008 u111 111) u119 119),Z4039,(R u67 (R u65 Z128 65) 67)⟩,⟨Z690,(R (R u48 Z2461 48) u64 64),Z690,Z690⟩,⟨(R (R Z1072 u69 69) u81 81),Z3335,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3864,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z334,Z2083,(R Z4068 u96 96),Z334⟩,⟨Z789,(R (R Z2645 u119 119) u123 123),Z789,Z789⟩,⟨(R u56 Z1191 56),Z3633,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z3925 u96 96),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2198,Z4128,(R (R Z509 u66 66) u73 73)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2753,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1316 82),Z3738,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u67 Z1782 67),Z3963,(R u67 Z1782 67),(R u67 Z1782 67)⟩⟩,⟨⟨(R u67 Z558 67),(R (R Z2299 u47 47) u61 61),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z961,(R (R Z2964 u123 123) u125 125),Z961,Z961⟩,⟨(R u60 Z1404 60),Z3806,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R u34 Z1910 34),Z4017,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨Z159,(R u48 Z2016 48),Z4044,Z159⟩,⟨(R u31 Z738 31),(R (R Z2537 u81 81) u97 97),(R u31 Z738 31),(R u31 Z738 31)⟩,⟨(R u82 Z1107 82),Z3412,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1514,Z3881,Z1514,Z1514⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z2115 u73 73) u97 97),(R Z4073 u96 96),(R u67 Z345 67)⟩,⟨(R u48 Z793 48),(R u60 Z2655 60),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1211,Z3680,Z1211,Z1211⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3933,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z519,(R (R Z2222 u111 111) u123 123),Z519,Z519⟩,⟨(R u82 Z910 82),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1344,Z3759,Z1344,Z1344⟩,⟨(R u34 Z1815 34),Z3967,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z590,Z2311,Z590,Z590⟩,⟨(R u18 Z986 18),(R u126 Z2998 126),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u60 Z1414 60),Z3829,(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨Z1929,Z4022,Z1929,Z1929⟩⟩⟩,⟨⟨⟨Z261,(R u56 (R u48 Z2028 48) 56),Z4051,Z261⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R u82 Z2583 82) 98),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1126,Z3495,Z1126,Z1126⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3901,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨Z399,(R u98 Z2148 98),Z4081,Z399⟩,⟨(R u48 Z797 48),Z2700,(R u48 Z797 48),(R u48 Z797 48)⟩,⟨(R (R Z1234 u96 96) u120 120),Z3716,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3944,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z544,(R u48 Z2230 48),Z544,Z544⟩,⟨Z917,(R (R Z2934 u59 59) u61 61),Z917,Z917⟩,⟨Z1381,Z3763,Z1381,Z1381⟩,⟨Z1866,Z3974,Z1866,Z1866⟩⟩,⟨⟨Z618,Z2329,Z618,Z618⟩,⟨(R u82 Z1007 82),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1443 u96 96) u124 124),Z3835,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u98 Z1942 98),Z4027,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1983 u47 47) u55 55),(R Z4035 u96 96),(R u67 (R u65 Z125 65) 67)⟩,⟨Z660,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z660,Z660⟩,⟨Z1053,Z3321,Z1053,Z1053⟩,⟨Z1479,Z3860,Z1479,Z1479⟩⟩,⟨⟨(R Z321 u3 3),Z2070,Z4062,(R Z321 u3 3)⟩,⟨Z780,(R (R Z2619 u55 55) u59 59),Z780,Z780⟩,⟨(R (R Z1180 u95 95) u119 119),Z3619,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3922,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z471,(R (R Z2193 u47 47) u59 59),Z4125,Z471⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2748 u119 119) u125 125),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3733,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1751,Z3954,Z1751,Z1751⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z2275 u112 112) u124 124),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u67 Z951 67),(R (R Z2959 u123 123) u125 125),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3789,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3983,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z2009 u111 111) u119 119),Z4040,(R u67 (R u65 Z129 65) 67)⟩,⟨Z722,Z2488,Z722,Z722⟩,⟨(R (R Z1074 u69 69) u81 81),Z3339,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3866,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z335,Z2102,(R Z4069 u96 96),Z335⟩,⟨(R u48 Z790 48),(R (R Z2646 u119 119) u123 123),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u56 Z1192 56),Z3635,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3926,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2217 u111 111) u123 123),Z4142,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z906 82),Z2763,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z3745,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u67 Z1790 67),Z3964,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨Z565,(R (R Z2300 u47 47) u61 61),Z565,Z565⟩,⟨(R u67 Z962 67),Z2965,(R u67 Z962 67),(R u67 Z962 67)⟩,⟨Z1406,Z3823,Z1406,Z1406⟩,⟨(R u34 Z1911 34),Z4018,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u56 (R u48 Z2019 48) 56),Z4045,(R u1 Z205 1)⟩,⟨(R u31 Z741 31),(R (R Z2538 u81 81) u97 97),(R u31 Z741 31),(R u31 Z741 31)⟩,⟨(R u82 Z1109 82),Z3439,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u126 Z1533 126),Z3895,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z346,(R u34 Z2125 34),(R Z4074 u96 96),Z346⟩,⟨Z794,(R u60 (R u56 Z2664 56) 60),Z794,Z794⟩,⟨Z1214,Z3682,Z1214,Z1214⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3934,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z522,Z2223,Z522,Z522⟩,⟨(R u82 Z912 82),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1369,Z3760,Z1369,Z1369⟩,⟨(R u98 Z1826 98),Z3969,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z609,(R (R Z2325 u111 111) u125 125),Z609,Z609⟩,⟨(R u82 Z997 82),(R Z3015 u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1423,Z3830,Z1423,Z1423⟩,⟨(R u98 Z1932 98),Z4023,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u56 (R u48 Z2031 48) 56),Z4053,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R u82 Z2587 82) 98),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u31 Z1146 31),Z3500,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3902,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z2151 98),Z4091,(R u1 Z417 1)⟩,⟨Z804,(R (R Z2721 u55 55) u61 61),Z804,Z804⟩,⟨Z1235,Z3718,Z1235,Z1235⟩,⟨(R u98 Z1735 98),(R Z3946 u96 96),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z545,(R u60 Z2233 60),Z545,Z545⟩,⟨(R Z938 u3 3),(R (R Z2935 u59 59) u61 61),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1388 u95 95),Z3764,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1867,Z3975,Z1867,Z1867⟩⟩,⟨⟨Z625,(R u48 Z2330 48),Z625,Z625⟩,⟨(R u82 Z1009 82),(R u126 (R Z3228 u125 125) 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1445 u96 96) u124 124),Z3837,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u98 Z1944 98),Z4028,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1984 u47 47) u55 55),Z4036,(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1058,Z3323,Z1058,Z1058⟩,⟨Z1490,Z3861,Z1490,Z1490⟩⟩,⟨⟨(R u67 Z331 67),Z2076,(R Z4065 u96 96),(R u67 Z331 67)⟩,⟨(R u48 Z786 48),(R (R Z2620 u55 55) u59 59),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3620,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3923,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨Z472,(R (R Z2195 u47 47) u59 59),Z4126,Z472⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2750 u119 119) u125 125),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1290 18),Z3735,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1754,Z3955,Z1754,Z1754⟩⟩,⟨⟨(R u67 Z556 67),Z2276,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z952,(R (R Z2960 u123 123) u125 125),Z952,Z952⟩,⟨Z1394,Z3801,Z1394,Z1394⟩,⟨(R (R Z1903 u69 69) u97 97),(R Z3987 u96 96),(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z2010 u111 111) u119 119),Z4042,(R u67 (R u65 Z130 65) 67)⟩,⟨Z724,Z2499,Z724,Z724⟩,⟨Z1076,Z3385,Z1076,Z1076⟩,⟨(R (R Z1499 u95 95) u125 125),Z3868,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z2112 u73 73) u97 97),(R Z4071 u96 96),(R u67 Z343 67)⟩,⟨Z791,Z2647,Z791,Z791⟩,⟨(R u56 Z1201 56),Z3639,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u31 Z1611 31),Z3929,(R u31 Z1611 31),(R u31 Z1611 31)⟩⟩,⟨⟨Z512,(R (R Z2219 u111 111) u123 123),Z4148,Z512⟩,⟨(R u82 Z907 82),(R u126 Z2788 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),Z3756,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u67 Z1791 67),Z3965,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨Z587,(R (R Z2302 u47 47) u61 61),Z587,Z587⟩,⟨(R u67 Z963 67),(R u60 Z2968 60),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1411,Z3826,Z1411,Z1411⟩,⟨(R u34 Z1916 34),(R Z4019 u96 96),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u48 Z2020 48),Z4047,(R u1 Z206 1)⟩,⟨Z751,(R (R Z2539 u81 81) u97 97),Z751,Z751⟩,⟨(R u82 Z1113 82),Z3445,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u126 Z1535 126),Z3897,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z353,(R u34 Z2126 34),(R Z4076 u96 96),Z353⟩,⟨(R u48 Z795 48),(R u60 (R u56 Z2665 56) 60),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R Z1232 u96 96) u120 120),Z3683,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3935,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z528,(R u48 Z2228 48),Z528,Z528⟩,⟨(R u82 Z914 82),Z2912,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1370,Z3761,Z1370,Z1370⟩,⟨Z1852,Z3970,Z1852,Z1852⟩⟩,⟨⟨Z610,(R (R Z2326 u111 111) u125 125),Z610,Z610⟩,⟨(R u82 Z998 82),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1428,Z3831,Z1428,Z1428⟩,⟨(R u98 Z1936 98),Z4024,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z2041,Z4054,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z775 u95 95) u111 111),Z2594,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1156,Z3505,Z1156,Z1156⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z3903 u96 96),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z2152 98),Z4114,(R u1 Z420 1)⟩,⟨Z805,(R (R Z2722 u55 55) u61 61),Z805,Z805⟩,⟨Z1256,Z3719,Z1256,Z1256⟩,⟨(R u98 Z1739 98),Z3947,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u67 Z546 67),(R u60 (R u48 Z2235 48) 60),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z948,(R (R Z2938 u59 59) u61 61),Z948,Z948⟩,⟨(R (R Z1389 u95 95) u123 123),Z3784,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1868,Z3976,Z1868,Z1868⟩⟩,⟨⟨Z639,(R u48 Z2333 48),Z639,Z639⟩,⟨(R u82 Z1011 82),Z3317,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3839,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z1958,Z4029,Z1958,Z1958⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
