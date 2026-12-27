import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 11289920813158069854226) (lf 12765570287405265141786) (lf 3408231)) (node (lf 10671480967) (lf 1414163272303001626) (lf 16712016041) (lf 1277980)) (node (lf 7895918115861830975622) (lf 5973286983) (lf 136905641074869) (lf 7895918115861830975622)) (node (lf 10671546511) (lf 14027448525) (lf 3260709) (lf 10671546511))) (node (node (lf 11208351879) (lf 4094074901) (lf 139103053766861) (lf 3309933)) (node (lf 3422740499) (lf 8389107741) (lf 129758144315562) (lf 117659958689846)) (node (lf 32437673631771) (lf 58829174300683) (lf 136905574121656) (lf 32437673631771)) (node (lf 3691307015) (lf 12470512453668838203410) (lf 3506487) (lf 3691307015))) (node (node (lf 2885902347) (lf 1396146674501828630) (lf 63229100089443) (lf 3424633)) (node (lf 99516339658901) (lf 499745) (lf 1933544) (lf 126457662455886)) (node (lf 102814874558603) (lf 1053955576194228362) (lf 8658067577) (lf 102814874558603)) (node (lf 3959775243) (lf 6241820755) (lf 3195205) (lf 3959775243))) (node (node (lf 13758472331) (lf 8120639513) (lf 128108608643271) (lf 85772107743256)) (node (lf 47832446984199) (lf 12027664488512367419398) (lf 134156727763122) (lf 136354877866086)) (node (lf 8117414157133615939732) (lf 8707854109071898132620) (lf 3383707) (lf 8117414157133615939732)) (node (lf 1062952877763674252) (lf 12617996333166656798742) (lf 3490135) (lf 1062952877763674252)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 990912328639266970) (lf 3539303)) (node (lf 113810124955783) (lf 12685107355) (lf 59930564976683) (lf 138548935098396)) (node (lf 84628054252200188107210760) (lf 7047159881) (lf 1135041812513849524) (lf 84628054252200188107210760)) (node (lf 2214846489) (lf 1712333) (lf 3309863) (lf 2214846489))) (node (node (lf 13356032135) (lf 16443154611) (lf 139103053652125) (lf 3359091)) (node (lf 5570453523) (lf 103916399599773) (lf 200119438647372) (lf 128655075131446)) (node (lf 50029859659795) (lf 120410416455883) (lf 14020102025498824769596) (lf 50029859659795)) (node (lf 100616656707719) (lf 133605361361107) (lf 3391803) (lf 100616656707719))) (node (node (lf 10403029131) (lf 101717107957911) (lf 133606435250403) (lf 3219847)) (node (lf 954862087519248530) (lf 696393) (lf 15839592656) (lf 1753174)) (node (lf 120407194820747) (lf 7315497035) (lf 3187075) (lf 120407194820747)) (node (lf 1342130966965346314) (lf 14832804051) (lf 3162443) (lf 1342130966965346314))) (node (node (lf 918828892453707914) (lf 101717107875993) (lf 127558852591782) (lf 113259898847256)) (node (lf 118207768879251) (lf 113812943986823) (lf 66528306159669) (lf 138555109113976)) (node (lf 18144022454295) (lf 12322848423588720623630) (lf 3244315) (lf 18144022454295)) (node (lf 2886000655) (lf 14430126230) (lf 3391835) (lf 2886000655)))) (node (node (node (lf 1543626759) (lf 837769598330101906) (lf 1810525) (lf 3342697)) (node (lf 936836692953890952) (lf 1548349) (lf 1630362445917274154) (lf 117658348077086)) (node (lf 720660063086346376) (lf 15638077641) (lf 13872528070710125199416) (lf 720660063086346376)) (node (lf 10805829785) (lf 63227757764691) (lf 3522863) (lf 10805829785))) (node (node (lf 11342651529) (lf 12685058197) (lf 1135028616763637916) (lf 3506547)) (node (lf 14161207443) (lf 139100905906333) (lf 139104127639757) (lf 119859250413626)) (node (lf 50031738707987) (lf 120410282221707) (lf 139104127525053) (lf 50031738707987)) (node (lf 126455112851590) (lf 133605092909203) (lf 3522875) (lf 126455112851590))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 1892455) (lf 3539325)) (node (lf 47830836387863) (lf 1745101) (lf 1666395641519816786) (lf 136354072559706)) (node (lf 8043492070650799079562) (lf 14027432139) (lf 3285391) (lf 8043492070650799079562)) (node (lf 102266125508746) (lf 14832803989) (lf 3457359) (lf 102266125508746))) (node (node (lf 5301723147) (lf 136901614182553) (lf 197919140266056) (lf 128653061865496)) (node (lf 118207768879239) (lf 127008023109831) (lf 139104933028083) (lf 118207768879239)) (node (lf 10551960966121102983190) (lf 114363102478534) (lf 3473695) (lf 10551960966121102983190)) (node (lf 63225610018867) (lf 66526426882121) (lf 3244381) (lf 63225610018867)))) (node (node (node (lf 4764917767) (lf 3825639475) (lf 12839352759550854397980) (lf 3506539)) (node (lf 114359947853960) (lf 68723570860085) (lf 130307900137643) (lf 136350046027806)) (node (lf 828750302635262088) (lf 1663051) (lf 16712106216) (lf 828750302635262088)) (node (lf 1482921) (lf 63227757748243) (lf 3359031) (lf 1482921))) (node (node (lf 1138699) (lf 31339772796951) (lf 6376054863) (lf 3342709)) (node (lf 7748434236364146507923) (lf 1532063) (lf 15906480301) (lf 136351925076026)) (node (lf 87421711769739) (lf 129206509461643) (lf 139104060407996) (lf 87421711769739)) (node (lf 15637881001) (lf 1089988771796639890) (lf 3440961) (lf 15637881001))) (node (node (lf 13624500363) (lf 8120639543) (lf 1612345848116297798) (lf 3441023)) (node (lf 47832446984211) (lf 56630687899719) (lf 134706483716307) (lf 1982578)) (node (lf 103914386186381) (lf 14832771277) (lf 3449251) (lf 103914386186381)) (node (lf 15906218155) (lf 48934106587159) (lf 3162451) (lf 15906218155))) (node (node (lf 5301854223) (lf 33539064487979) (lf 15638257833) (lf 100066027552796)) (node (lf 118208171532423) (lf 963883583378350214) (lf 139104664576181) (lf 118208171532423)) (node (lf 10805829787) (lf 113813011087502) (lf 3293473) (lf 10805829787)) (node (lf 63225878470707) (lf 51133398278219) (lf 3162467) (lf 63225878470707))))) (node (node (node (node (lf 141838208024582) (lf 11289920815357093109778) (lf 121510733439179) (lf 3424615)) (node (lf 13892706439) (lf 1414163272302936090) (lf 15638012073) (lf 126454307012636)) (node (lf 7896026202252887867526) (lf 7047028807) (lf 139104664330421) (lf 7896026202252887867526)) (node (lf 720663361889681550) (lf 14027448521) (lf 3309861) (lf 720663361889681550))) (node (node (lf 13355835527) (lf 7852236853) (lf 121510733389981) (lf 3342701)) (node (lf 5570224147) (lf 11658900734477227950108) (lf 129207784521898) (lf 119858981978166)) (node (lf 50029859676187) (lf 58829979607051) (lf 2072701) (lf 50029859676187)) (node (lf 6912663591) (lf 120410953392339) (lf 3522871) (lf 6912663591))) (node (node (lf 5033385995) (lf 1396146674501730326) (lf 194620672491619) (lf 3449251)) (node (lf 117108525703317) (lf 466977) (lf 15839592656) (lf 128656685744206)) (node (lf 120407060603019) (lf 1053962173263995018) (lf 1056893) (lf 120407060603019)) (node (lf 7181131819) (lf 7852433491) (lf 3227973) (lf 7181131819))) (node (node (lf 112710479093899) (lf 11511308765289750364184) (lf 128108608413863) (lf 86871619387416)) (node (lf 84023517546404981246148614) (lf 12027736546106405347334) (lf 133605831098546) (lf 138553901154406)) (node (lf 8117414157133615939724) (lf 1695823) (lf 3211535) (lf 8117414157133615939724)) (node (lf 352295) (lf 12617996332616565440534) (lf 3539287) (lf 352295)))) (node (node (node (lf 9799024774) (lf 133602810945683) (lf 120960977617050) (lf 3178857)) (node (lf 927828394254614662) (lf 103916399583387) (lf 58830516477995) (lf 100066161770526)) (node (lf 84122774184073) (lf 14027399367) (lf 1135043461982617780) (lf 84122774184073)) (node (lf 2214830105) (lf 1712329) (lf 3162411) (lf 2214830105))) (node (node (lf 10268778631) (lf 12685090997) (lf 1135028616763703500) (lf 3391859)) (node (lf 14161191059) (lf 139100906021037) (lf 16980484331) (lf 136351656640566)) (node (lf 32437673615371) (lf 129206509478091) (lf 14020102025498287898684) (lf 32437673615371)) (node (lf 127005875314855) (lf 120410819158163) (lf 3440955) (lf 127005875314855))) (node (node (lf 11476770955) (lf 12416639143) (lf 15705358563) (lf 3375485)) (node (lf 1237015) (lf 178126521466952) (lf 1990771) (lf 1785946)) (node (lf 120409073901723) (lf 6241787981) (lf 3195139) (lf 120409073901723)) (node (lf 102815948431499) (lf 16443416787) (lf 3244363) (lf 102815948431499))) (node (node (lf 1171471) (lf 136901614297257) (lf 127008761233574) (lf 117657945423896)) (node (lf 87421443301511) (lf 127008023060679) (lf 68727329415221) (lf 87421443301511)) (node (lf 18144022454287) (lf 12322848423588720590862) (lf 3359007) (lf 18144022454287)) (node (lf 166029074677774) (lf 14430027926) (lf 3440987) (lf 166029074677774)))) (node (node (node (lf 2617368583) (lf 1089971177462849682) (lf 68725718605909) (lf 3391851)) (node (lf 114358739894408) (lf 4094124085) (lf 1630361895557480490) (lf 1294366)) (node (lf 828750302635278484) (lf 14027399305) (lf 13872528070710125068344) (lf 828750302635278484)) (node (lf 10805813401) (lf 63227623530515) (lf 3162419) (lf 10805813401))) (node (node (lf 13490135177) (lf 16443220149) (lf 6376087639) (lf 3539315)) (node (lf 12013756563) (lf 851282596235411612) (lf 139104127639725) (lf 1523770)) (node (lf 50031738707979) (lf 129206375243915) (lf 139104597410012) (lf 50031738707979)) (node (lf 12416524455) (lf 133605361344659) (lf 3277117) (lf 12416524455))) (node (node (lf 13624270987) (lf 1515577) (lf 57731273482279) (lf 3359103)) (node (lf 47832447000599) (lf 14228750536) (lf 1666395641519816754) (lf 138553095848026)) (node (lf 8043618172539877081226) (lf 14832738507) (lf 3293443) (lf 8043618172539877081226)) (node (lf 128655344107691) (lf 16443416725) (lf 3490127) (lf 128655344107691))) (node (node (lf 2080497671) (lf 833265998702641304) (lf 197920146923592) (lf 136349643374616)) (node (lf 118209782161559) (lf 118211393151111) (lf 136905641320661) (lf 118209782161559)) (node (lf 10551960966121102983182) (lf 936862535504150670) (lf 3490079) (lf 10551960966121102983182)) (node (lf 63225878454323) (lf 66526426882073) (lf 3293533) (lf 63225878454323)))) (node (node (node (lf 11208302727) (lf 4094074931) (lf 12839492372788570325020) (lf 3539307)) (node (lf 1204243) (lf 68723570860061) (lf 129758144512202) (lf 138549069316126)) (node (lf 1269787) (lf 50033081294923) (lf 136905574121656) (lf 1269787)) (node (lf 1482925) (lf 63228026183699) (lf 3408183) (lf 1482925))) (node (node (lf 1812062219) (lf 31339772698647) (lf 6376054815) (lf 3252619)) (node (lf 86321931657363) (lf 1499295) (lf 1135037413930401964) (lf 138550948364346)) (node (lf 120407194837147) (lf 129207314768011) (lf 1139544861982818492) (lf 120407194837147)) (node (lf 15637749897) (lf 1089990970819895442) (lf 3522881) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 1612345848116297766) (lf 3473791)) (node (lf 30238650327047) (lf 56630687948871) (lf 134706483585203) (lf 2031736)) (node (lf 121506572181645) (lf 15906513101) (lf 3482023) (lf 121506572181645)) (node (lf 12684992653) (lf 47834326425623) (lf 3293523) (lf 12684992653))) (node (node (lf 9961593097067773902854) (lf 33539064487963) (lf 136904835915977) (lf 102265050841116)) (node (lf 118209782210711) (lf 1035941177416278150) (lf 134706483601589) (lf 118209782210711)) (node (lf 10805829783) (lf 1712209) (lf 3178789) (lf 10805829783)) (node (lf 63225610002451) (lf 12765570287955625001034) (lf 3309923) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 121510733439131) (lf 3457383)) (node (lf 13892837519) (lf 1414162721943142426) (lf 1117020816129196200) (lf 128653330300956)) (node (lf 7896026205551422750854) (lf 5973352521) (lf 1135043461982863540) (lf 7896026205551422750854)) (node (lf 1318945) (lf 14027448521) (lf 3326245) (lf 1318945))) (node (node (lf 11208417415) (lf 12416622771) (lf 139103053766813) (lf 3285391)) (node (lf 3422773267) (lf 103916399665309) (lf 1941613) (lf 1490998)) (node (lf 50031738724379) (lf 12175328513094859710474) (lf 68727329366077) (lf 50031738724379)) (node (lf 6912532487) (lf 133605092925651) (lf 3211577) (lf 6912532487))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 194621209362531) (lf 3506553)) (node (lf 810733705035423890) (lf 1056825) (lf 1933520) (lf 136353267253326)) (node (lf 120409073885339) (lf 5436448843) (lf 1056889) (lf 120409073885339)) (node (lf 7181000715) (lf 6241853525) (lf 3293509) (lf 7181000715))) (node (node (lf 11611119757) (lf 101717107974297) (lf 127558852821190) (lf 100065759117336)) (node (lf 87421443301523) (lf 118211393167559) (lf 2007157) (lf 136355146301546)) (node (lf 8117414157133615890572) (lf 43435743043599) (lf 3211543) (lf 8117414157133615890572)) (node (lf 352271) (lf 118211661586583) (lf 3178841) (lf 352271)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 120960977551514) (lf 3211625)) (node (lf 9597722761) (lf 12550824091) (lf 1630362445917470794) (lf 102265185058846)) (node (lf 101715094462613) (lf 15638012103) (lf 2039929) (lf 101715094462613)) (node (lf 1297054836638056472) (lf 1728595) (lf 3309867) (lf 1297054836638056472))) (node (node (lf 11342520455) (lf 12416622741) (lf 995415378645057692) (lf 3424627)) (node (lf 10403111059) (lf 139100906021021) (lf 15906726093) (lf 138550679928886)) (node (lf 50029859659787) (lf 113813212455051) (lf 139104664527069) (lf 50029859659787)) (node (lf 127005875298439) (lf 133605361377491) (lf 3473723) (lf 127005875298439))) (node (node (lf 13624254603) (lf 12282388631) (lf 16242229475) (lf 3391869)) (node (lf 17044108140563) (lf 1679561) (lf 64329148424243) (lf 126458467762266)) (node (lf 120409073868947) (lf 7315529805) (lf 3227907) (lf 120409073868947)) (node (lf 129205167038635) (lf 14295916693) (lf 3342667) (lf 129205167038635))) (node (node (lf 2080497675) (lf 136901614297241) (lf 1908841) (lf 1245208)) (node (lf 118208171548823) (lf 118210990497927) (lf 68727597867061) (lf 118208171548823)) (node (lf 18144022421519) (lf 12322848423038629232654) (lf 3408159) (lf 18144022421519)) (node (lf 1466419) (lf 118211594469526) (lf 3490139) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 1089973376486105234) (lf 68725718605901) (lf 3441003)) (node (lf 114359947870348) (lf 4094124061) (lf 130307900334283) (lf 126454441230366)) (node (lf 828746454143238280) (lf 15638012041) (lf 13872528070709319761976) (lf 828746454143238280)) (node (lf 2392116) (lf 63228026216531) (lf 3277107) (lf 2392116))) (node (node (lf 13490266249) (lf 1499191) (lf 6376087631) (lf 3277173)) (node (lf 14161240211) (lf 1135011022429913260) (lf 16980484301) (lf 126456320278586)) (node (lf 85232590957988797898440714) (lf 129207314800843) (lf 139104597409980) (lf 85232590957988797898440714)) (node (lf 15637749927) (lf 1089990970954121427) (lf 3350935) (lf 15637749927))) (node (node (lf 11476885643) (lf 3825655861) (lf 57731273252903) (lf 3383707)) (node (lf 30238650327059) (lf 1630279) (lf 1666395641519685682) (lf 1884262)) (node (lf 1286173) (lf 15906480331) (lf 3326211) (lf 1286173)) (node (lf 128654404575370) (lf 1098999269653364884) (lf 3211601) (lf 128654404575370))) (node (node (lf 43432789794823) (lf 1116994424628740264) (lf 16712016103) (lf 138548666662936)) (node (lf 118208171532435) (lf 127007486173319) (lf 136905641320629) (lf 118208171532435)) (node (lf 10551960966121102950414) (lf 114363102478478) (lf 3522847) (lf 10551960966121102950414)) (node (lf 63225475784723) (lf 12691900403601361141784) (lf 3318163) (lf 63225475784723)))) (node (node (node (lf 13355786375) (lf 7852171315) (lf 139103053766869) (lf 3178861)) (node (lf 1812111379) (lf 4094074909) (lf 129758144512170) (lf 102266795671606)) (node (lf 17044376608787) (lf 58829979639883) (lf 16712106168) (lf 17044376608787)) (node (lf 12081004712) (lf 12470404365078758055954) (lf 3424567) (lf 12081004712))) (node (node (lf 2885804043) (lf 30239992635415) (lf 6375989279) (lf 3375481)) (node (lf 99516071190675) (lf 12483739806) (lf 15906709713) (lf 119860592590926)) (node (lf 102814874558611) (lf 1053962173398221003) (lf 1056863) (lf 102814874558611)) (node (lf 1044936279962468488) (lf 1744981) (lf 3547567) (lf 1044936279962468488))) (node (node (lf 10537246859) (lf 3825639449) (lf 1612345848116068390) (lf 3506559)) (node (lf 47830836371463) (lf 47834057990151) (lf 134156727894226) (lf 2064508)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 3514795) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 3342675) (lf 15906349229))) (node (node (lf 10671480971) (lf 32439015923739) (lf 136904835915945) (lf 113260167282716)) (node (lf 118209782145159) (lf 1035945575462789254) (lf 139104933028053) (lf 118209782145159)) (node (lf 10805829775) (lf 184723389907016) (lf 3195173) (lf 10805829775)) (node (lf 63225878437907) (lf 12765570287955625000986) (lf 3342691) (lf 63225878437907))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 120960977617098) (lf 3506535)) (node (lf 113810124955787) (lf 12685107371) (lf 1925227) (lf 136349911810076)) (node (lf 84628054252200188107210772) (lf 7047094345) (lf 1117027414004367540) (lf 84628054252200188107210772)) (node (lf 2214846493) (lf 1712335) (lf 3211559) (lf 2214846493))) (node (node (lf 13355901063) (lf 12685058227) (lf 139103053717661) (lf 3482023)) (node (lf 5570256915) (lf 139100906021045) (lf 200118431989836) (lf 126456051843126)) (node (lf 32437673615379) (lf 12175328519691929477130) (lf 14020102025498824900668) (lf 32437673615379)) (node (lf 1324114369164140550) (lf 118211795902611) (lf 3359035) (lf 1324114369164140550))) (node (node (lf 9597722763) (lf 12416639155) (lf 194621209395299) (lf 3187075)) (node (lf 954862087250813074) (lf 1441222253529727008) (lf 1900752) (lf 138552290541646)) (node (lf 120407194820755) (lf 6241755211) (lf 3162371) (lf 120407194820755)) (node (lf 58827831861259) (lf 7852499029) (lf 3211591) (lf 58827831861259))) (node (node (lf 13758603405) (lf 136901614297269) (lf 127558852821158) (lf 102264782405656)) (node (lf 100615582834835) (lf 127007486189767) (lf 68727597867123) (lf 138554169589866)) (node (lf 1302559) (lf 12322848423588720623686) (lf 3522841) (lf 1302559)) (node (lf 319503) (lf 14430126278) (lf 3359067) (lf 319503)))) (node (node (node (lf 1006706695) (lf 133603213598867) (lf 120410617757850) (lf 3228009)) (node (lf 87970460827784) (lf 846779546229620890) (lf 1630362445917470762) (lf 113260301500446)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 13872528070710125199448) (lf 6789122479188201341064)) (node (lf 10805829789) (lf 50033618231379) (lf 3457327) (lf 10805829789))) (node (node (lf 110511187370119) (lf 16443187381) (lf 1135028616763703452) (lf 3473779)) (node (lf 12013723795) (lf 139100905971869) (lf 15906726061) (lf 113262180548666)) (node (lf 50031738740763) (lf 129207314784459) (lf 139104664395965) (lf 50031738740763)) (node (lf 100066833784966) (lf 120410953375891) (lf 3506491) (lf 100066833784966))) (node (node (lf 10403045515) (lf 12282290327) (lf 16242262243) (lf 3416479)) (node (lf 30238650343447) (lf 1745097) (lf 63228563054643) (lf 128657491050586)) (node (lf 120409073868939) (lf 7315628109) (lf 3260675) (lf 120409073868939)) (node (lf 129205167022219) (lf 16443482325) (lf 3440975) (lf 129205167022219))) (node (node (lf 43432789794827) (lf 136901614280857) (lf 66527500755017) (lf 126454038577176)) (node (lf 100615582834823) (lf 127007083520135) (lf 13724936103172250435636) (lf 100615582834823)) (node (lf 17044242358287) (lf 114912858300559) (lf 3440927) (lf 17044242358287)) (node (lf 32439284441139) (lf 66526426882133) (lf 3178845) (lf 32439284441139)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 68725718605853) (lf 3457387)) (node (lf 114359947870344) (lf 8389107771) (lf 130307900334251) (lf 128653464518686)) (node (lf 828750302635278472) (lf 1044949476249747592) (lf 136905641238713) (lf 828750302635278472)) (node (lf 1417385) (lf 50033618214931) (lf 3309875) (lf 1417385))) (node (node (lf 900812294652502150) (lf 31339772796967) (lf 6376087583) (lf 3309941)) (node (lf 14161436819) (lf 1532087) (lf 16980484269) (lf 128655343566906)) (node (lf 87421711769747) (lf 120410416439435) (lf 139104597278908) (lf 87421711769747)) (node (lf 12416524425) (lf 981902380739747986) (lf 3375425) (lf 12416524425))) (node (node (lf 13624369291) (lf 3825655833) (lf 56631493189671) (lf 3408255)) (node (lf 47830836371475) (lf 47834058006599) (lf 1666395090623021106) (lf 1917034)) (node (lf 86322065875085) (lf 13758980237) (lf 3350935) (lf 86322065875085)) (node (lf 12684992683) (lf 1761367) (lf 3342673) (lf 12684992683))) (node (node (lf 5301723143) (lf 1531963) (lf 15638257865) (lf 86871887822876)) (node (lf 118209782145171) (lf 127008023044231) (lf 139104664576213) (lf 118209782145171)) (node (lf 10551960965571011592206) (lf 114363102445710) (lf 3244321) (lf 10551960965571011592206)) (node (lf 32439284424723) (lf 1794139) (lf 3514795) (lf 32439284424723)))) (node (node (node (lf 10134610055) (lf 7852204085) (lf 121510733455517) (lf 3244397)) (node (lf 1812127763) (lf 8389107765) (lf 1062978719843958954) (lf 113261912113206)) (node (lf 17044376608779) (lf 50033081278475) (lf 16712007864) (lf 17044376608779)) (node (lf 1368103) (lf 12470512451469814947858) (lf 3473719) (lf 1368103))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 1859683) (lf 3408249)) (node (lf 117108257235091) (lf 499769) (lf 15839592656) (lf 1687630)) (node (lf 120407060603027) (lf 981897982156300426) (lf 25636634718) (lf 120407060603027)) (node (lf 1400875) (lf 5973385299) (lf 3178821) (lf 1400875))) (node (node (lf 11610988683) (lf 8120639541) (lf 1612345298024710182) (lf 3539327)) (node (lf 47832447049751) (lf 56630151012359) (lf 134156727894194) (lf 128658296356966)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 3547567) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 12617996333166656897046) (lf 3424599) (lf 15906218125))) (node (node (lf 13892706443) (lf 1414163272303001642) (lf 16712016073) (lf 119857237147676)) (node (lf 6715326495144419672198) (lf 1646665) (lf 139104933028021) (lf 6715326495144419672198)) (node (lf 10671579287) (lf 14027448525) (lf 3227941) (lf 10671579287)) (node (lf 11289668611578937106450) (lf 12765570287955624935450) (lf 3359079) (lf 11289668611578937106450))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a375c3ad07cd 0x19542ff46ed85aa 0x15ae32a856a8bff 0xdd2377c12f02e1) (w 0x157c2dd46f18702 0x190632186408b77 0x4bc35945b98b72 0x1bd622484648de7)) (q (w 0x157437bc65d0a7d 0x5d437dc5730df3 0x1584329853e8dfb 0x169a329c63d0ac3) (w 0x17d42c145a78caa 0x1bfe16581950b8a 0x1812380c6530a25 0x1c1622f87038ab6))) (q (q (w 0xdda383c335080d 0xe141694709803e 0x1912386c3810e17 0x157c2ba46458aba) (w 0x14fc2af865e8aeb 0x163c31385708e1f 0x1c4e16a83768e23 0x1b2a38ac0f107d5)) (q (w 0x5ca38bc6c90866 0x10dc3494719825e 0x83c005471b8d96 0x164e32385928e3b) (w 0x1c7e0ca82010af6 0x142a390c259047d 0xc2c1f54723845e 0xbec1bf82d28e4b)))) (q (q (q (w 0x89410847278616 0x75c0ec85348e53 0x1cb625584be8e57 0xb2c2f8863b0b85) (w 0x12ac24d45f18832 0x1cc623f85188e5f 0x174a399c6270ba1 0x15642ce45d38bee)) (q (w 0x4fc0a1800a8ab3 0x179e32a85e68b3b 0x16a22d7c55d0b5d 0x1cde2b687358c9e) (w 0x1b722d7c5af0bd9 0x50400547398a86 0xbc41b8473b827a 0x196632c853e8e7b))) (q (q (w 0x1032387c70f0b45 0x163a39fc4210652 0x21c35f47418ab6 0x10e436440878016) (w 0x166632a85988e87 0x144a322c6450a25 0x16642db47458b72 0x90c2ae85a08e8f)) (q (w 0x190c2ef45a18ae6 0x15ba3a4c56f0bbf 0x189c32d474b8ab2 0x16422c7c53f0b1e) (w 0x19142f045918abe 0x1d3621082d28c8b 0x15ca3a7c64f0c99 0x96436d455d8aba))))) (q (q (q (q (w 0x15f23a8c6a50ae7 0x16960ca85a50c92 0x160410185510b29 0x1d4e2df82ca8aa3) (w 0x155e0ca85570b09 0x14722c2c0b10815 0x10ec349475589e2 0x1d661d783e88eaf)) (q (w 0x137a3adc4b5097d 0x193c2f4475d89e2 0x1d8627885188ebf 0x13123b1c7330ae1) (w 0x151436d4765896a 0x1da632185ce8ecf 0x1b323b5c337080d 0xa54344476d872a))) (q (q (w 0xa54341476f852e 0x169413147718d6a 0x16963ab86c884c7 0x1b5a3b9c4410d2d) (w 0x1dde36c87758882 0x1de634081230d95 0x131a3bdc3a707d1 0x17dc32e477d836a)) (q (w 0x15c250844e8cbb 0x1b7420b86ca8eff 0x11dc18b47818d02 0x12823c2c3830f07) (w 0xdda3c3c1d703ba 0x70c141478985ea 0x190c316478b8536 0x23a3c7c5ab0f1b)))) (q (q (q (w 0x18a2025c04b00a2 0xd6c25d46298caa 0x1e4626384c10cab 0x18fa3c9c1b9062d) (w 0x10d4365463f8e9e 0x191c2a347958d7e 0x654001857b0f2f 0x1a623cdc1c50f33)) (q (w 0x193c315479d89ce 0x1e860e181ea8f3f 0x18ae315864f0c01 0x12323cec79d0d35) (w 0x151c00147a38632 0xc2c17e45478a92 0x1e9601383768a93 0xdd23d3c1470015))) (q (q (w 0x19ca2a4c3790a92 0x1ae23d4c25704b2 0x52c20547ab8386 0x157e2af85b08f5b) (w 0x117a2d8c4e70a51 0x169c32547af8346 0x156e2ad859e8f63 0x1ece02a80570945)) (q (w 0x1ed602880530945 0x1d0c38b83350d7d 0x1ee6255849c8f6f 0x1eee35f843d0d25) (w 0x1aca3dec71b066a 0xa4429b47bf83f2 0x14ca3e1c4e50f83 0x7e426b47c58956)))))) (q (q (q (q (q (w 0x1d3620e874c8f8f 0x1d0c35f47c9880e 0xb1c3a382408e87 0x1764323857a8e8f) (w 0x53420545d9832a 0x185e31386168f97 0x1f3629c82330a65 0xa022adc55b0c09)) (q (w 0x70c248460583f2 0x184e32786128f9f 0xdda3e8c3cb0771 0x190c30a47d38706) (w 0x1344246862d8c5a 0x1f5e2af827e8fab 0x21a3ecc477097d 0x1f6e3ca83630112))) (q (q (w 0x11623eec3cf0a71 0x191c2e447df88da 0x1f8619a840e8b93 0x103a3f1c46d0a31) (w 0x190c30147e5875a 0x1f9e02783748c87 0xfa23f4c2e506e1 0xd4c20547eb815a)) (q (w 0x1fbe17983ec8fdb 0x14223f8c3c905a5 0x1fce28c851f045e 0x16fa3fac4e50a31) (w 0x16fe16580030f2e 0x1e5e0f781f70f31 0x1fde29782330a15 0xb4a3fcc2910a71)))) (q (q (q (w 0xb442184035806a 0x15c1bc442f885e 0x1fee1d683e88863 0x102c3fec3cf09b9) (w 0xcd41b847ff8752 0x14640dc851c9003 0x15462a881949007 0x5c23f6c7ed081d)) (q (w 0x15b2402c43b01a2 0x139c38048078c9e 0x202e3af86569013 0x16fa406c53f07f6) (w 0x137218dc31b063e 0x1cdc141480f8892 0x101c02b83409023 0x1d2c0ba48138816))) (q (q (w 0xa84163474b8482 0x1d1416348158a86 0x9f426b47458a8a 0xc3c01b48178926) (w 0x206e0db8819803a 0x17a240ec475098d 0xe3c2df45e9900e 0x196c29f4807872e)) (q (w 0xffa313c6270cb7 0x17b240fc31d0246 0x4840b846f98df2 0x208e17883ec9043) (w 0x14fa3f3c0570fcd 0x17dc31846578cae 0x1732318c5ed09a2 0xc19285550b6a))))) (q (q (q (q (w 0x1c3e3878240904b 0x17461b686270ba1 0x119a313c6fb02e1 0x1782413c1ab08f2) (w 0x1bba32ec53f0cba 0x193c32b46fb8df6 0xfa2326c64d0c9f 0x17dc2f04829849a)) (q (w 0xa142af865e8bc3 0x1ec4295482b8a7e 0x168a416c29b0502 0x9c1f445a38b7a) (w 0x8c1b8402787ce 0x7c1bc482f86ea 0x20ce2d182449063 0x20d601382fb07cd))) (q (q (w 0x20de1b8882f05f9 0x5c241cc26b0a3d 0x6cc28f483b81be 0x137a0d9c47d08ce) (w 0x6ac233483d848e 0x81426f483f88fa 0x170c165484189ea 0x119c01482f88b87)) (q (w 0x11aa421c46505f3 0x193c2d4484585ea 0x1462327c2830b53 0x841bb484788ea) (w 0x212e27885329093 0xa12426c7870565 0xac0484285825e 0x214609783fe909f)))) (q (q (q (w 0x142a2e2c5c50595 0x214e26e84e30452 0x17b242ac47308b1 0x53c20745ed8bee) (w 0x215e06f82408bef 0x14ca2d4c5a90501 0x16419f4859883a 0x180a42dc49d0936)) (q (w 0x202c1fe46038ed2 0x202e09287698a7e 0xf9a42ec2db06cd 0x11d425f485f85e2) (w 0x1f6e3ed871a90c3 0x1dea3fbc3cf0fed 0xb9c3c2486381d2 0x1bbe21b86ee8f0b))) (q (q (w 0xa2a9c5530005 0x152c00145558aaa 0x15362a680028a97 0x652001c54f0005) (w 0x15f40ca454f8af6 0x15f62bf81948af7 0x6522bfc5810329 0x170416541958b06)) (q (w 0x14fe32f853e8597 0x17e22b3c5bd0acd 0x191c2c545818c8e 0x152e324854a8b07) (w 0xb2a2bdc6490af5 0x18ec30742cb8c92 0x153631d854c8b17 0x170a2bec63b0af9))))))) (q (q (q (q (q (q (w 0x189400145bd8c76 0x15fe312857e8007 0x176a2bcc5f50af1 0x17d42f945c18bea) (w 0x154e2fa85528b87 0x15522e2c5f50b89 0x10ec41d45558b6a 0x176e02a877e8b6b)) (q (w 0x17ce1f883ef0b89 0x1ca22fac31d10b9 0xa5416345f98492 0xedc05b84de8c1f) (w 0x18ee1ae84c48c4b 0x165a323c5610b6d 0xa5c14046498aa6 0x1dfe19488368cbf))) (q (q (w 0x138a3fec3c90ff9 0x5ca41dc4df0796 0xd0a42ec36d0ec6 0x21961bb837100a6) (w 0x16fa433c4f3108d 0x217a434c2dd05ae 0x15542fe486b874a 0x21be02881d490db)) (q (w 0x1382438c5550bb9 0x21d60f68873871a 0x12323d8c7b10505 0xbdc1f648778c26) (w 0x13443c685ce90f3 0xfec2f686068b9f 0x181e18e82db08b2 0xdda323c647058d)))) (q (q (q (w 0xd0c029800505fa 0xf2c29b487b906e 0x21fe16b831a90fb 0x1394268488185ba) (w 0x12ac42d4883887e 0x129c2e28620910b 0x15ec30684708b8b 0x222627e8532910f)) (q (w 0x222e1c68319080d 0xfa2421c4751085 0x139428e488d871a 0x22461198538911f) (w 0x17aa119c2330a0d 0x18c41fd45eb8f1a 0xfb601183ec8c63 0x14e2406c31d1019))) (q (q (w 0x126a119c5330466 0x3b41f4489386a6 0x109c21482d2912b 0x188e2ab8622912f) (w 0xfac1f380b10775 0x129a44dc2eb1133 0x11dc23244a78c3e 0x134a44fc2eb113b)) (q (w 0x112444f48a1887e 0xc3418584be9147 0x131418884c0914b 0x22a62248852914f) (w 0x1372455c4490935 0xfaa456c4f7074a 0x12d440948af81e6 0xd1c1b348b18956))))) (q (q (q (q (w 0x11c428748b38696 0x1344054839c916b 0xcbc24d48b789a6 0x3f443c48b9895a) (w 0x22ee16a83ea90f3 0x22f61a783470919 0xf9a45fc5570c21 0x93c23448c185d6)) (q (w 0x93e175847707d2 0x6f2461c1430fc9 0xc3423341bd8062 0xa2429c48c588d6) (w 0x22ac1a9885a918f 0xbdc1f548c98892 0x233645283e69197 0x2332467c1ed0481))) (q (q (w 0x136429a48cd8956 0x234e05d80b891a3 0xee2468c8d110b5 0x132246ac40d016a) (w 0x37418d48d7894a 0x236e16d83dc91b3 0x235a44dc2cf1135 0x11dc26348d788da)) (q (w 0x2236065888c91bb 0x103246fc38d09a9 0xee400480b50682 0x1f0c16348e19026) (w 0x107c16947c38e02 0x139428d48e38846 0x239e07c88ca91cb 0x6ba474c0f907d5)))) (q (q (q (w 0x12d429948eb8052 0x119c475846491db 0x23be17583ea91d7 0x6cc28f824b11d5) (w 0xe2425f424b88ce 0x35c1f148f1895a 0x12b424d48f38732 0x23de23f82d291eb)) (q (w 0x211c47cc3cf0fe5 0x11fc3f948fb88ea 0x235420347f3859e 0x12cc3c3853891ab) (w 0x23fe14b82c691fb 0x92a480c13f0815 0x99c28d490388ea 0xa9c29b490589fe))) (q (q (w 0x1e34268490789fe 0x11b422e49098cb2 0x1472486c5191217 0xac429c490f84ce) (w 0x12ac24084c09223 0x245601881169227 0x197632e839511b5 0x138a46dc4f5121d)) (q (w 0x77429b490f8766 0xd741aa8406922f 0x246e1ac82d29233 0x247627a820909c1) (w 0x14d248fc065011d 0x12d44254921896e 0xea43a6892385a6 0x189631284dc924b)))))) (q (q (q (q (q (w 0x2352125c4490495 0xcac16949278652 0x24ae0ec81d09253 0xfaa496c5010a39) (w 0xde2384c2f30e12 0x8ac159492f80fe 0x1d4c2e483249263 0xf3c1e58706864b)) (q (w 0x1d4e16889268b93 0x22263a6888905a5 0x134a493c8e30819 0x2262275c4eb03e2) (w 0xdd2499c2cf05ca 0xce4251805180a2 0x23d619588f4926b 0x10b205fc0bf0171))) (q (q (w 0x37c0ba4937859e 0x24ee10c871e9273 0xfa249ec33906e9 0x137249fc3b101ee) (w 0x534207494189e6 0xcac37849438766 0x251619583708de3 0xe0c4a3c47f098d)) (q (w 0xe0c3f4494985a6 0x252e1d883e88fd3 0x1372125c4750495 0x89c108494d8752) (w 0x254618c8378929f 0x14524a9c3530fe1 0x16540ff45158ca6 0x255623684c68ca7)))) (q (q (q (w 0x255e1bb82d508b2 0x21124acc3ab0815 0xecc4804845835a 0x6b417a84689203) (w 0xfac058885e92b7 0x12d4119495d85e2 0x9c428f495f85a2 0xa0a4b1c47d12c3)) (q (w 0x9ac28d4965852a 0xba41bb496788fa 0x25ae061811092d3 0x60a4b6c39507bd) (w 0xe541ee496f826e 0x16be2d7828292e3 0x14724b9c52d0a31 0x33c3a5497589fe))) (q (q (w 0x25e609283fc92ef 0x25ee01280b10015 0x1aaa4bec2f307d5 0x1124251497f84c2) (w 0xde41c083429303 0x97c14f82c69307 0x4a40968552930b 0x26261a684a8930f)) (q (w 0x147a4c5c3890ec9 0x206e40c881b0376 0x14da4a8c06b12a1 0xfc412498d844e) (w 0x103405a8406931f 0x82427a84de9323 0x265617382d29327 0x169438d83af0fd5))))) (q (q (q (q (w 0x14a40df87b0932f 0x2b400547b18942 0x266e23684c29333 0x2a4cec74d0815) (w 0x16944cfc0f701fa 0x268e1f385a49343 0x102a47cc8f90a31 0xe0c1b847eb8fd6)) (q (w 0x269e252848e934b 0x24d24d4c62b09a1 0xb9400582d306b6 0x1eec24d85a505e6) (w 0x1fa416949358f7a 0x126c49a880106b6 0xebc1d683a3089a 0xf9c17287c89003))) (q (q (w 0x1eec2d287bd1002 0x25ec1f548018e36 0x217c2d2493587ce 0x13943d8497b8f76) (w 0x138c270829b0896 0x2c0a680b30d66 0xd6447187e70d02 0x101c08d86dd0822)) (q (w 0xca43f689190f92 0xb94179897b0a7a 0x1c6c2d287bb1346 0x1acc252882c829b) (w 0x2c02a814f0942 0x46c34080ad03da 0x104420f83e909c2 0x1c1c2e487e50dba)))) (q (q (q (w 0x25ec29e87bd1002 0x534169871b05e6 0x16943dd89a305ca 0x2bc3b5800a829f) (w 0x112c41d87fd07d2 0x1c6c0a682d3029e 0x268c17282f312f6 0x117a0a6c5a50f76)) (q (w 0x95c0a7c2430ab6 0x1a9436a87770346 0xb541f480cb1342 0x218c336897b029a) (w 0x1eec4d182f30016 0xa6c340455b8b4a 0x1ec6208841f0a52 0x1f2436e853d0ed6))) (q (q (w 0x1eec172855b066e 0x18043a7871b0b4a 0x5343bb846d08b2 0x25ec36a89a305aa) (w 0x1a02400c51f111e 0x46c0908409083e 0x123c2928282905b 0x180430986090abe)) (q (w 0x1b5423684590386 0x53447c876a8a4b 0x268c17283370f92 0x156c38d85a50f76) (w 0x8b408680c49233 0x1ec420483d50286 0x149422c86010e9e 0x20b448c846d0a2e)))))))) (q (q (q (q (q (q (q (w 0x1b5c16a853d1002 0x25ec36a814d0eee 0xcdc3e486dd0012 0x1eec4d182e50ab6) (w 0x16941f486930e36 0x22dc0f985d8818b 0xa6c2af86290502 0x1ec434086510c96)) (q (w 0xfdc3ab853d083e 0x1dac27383bd0e36 0x1acc41680c50db6 0xcdc3e486dd0bee) (w 0x1b5438d87770ab6 0x1eec4d182e512f6 0x1a4c0a686d90b4a 0xfa402a8998818b))) (q (q (w 0x3143de84a3081e 0x16944d182f30e36 0x25ec0a6844d0f76 0x1f9c4cb800a818b) (w 0x103c179840706b2 0xb9406282d30652 0x169438d87bb1346 0x43603f800a818b)) (q (w 0x536005804f0819 0xbce1f58379003e 0xe8c169837f0f75 0xf5638d85a5018a) (w 0xf54384814d06e9 0x1c6c06283af0f76 0xb94179414d8b4a 0x3141d787bb029a)))) (q (q (q (w 0x1c2a0a6c71b0b4a 0x53419480c50746 0x1c242d2871b0f76 0x1eec0a683370016) (w 0x169438d80c5075e 0x20bc0868374829b 0x53420187bb075e 0xbce2d2871b018a)) (q (w 0xe8c0a683590e15 0xbcc38d85a5018a 0x1d343b740c58f76 0x1d1a0a6c79511c6) (w 0x2a179c53d04ae 0x2bc00543d581f2 0x10341e4891a8a4b 0x8a4108455b881e))) (q (q (w 0x176627184dd0b4b 0x138a300c3ad09c5 0x18a61d684dd0452 0xeb4314821109c5) (w 0x19460a487a68c53 0x6ba385c795018a 0x1c6e232846b036a 0x111a3a3c2f107d5)) (q (w 0x2ec089444790da 0x31404287948eaf 0x60c05a83e88eef 0x31438b80f50eee) (w 0x1c243f3800a8eef 0xf3408947a7870e 0x1e9c0c147b1912a 0x1e543bb87db018a))))) (q (q (q (q (w 0x13404a47a78e2e 0x1f6c3ca838706ea 0x1e9c3bb80f90016 0xdda3bbc0c50e2e) (w 0xaec06247a7870e 0x1ef604280c48f77 0x62c36c81f905e5 0xf3c340876f09c2)) (q (w 0x19b4205899d11c6 0xb4c07280af0162 0xca419b86b30016 0xae406582f505ce) (w 0x1ef40c1837706ea 0x68c36a8777018a 0xbce1c387bb0d4a 0xbcc32880890f11))) (q (q (w 0x3140d186d5070e 0xbce3dd86a50eee 0x1c0c3ddc95508b9 0x1b5c0e182830b5a) (w 0x20bc1bb833505aa 0x1a0414a811b05e6 0x1b540a586b30276 0x1ddc32880890f12)) (q (w 0x147a044c387018a 0xcdc00542f38622 0xdd407580e50623 0x20643bb80c50306) (w 0x21404b81bb06ee 0x2240628387098e 0x1f43ac800a8113 0x3140c087430102)))) (q (q (q (w 0xe3421f87c681cb 0x1f9420784a30db2 0x8c38a47bd8e86 0x1f1e0e186d68e2b) (w 0x39604480e50eed 0x9fc14b84ab0db9 0xcec24d87bd037e 0x1c6c36a84410dae)) (q (w 0x1cd43cf84d7087e 0x1b640fc82410b36 0x1acc1c683ad07ca 0x3d400580cb0572) (w 0x3b4336825701f2 0x31415d86a50e86 0x1b54175871a8f7b 0x124c13f8441029a))) (q (q (w 0x167c2cd86170e6a 0x1b6422781f90482 0x70c15d86a50e86 0x31415c86b30dae) (w 0x9040d08796829b 0x124c30d85a30486 0x70c0a68629087e 0x102c18c833b0dae)) (q (w 0x95c01c87bd081e 0x3b407a866d0016 0x3940c180cb01f2 0xaec35287430eee) (w 0x31415c86b30112 0x5361f4874281cb 0x68c36a82f708d5 0x14743a8459b833e)))))) (q (q (q (q (q (w 0x13942cd823f04a6 0x1e3426b84d5087e 0x7e414085ab0ab2 0x5341c683ad0db2) (w 0x1c2c0bf8681052a 0x1acc072811b0276 0x31415d82b90d4a 0x22604487430eee)) (q (w 0x396251892b0935 0x156a0a6c2f108d5 0x156e1bc83750616 0x1c6a2cdc2eb05a5) (w 0x6943cc45ab85e2 0x14d41ae842c8e17 0x110426847778a6e 0x1f6e0fc84d48f7b))) (q (q (w 0x200618c84a50941 0x1a9240cc17b0111 0x1e7c26a482d8576 0x22de0fc823e90db) (w 0xa4414b85370db9 0x246606282b90d66 0xb1c12b81910cd9 0x31404481850a7a)) (q (w 0x8fc0fc86d89237 0x117423685190ae6 0x246c2db85990bfe 0xe941e583c91232) (w 0x68c06282b90d66 0x17fe1aa84c48ae7 0x15cc169872706ea 0xfa41f582d505ca)))) (q (q (q (w 0x1a944be87470daa 0x2240bd80c50576 0xc341f54573818a 0x24660f1827e8e4f) (w 0x16dc2cc85a7047e 0x1a0412b8295058e 0x7e40c8818f0cda 0xae40c2853d0d66)) (q (w 0xeb436c82bb0d4a 0x1e54062808907d2 0x15ce06288190ae6 0x1666010802308d5) (w 0x224062817d0ae5 0x1e56212840c8ae7 0x1edc2ad48198276 0x1ede2b987170e86))) (q (q (w 0xee231fc63f0a4d 0x68c36a491b8792 0x1f4e17487d29257 0x255614a818f0d01) (w 0x31404482b90d66 0xb4c1d4899c92f7 0x131c1868376932f 0x1d4416349a18706)) (q (w 0xf3c30d88470b76 0x10fc225840b0926 0x268416987ff0752 0xaec0c2853d12f6) (w 0x1d0c2ad83290632 0x5f43db86d70386 0x1acc38b808902f2 0x14f62b980c50572))))) (q (q (q (q (w 0x129430dc3870989 0x16b430b849112f7 0x1d0c2ad831904fe 0x5f43db86d70386) (w 0x7e438b808902f2 0xae4359853d0db2 0x31415d86a50ae6 0x107443e899c82fb)) (q (w 0x25540be441d859e 0x22406282b90d66 0x31623a84668113 0x5f60f7829904fd) (w 0xbf229ec4410d9d 0x11042694573861a 0x1c5e23f84be8b5b 0x67425982ab0a69))) (q (q (w 0x14744018729044a 0x13c426f84dd016e 0x12741aa84a28e87 0x21f616d836a8f6f) (w 0x1bf22c7c58f03d5 0x24ac352495580f2 0x1a3c090867c9347 0x48434049ab8d5e)) (q (w 0x26be257849c935b 0x26ba4d8c1850131 0x67439489af839a 0x2dc401851d044a) (w 0x14fa4d9c4df09ba 0x26d614b87d78fae 0x1c8a31fc63f0a21 0x11aa391c4df1076)))) (q (q (q (w 0x112423349b78892 0x26ee16a846a9373 0x141a4dec3c9076d 0x245c29945078fba) (w 0x141628385048fbb 0xd9a283c4ab0981 0x13c429a4367863a 0x26fe22086a6922f)) (q (w 0x3fa439c4e510e5 0x6724e0c3e9004e 0x1d3421649c383b2 0x27161e7889706b2) (w 0xcec4e3c1430819 0x1194185877c9393 0x4424e5c48308ce 0x22443e249cd8066))) (q (q (w 0x271429c48918956 0x11d426049c58a6a 0x274624084c6939f 0xb4a4e9c31d07fd) (w 0x51420549d58716 0x180e301845893af 0xbea4d4c9a908b1 0x27661dd8899000e)) (q (w 0x26ca4edc2af0a6d 0x123a41ec449107a 0x1640e849dd8386 0x137c10289b293bf) (w 0x278e19a837493c3 0x279644b82b10a75 0x1c1622087050cb5 0x279e36d83f30cd9))))))) (q (q (q (q (q (q (w 0x8a426d80b70429 0x116431584d689b7 0x279e4f386c88c57 0x27a61f3830d1069) (w 0x1374057824d0b49 0x93641d83a507d2 0x1a22d2c4810f21 0x30408c4791809a)) (q (w 0x27b603c869e93d7 0x27aa281c50305a5 0x13dc42c49ef84de 0x214621b885090b3) (w 0x16c24f8c3830e2d 0x10cc4b645b18a82 0x207e21a881e92db 0x1c622fac4350be9))) (q (q (w 0x10ec4794719886e 0x26162a0898491e7 0x197221dc43b1271 0x65c2d2465d886a) (w 0x20262a088088b4b 0x181a3bfc2cd0efd 0x10cc4b846078872 0x203621a880c8867)) (q (w 0x137a49cc5431369 0xfb2285c83b0a16 0x139c32243ed803e 0x112417c44338866) (w 0x110422d42f98dea 0x25c619a855a8c8b 0xfaa4dac351067d 0x277c24d49f385f6)))) (q (q (q (w 0xacc29b49df893a 0x1419c854893eb 0x1b2c4b686c88a93 0x2b40a849f78db2) (w 0xc5618a803682a3 0x2482034c35f00d1 0x14221afc4b70a0a 0x15fc2d945098796)) (q (w 0x27e627386aa8b67 0x17da4fdc3ad09b9 0x141429a45f78676 0x150432685b08a0b) (w 0xff443985288c9b 0x1bdc2b085ed0c96 0x27f60fc824090e7 0x1a7a4ffc2730a39))) (q (q (w 0x19fa500c6c10346 0x5cc38c8a038242 0x277431684d2940b 0x23aa316c1f90882) (w 0xc743654a0788ea 0x4bc5014a098d7e 0x1fc63f880269407 0x19ae06f80cf0cd5)) (q (w 0x282e092812f0ced 0x1a82506c1230cf5 0x19ae335866501a2 0x1a860d180cf0cdd) (w 0x283e35581a30dc1 0x1baa508c387098d 0x10f442e4a138616 0xb6c03c836c90bb))))) (q (q (q (q (w 0x285e06f8242942b 0x130a292c52507d1 0x7dc12244c3870e 0x286e078800a9433) (w 0x13fc3b34a1d81d2 0x1e435f4a1f8e72 0x27de2f089f69443 0x8423edc3950fb5)) (q (w 0x16bc1ff4a238012 0x28960ef80948b5f 0x155a513c5430a55 0x1740ae4a29853e) (w 0xaac153819c9457 0x28be1d987ca945b 0x123a3c4c0830f11 0xcd44c8448f8c2e))) (q (q (w 0x28ce19a882e9463 0x28d603f833706e9 0x146a51bc12b0a8d 0x15f42534a3988ea) (w 0x28ee2368466894f 0x128251ec26f0a39 0x1282195c4ad0656 0xeda51fc4ad065e)) (q (w 0x151a520c4e31076 0x11e42834a4381b6 0x14e44538896948b 0x229c3a64a47896e) (w 0x292e27888029493 0x237a526c3c309dd 0x13943e248df89ca 0x29462788536949f)))) (q (q (q (w 0x1812529c1f90b51 0xc0c2394a558b4e 0x28da52bc45b08be 0x3545214a37824e) (w 0x1f5e0e187d69487 0x135a52cc4b505a5 0x1d0a526c4d3149a 0x13a42694a5b8892)) (q (w 0x29762fd81950886 0x297e039806d0aa5 0x14da530c0b70421 0x12ac2624a6389ee) (w 0x299e335869094cb 0x128c3da80550ab5 0x1ed6279894c8ab7 0x131426384b911ed))) (q (q (w 0x25361c489d48973 0x70c13f44b98972 0x9fc052893a93ab 0x19404a4a698506) (w 0x8bc115853494d7 0x29be22084d694db 0x2a538c8b91111 0xe2c3ec4a7381ce)) (q (w 0x188e31184a88fb3 0x11dc53ac38b098d 0x195c309849294ef 0x184452b4a798882) (w 0x1c6253ec55714f7 0x297c0ca4a7f80f2 0x1f3e18e87ce9503 0x19e2541c26513d5)))))) (q (q (q (q (q (w 0x1924101467984b2 0x192623c8a108407 0x4d62a685690269 0x15a60ba871103d5) (w 0xa8a101c0a50405 0xb6c3d742a38b66 0x1c4612a854e8b67 0x2742542c1dd139d)) (q (w 0x27b43454a87870e 0x1ea44bf866493db 0x19ac06986628ccb 0x1e40ba497f87ae) (w 0x2a2e27f8a3c9513 0x2092312c4f10c49 0x171c1714825868e 0x2a3612c864685c7))) (q (q (w 0x1a62547c5470c39 0x1f6a546c68b151a 0x189a3c7c6050f1e 0x16ca3edc9551356) (w 0x7b42d44a91887e 0x15740f287189527 0x4bc14b86f70c9e 0x2a5e23a851e952b)) (q (w 0x29aa54cc06502c5 0xa440f04a6b870e 0x2a76033815e9537 0x57a54cc2b11531) (w 0x43a54fc41f0186 0xabc0b04aa18182 0x1eac3724aa38182 0x245613489148f57)))) (q (q (q (w 0x44a071c56501c5 0x120c50845658182 0x2a562a18a94954b 0x26ea553c05d0121) (w 0x12bc0f049bb887e 0x14720e6c065039a 0x1a1a0f0c26f09ea 0x96436246798cf2)) (q (w 0x11f428d4aa98d3e 0xabc0ce447d84e2 0x44a555c2b10a37 0xe5426b4aad8186) (w 0x76c0af4aaf83f2 0x2dc39442b5856a 0x154a558c4dd09be 0x672559c1310266))) (q (q (w 0xe442df4ab58556 0xa160e18284956f 0x100255cc26d152d 0x1912191c12d0646) (w 0x1e43464abb8346 0x764455468d8d5e 0x17a44e941d99302 0xcd407245e982e6)) (q (w 0x277e25589de957b 0x1b4a55fc35300b5 0x1b9a560c6bb025e 0x24ba561c6bb0386) (w 0x73c251492f8672 0x1a3409786bc839f 0x1a360ba817100f2 0x19fa562c0290361))))) (q (q (q (q (w 0xda33fc8210dde 0xde04780950626 0x1a20ddc1bb0629 0x8d44bf406983be) (w 0xc5621c887c8627 0xc8a1b3c43506cd 0x10e450a4323886e 0xd7e0cd835e886f)) (q (w 0x255221cc5410c7d 0x10d42e8443d887a 0x73615481cc8ba3 0x10ca21ac43513a5) (w 0xac452344338a82 0x18fe09286848a83 0x208634181250d99 0x25e2329c0030ca5))) (q (q (w 0x169c2f3828110ea 0x21d61d684068b4f 0x69a43ec8c105a5 0x15ec38f85870002) (w 0xa0c0f5821b0003 0x1cd43a081c3050a 0x161e097856d0ae2 0x1d6238fc1250869)) (q (w 0xf3c27048c181ee 0x152603f854892ab 0x24f24bfc143124d 0x64c087493d80fe) (w 0x146c0b049d38176 0xc401988971532 0xe94270451b8176 0x291e212840a942b)))) (q (q (q (w 0x243a563c0330121 0xb3c4f9490f841a 0x16402849f38776 0x29be1ca8a6e80a3) (w 0xb4a4f9c9f307d1 0x75c1af4ac98eca 0xdc2565c9df0f72 0x1f0a2ffc8650bfe)) (q (w 0x277a3e1c5610b6e 0x29224efc7b903ae 0x8a44c64acd8a62 0x2b3e1878114931b) (w 0xd62418035062d 0xbf2568c70d06e1 0x2d42714acf959e 0xdbc19f40b38166))) (q (q (w 0x24f61c3893c86df 0x2ada569c7fd0855 0xe1c51a43998732 0x2ade0f9870a946b) (w 0x27d256ac0f70ff5 0x3f44be49f58fba 0x285627b8a1495af 0xfa256cc05306ed)) (q (w 0xec42714adb874a 0xcc42034add841a 0x2b861d1883495bf 0x2562571c3cd0221) (w 0xc3417d4147828e 0x14c4ae800a92b3 0x2b7c409495d86ee 0x53e0d1814e95bf))))))))) (q (q (q (q (q (q (q (q (w 0x6ba189c31314cd 0x11a418b877d0036 0x68c390477d88ee 0x2b960f8872094cf) (w 0x2b9e16883a91025 0x1baa574c0f51295 0x16945034aeb8b36 0x2bb61d288348b4b)) (q (w 0x2bbe41a84490bb1 0x44408b822d0191 0x199c0c5867a8193 0x158604485608ccf) (w 0x1b9c36384350da5 0x2a360448a8c95e3 0x8e011801f07d5 0x29fe3678a7f0d85))) (q (q (w 0x2bce044812f07f9 0x1be621a80890df1 0x21ca330c1890cc1 0x494439c0891526) (w 0x2bd603e800a9527 0xd7425d87f1144a 0xb3c2154a25898a 0x63c2174af7859a)) (q (w 0x8441138a2a95f3 0xfa4270800b02fe 0x1fc41e483d1079e 0x10bc51283590856) (w 0x9dc15d8ae915ee 0x2ba4577442f95f2 0x18ee1ac863a8fe3 0x1fc41e4842b8856)))) (q (q (q (w 0x10bc57b82770576 0x1fc60978872885f 0x163e04481a30b1d 0x2324224835d15a5) (w 0x10443f8869290e7 0x1b2c14b8739085e 0x1fc6240819c885f 0x1b7241cc4811071)) (q (w 0xa6c549442f885e 0x289605785f88537 0x28ae28c846109b9 0x8c4274a9387ce) (w 0x19860c38660909f 0x2ba41f480fb0bb1 0x2bbe40686d695a7 0xe3435f87670d96))) (q (q (w 0x109c214841110fa 0x1b2c2088aee90fb 0x2b4c1c686bf0ece 0x1c7c3404ad38896) (w 0x22432b875f0dae 0xa542d7471f8ece 0x1a0450481c3024a 0x1afa2d7c0890dae)) (q (w 0x1a0238fc6cb0e3e 0x104438f4aef824a 0x9dc569842f10fa 0x1a0440f86928e3f) (w 0x22432b875f0dae 0x1a4a40fc6bf0ece 0x1b2a569c681030e 0x2144349481f903e))))) (q (q (q (q (w 0x138a57cc6d71412 0x2bee1f485d9015e 0x104432b875f15f1 0x1b2c044871f0ece) (w 0x2ec07481108e3f 0x2bf625588a695f3 0x11241ae88ad0859 0xb3449b48c99192)) (q (w 0x2244058680926f 0x24dc2088835071a 0x202e38f842f1192 0x10bc4058afd112d) (w 0x1c7e3b386cb0e3e 0x10442d7c5af0d95 0x137c1d885f89017 0x11ec393844b13d2))) (q (q (w 0x1d5413b880b112e 0x10bc38f84f10a32 0x20f6278883c8bf3 0x1ddc4a9822b1099) (w 0x1d542788277126e 0x11fc44b484d8792 0x17e441e89e9109a 0x1c7c27885190eaa)) (q (w 0x2334169442f885e 0x169a2fcc4ab11a2 0x191a2d3c089024a 0x62c33b46478112) (w 0x20d2330c6610cc6 0xf244aa471f8792 0x17a604485e8907b 0x752426c42f0d65)))) (q (q (q (w 0xdb20eac05d00ca 0xae434980790dda 0x196c4068733071a 0x104435f86d7063a) (w 0x10bc04486b30e72 0x1c7c215442f8d96 0x10ae217887315ee 0x10be0d186a10d29)) (q (w 0xf3c48e880313fd 0x22432c48738792 0x23460f684e28cb3 0x168604485a11511) (w 0x138c2d180cb119d 0x20341c6853f07d2 0x2132467c0890822 0x207e208881f0572))) (q (q (w 0x10b2464c8c90855 0x232438f89538c76 0x1b5a40fc937103e 0x207a464c6cb119e) (w 0x232243ec42b10fa 0x1afc3b3887d0896 0x17e436d86a504b2 0x213415684270852)) (q (w 0x1da22fcc42b103e 0x271426247698112 0x28b243ec4ab103f 0x213443987771496) (w 0x21ce21585f909e2 0x1c7c3bbcab50eed 0x10ac2fc84f1109a 0xf243bb48c9926e)))))) (q (q (q (q (q (w 0x200c13788c91526 0x13c442688730eaa 0x12fa3bbc42b0bf2 0x13c439848738902) (w 0x10ac2fc8777112e 0x2762215c84d056e 0x17e621588350e3e 0x5d20b8c08902e1)) (q (w 0x2241ee41758112 0x5ce044817287bb 0xffa0bbc08902ed 0x2241fe43ff8112) (w 0xfee04483fa87fb 0xf8a1f0c08907c1 0x2241ef43e38112 0x1006044840087bf))) (q (q (w 0xdaa1b4c08906d1 0x2241b6436b8112 0x1bf604486fc86db 0x20223a5c0890e95) (w 0x22438747778112 0x1c0604487008e1f 0x195a29fc0890a7d 0x22437b46578112)) (q (w 0x196e044865a8def 0x20aa318c0890c61 0x22431348098112 0x20ae04488b28c4f) (w 0x25e2426c0891271 0x22438248b38112 0x232604489088e0b 0x1932467c0891409)))) (q (q (q (w 0x2242d4464d8112 0x1f5e04487d68b53 0x193a484c08914f1 0x22454a464f8112) (w 0x255604489769273 0x15a24bbc08914a5 0x22433f45698112 0x145604485148cff)) (q (w 0x1a323edc0890fb5 0x22437d468d8112 0x25e60448a888df7 0x25ca044c0890f85) (w 0x17841f047c388fe 0x19ac189868a93ff 0x91e12387288627 0x19ae27887311245))) (q (q (w 0x180e16d860306d9 0xf8a398c4af0989 0x244e049238e92 0xddc1ba82fd0686) (w 0x5c43778a0c940b 0x2a5c11785088ddf 0x1740af4a0d908e 0x29e6117827294a7)) (q (w 0xdaa544c0f70ef5 0xadc26d4a9380f2 0x5ca26dc51d04a2 0x240804a958242) (w 0x29c2df4ab5800a 0xebc4114af78782 0x2c0625b84c495ff 0x6ac23c82690379))))) (q (q (q (q (w 0x6f627e88468357 0x334083809d02e1 0x3362ba853e813b 0x195a581c07f154d) (w 0x4e40af4b058e9e 0x70c4044b0780ba 0x2262a280889613 0x10321b7c35106dd)) (q (w 0x1d7c200414b8296 0x135c2f584008a8b 0x2c2e18c84008bd7 0x22223b4c3950ed1) (w 0x1002586c38b0712 0x8ac29b4b0f872a 0x2c4e22086e49623 0x12a2303c4410c0d))) (q (q (w 0x1340344a8f951e 0x672034c3750126 0x11fc25b8519143e 0x146258ac73913e2) (w 0x8ac0ce4b1789fa 0x67258dc51d1633 0x200c58d4b1d84de 0x12d423f887a9637)) (q (w 0x2994262881d098e 0x1ce45808b18963f 0x2c8e50f85189643 0x672592c7c313e1) (w 0x2c9e39c87cd1602 0x200c28e87dd1631 0x2c943a64b298a6e 0x287c1378520964b)))) (q (q (q (w 0x1d9c4e88b209657 0x1d263a483de965b 0x18fe36789d50c7d 0x287c29b8b2d0a39) (w 0x2a1c59384b7033a 0x1ce2367c7390ece 0x1ce458f8767164a 0x2cb63b383870d9e)) (q (w 0x21bc0a8828f0579 0x1a41f4807f010a 0x206c1e48267044a 0x2194169851d1516) (w 0x12ac298852d033a 0x225c30d84b7096a 0x1ce45968b15164a 0x1d9c54383870d9e))) (q (q (w 0x17aa298c6bf02a3 0x2a3a1cdc39b03fa 0x4c41cd41c7838e 0x13c429688e08263) (w 0x67413587288737 0x1d7426e8225016e 0xa0a135c7670e72 0x1ce414889df0f8e)) (q (w 0x11042e745eb8d66 0x53a2e7c3950bea 0x1b5c36a82570882 0x14620a7c66d0d4a) (w 0x1ca642386cf93d2 0x14bc41a89c510c1 0x226c0a747c78e52 0x1ce43e3814f919a))))))) (q (q (q (q (q (q (w 0x32c1f382d50996 0xfa407d889502a2 0x132c0a787388f8f 0xfa406583e705aa) (w 0x53c4e78834829f 0xfa407d8151112a 0x206c0a78a589037 0x22541f484fd01f6)) (q (w 0xe543b386c90e52 0xfdc1c681510e72 0x53e004833e81f7 0xae4123863b0942) (w 0x67425587c50e56 0x11d4270844b044a 0x1d8427884dd0902 0x54439c86d90eaa))) (q (q (w 0xfdc07d8767048f 0x12e415940fb871a 0x14cc3e6853909fa 0x1eb409d88b10e72) (w 0xace39c81510816 0x1d9c39c86cb1492 0x11fc4b9838d01f6 0x1d9c36582b30e9a)) (q (w 0x3ee39c838d01f6 0x229c39c87c30ecd 0x1d9c159872b8e9a 0x11043ea42b38e72) (w 0x227c28c86d509ca 0x1b5c25282cf0772 0x1d9c3b0844f0db2 0x12d41a080090632)))) (q (q (q (w 0x1eb60a887390956 0x12d43d68b1705a5 0x14823e1c7390ece 0x13f40a585371262) (w 0x20643b382d30e9a 0x14643b3486f8e72 0x1b5431686a4919b 0x52c44f88390d66)) (q (w 0x13fc296839b033a 0x21bc16788cd09ca 0x1d8436c844f0f86 0x12dc252876702a2) (w 0x1ce425586d7096a 0xb6c0fc862a8297 0x110435286c90d66 0xaec1d186d9120e))) (q (q (w 0x1d34492819d0daa 0x11fc240847505a6 0x12ac36b814b08da 0x1d9c07d84b7096a) (w 0x2ada0a5c2b30e72 0x116c24980a50086 0x1c0c30b85eb04fe 0x70c319862f0abe)) (q (w 0xaac22086b309a2 0x139436b819d0522 0x22e43e685390db2 0x249422686d511da) (w 0x120423a88890e9a 0x1ce43b3846d08fe 0x18ae52487388bd7 0x14cc27e894d097d))))) (q (q (q (q (w 0xacc0a585eb0c56 0x52e39c876701f6 0xace25f88a51389 0x13f42f5c9d90769) (w 0x1ce4425862b8a66 0x11d423f814b02a2 0x245a316c7670982 0xd642f587551642)) (q (w 0x11d431683c905a6 0x1ce4260847f0902 0x18b60a5876702a2 0x1d9c39c826b0ea9) (w 0x100416f8ab284d7 0x190c2f6863708b2 0x1f5430a861909de 0x9ac36c8441091a))) (q (q (w 0xf2410b89070d66 0x1b5422583bd09fa 0x120423a82d3033a 0x1ce4291846d08fe) (w 0x1b5c18e87670a1a 0x11043fa87d4877b 0x1d9c3b086d9063a 0xbac1da44ef8e72)) (q (w 0x1b540de846505a6 0xef43b0844f09de 0x12dc25a84ab0dae 0x3ec39c862d094a) (w 0xed60a586cb0ece 0x273c255844f1205 0xed412384cb0e72 0x2c9a1dec14b0ece)))) (q (q (q (w 0x22141a8835310e6 0x1d9c0a887390936 0xb6c4cd89a88c33 0x206c29986c909ca) (w 0x1b5c22080fb0e72 0x1b54265844d0c32 0x1d9c1da8247077a 0x13942e7462d8296)) (q (w 0xdec40d85330d92 0x1b5436587390c5a 0xef422686190dae 0x1d9c1da82470996) (w 0x1f8c30345cf8296 0x1f1c31886c909ca 0xc7422085cf0822 0x1b2c07d86190dae))) (q (q (w 0x132c1de844d0daa 0x52c3b383b5048e 0xb6c39486c88b9f 0x139430a864308b2) (w 0x13bc3ea848d08da 0x12ac36b831d0882 0xef436a85cf094a 0x52c36583b5048e)) (q (w 0x3ec0a887390ece 0x52e01d854681f7 0x1a4a123c4b70e2d 0x13021dac0fb00f2) (w 0x13be3b383bd88fe 0x23822e7c72b0e71 0xb34167866b15fa 0x1d9c2e7873902a2)))))) (q (q (q (q (q (w 0x67425b84c08c0f 0x1d9c41c8739120a 0x185425e8b0c8c2b 0x1f4225ec7390ece) (w 0x2644203884709e2 0xda418a83190daa 0x1a9421d85710e66 0xed43b3837b097a)) (q (w 0x3ec34985cf0e72 0x12d41cd44bd87ae 0x6f423a88610e5a 0x222c1b6439b908e) (w 0x15c42ef873307c6 0x15be21d80df0ade 0x267418c811b10b9 0x12ac538462d880e))) (q (q (w 0x15d408d81728c6f 0x116418c8609081a 0x18dc36b84410c06 0x18b449286d9089a) (w 0x1a94303861508da 0xe6c36a82db0ade 0x1d9c0a883d7097a 0x1a4c39c85cf076a)) (q (w 0x262c169439b81f6 0x11d44f483a3097b 0x1ce43b381510c2a 0x67425b84ee8adf) (w 0x20e42b7847f120a 0xe6c36487390ece 0xb5418c836c89df 0x32c08d83eb081a)))) (q (q (q (w 0x15d4399817502e6 0x1b5a2b7c6330c5e 0x240c36a84410e5e 0x1d9c39c84d1087e) (w 0x182659487388c0f 0x67436a89130ee9 0x1d9c39c82ab1206 0x223426a4615887e)) (q (w 0x1f2c4e044d58e96 0x6742688271071a 0x7e435982ab0c2a 0x13bc352825309aa) (w 0xed407d86930ade 0x13c436c84ff09ca 0x173c1cd86c90c12 0x1b5a26ac7670e72))) (q (q (w 0x113431b838d0f7a 0x2a5c23f89e90daa 0x1a4c2b781510a3e 0x1b6427283b501f6) (w 0xe6c364860909e2 0x13be3b387390b9e 0xb4c1c687ad0c0d 0x135429c84b51162)) (q (w 0x13c436c84ef0a2e 0x15bc30484e509fa 0x1d9c0a8839b0d92 0x1a4c39c85cf076a) (w 0x12dc488439b81f6 0x1a4c0c4866c89ab 0x145e240896089df 0x145c0ce8a1f13b5))))) (q (q (q (q (w 0xe6c56984d509de 0x173c39c876701f6 0xed421d86a48737 0x1d9c07d86931072) (w 0x1b2c18e86d68adf 0xc541b6837b0e5a 0xb6c2b785710e66 0x12041cd83b50e72)) (q (w 0x244c227456f8ece 0x15c624087610366 0x15c4364856f0da9 0xdb22b7c7390ece) (w 0x33c18e81750ec6 0xb5436586a50dae 0x13f413888990cda 0x15bc48988030a3e))) (q (q (w 0x1a4c41c839b076a 0x1d9c240876101f6 0x145c277456f8e72 0x15be2b7876701f6) (w 0x1ce444b847f14e9 0x173e07d8ad30ece 0x672303c4d50339 0x13bc2e784d51516)) (q (w 0x1d9c07d873915a6 0x110443b45cf8ade 0x1c6436c84a50ada 0x1acc528853b063a) (w 0x224448382af0dae 0x135436a819d143e 0xed43b3873908ea 0x3ec34985cf0ade)))) (q (q (q (w 0x181a29dc39b0d96 0x1d9c39c853b1646 0x22f40e3453b8ade 0xb7c098848d0926) (w 0x17a442e84410c26 0x233c09786d90ada 0x112c359831d04d6 0x287c44889070dae)) (q (w 0xed439c85230336 0x1b2c07d86930b9e 0x11d436a853b0736 0x18ac41a41318ece) (w 0xc7422086030d92 0x1b6422686190dae 0x4c40ce84b71096 0x11b423f84750daa))) (q (q (w 0xed43b381510e72 0x4c61cd86cb0ade 0x10041ca88990d91 0x1b64365885d05aa) (w 0x1ce43b381310ec2 0x1de40b9856d0ebe 0x173c1da839b0a76 0x1b5a0a8c0fb0d26)) (q (w 0x54418c831d11fa 0x1d9c39c851909fa 0x546098839b0d96 0x1acc12981f912a9) (w 0x241c290866d0d4a 0x67450f8b2b120a 0x4c43b086d902a2 0x15bc1da87670e72)))))))) (q (q (q (q (q (q (q (w 0x4c607d86930b9e 0x14d418c87871635 0x1b5c3af84ab07fe 0x1de40b985e90ada) (w 0x1ce4466847f112e 0x1a4c2e783b50ece 0x10441cd86cb01f6 0x18ec16940fb8262)) (q (w 0x1d9c07d813109fa 0x141c39c41518e72 0x9ae3b3815108fe 0xe5436482b31131) (w 0x240c36a84410c62 0x14bc29684fd09ca 0x113c0a8847f0db2 0x1d9c39c80fb09e2))) (q (q (w 0x104413586d7063a 0x14c41cd86cb0262 0x1afc386881c81f7 0x13fc0ce4131837a) (w 0x12fc28c84b713a2 0x120425b819c82a3 0xff2135c4c502a2 0x1ac37e42b3872a)) (q (w 0x3ec3498661140a 0xe6c0c080688737 0xf2458f83e90196 0x8ac29b8b25112e) (w 0xb4c27f851d04ce 0x6ec255847f096a 0x1a60a8826b1516 0x29b21cdc74d0a6d)))) (q (q (q (w 0xe6c58f870900d2 0x9ac27f851d0456 0x1bf2034c15108fe 0xe541f1415181f6) (w 0xb4c3a6814684d7 0xed60358150828f 0x191a034c13100d1 0x183c340413181f6)) (q (w 0x15821fec0fb0d66 0x1bbc35844ff81f6 0xe1c03445218cfe 0x14c6148813080d3) (w 0x216a29dc4ab1389 0x14e22b7c49b06a2 0x12dc3dc863b03ae 0x17a603486be8b9f))) (q (q (w 0xa6a16cc2d908b1 0x3ec32b429b882e 0x1bda301c79f082f 0x3ec387460981f6) (w 0xf8a30cc1f90c2b 0x3ec464462b8bc2 0x18c62f086088c5f 0x174c0bb83db06d9)) (q (w 0x18ce436865687b7 0xf8a31bc07902ed 0xd96200817706ca 0x182231dc7330cb5) (w 0x19ae0b886618aba 0x26233fc479098d 0x147a377c0670712 0x196a38bc51914f2))))) (q (q (q (q (w 0xca44ca46178c2e 0x1cae386837506ee 0x1542397c0a10aa1 0x8dc52b47398436) (w 0x147c11788468e97 0x2141bb476788ea 0x101405a83b68f5b 0x3340b944058792)) (q (w 0x1f0e07d853e8f7b 0x14aa3e3c31d0801 0xd4c1b8452b960a 0xf400887988f97) (w 0x157431381730506 0xf632b87350dee 0x193a3e8c63b0be9 0x1bda3eac125052a))) (q (q (w 0x19623f1c2db13fe 0x8843cc465981f6 0x42404e8107001e 0xa5c295400f82ea) (w 0x41e0c3860e813b 0x124a007c00f058d 0x96435c41098c2e 0x124e1a784a68443)) (q (w 0x422253c8330a7d 0x185e0e1852b81f6 0x20223ebc0fb0fad 0xefc1d047f583f2) (w 0x1c62401c3e107c6 0xa4c2a740cd819a 0x1c660b78a430502 0x189c3878a370e21)))) (q (q (q (w 0x14fc2af87970e32 0x17243e2471981f6 0x17261c1870d0e9a 0x16122adc3350ab5) (w 0x64c4e640ad815a 0x20260778a728b0b 0x5721b7c05306dd 0x1e41b6481b827a)) (q (w 0x1f8e07d87e29067 0x1b5242dc0fb0879 0x10f435f47758eea 0xb6c135443d8d26) (w 0xd5e1ab879084d7 0xeea2d6c5ad0d09 0x20ca3c8c51d0796 0x294a3b1c9790ec6))) (q (q (w 0x21760c28ad30282 0xde002805f006d 0x17e097858702e5 0x28e22c3c8670971) (w 0x1bf2133c26709ea 0xb1410c819514be 0x34c1f042c581a2 0xde41a8837687c3)) (q (w 0x6c456288488dfb 0x1d4e21087529093 0xe6e16784fd0735 0x1f4a430c36300d1) (w 0xea427047d38106 0x291c569486d89ee 0x21de27884dc90df 0x23fa445c42112bd)))))) (q (q (q (q (q (w 0x63c583488d8a86 0x1dae3b58ade9123 0x1a3201bc197006d 0xb3c38f468d82ce) (w 0xd616780348e3f 0x272458c4b50a71 0xe2c01a409d8a86 0x20742c38654806b)) (q (w 0x9643454543939e 0xa24297840a8b0f 0xbc400289348513 0xf9a297c5ab029a) (w 0xd4419e45ab89b2 0x233651284e08cab 0x1312467c4f31455 0x5822b7c4ad0ade))) (q (q (w 0x4bc35742b5856a 0x1f1a35ec68f0d7a 0x288c0e847c7825e 0xec410784e291db) (w 0x54e027815291fb 0x90c101c2190405 0x33c42d48ff848a 0x6140b18ad2920b)) (q (w 0x24462c38698920f 0x2212110c2210d39 0x77442549138ade 0x964446492594a2) (w 0x24d651086929263 0x1aea4aac0e90171 0x1aee3b7867b0542 0xf723b7c4f913b5)))) (q (q (q (w 0x19c0b1496185b6 0x103448d840e92e7 0x126c4e184a29237 0x128e07d87f48937) (w 0x230a4cdc9e707bd 0x1e1c48b48c38676 0x6cc24d44b38966 0x12b443941b38892)) (q (w 0x13d627a89e090e7 0xcec1f489990815 0x21d643a83ad004e 0x64601581910221) (w 0x1fa24ccc4f50935 0x26a6172870d15b2 0x22c644b88b105a5 0x206a4e0c34f0be1))) (q (q (w 0x18c44b6481b8176 0xfa423184da8c63 0x118e079826d07d6 0x1da226dc0fb1019) (w 0x3ec32d476981f6 0xda24e6c70312db 0x8b408849d1863a 0x282c33d422d822e)) (q (w 0x19ee50186b10246 0xf6a358c2950cf9 0x70c32743db8aba 0x276e029836093b3) (w 0x15124f0ca4b0339 0xc7420b860907b6 0xfcc33143db80f2 0x23442d445458d32))))) (q (q (q (q (w 0x4944598295071a 0x1cf2459c6f70bda 0x2c4239ec70912ba 0x1f94215422f845e) (w 0x1fce26587f291a3 0x25760e080710b1d 0x12324ffc0d91431 0x20721a6c345069a)) (q (w 0x2c62501c9cf06b6 0x281652887551496 0x20ea059c4490165 0x298a292c3a50a4a) (w 0x22e42b74a0b884e 0x2866558851c8adf 0x62e336818b0d01 0x287e35b84410d69))) (q (q (w 0x11ca4dfc9bf0d51 0x3ec31d4a218c22 0x16362c681c88c77 0x288e08d866102e5) (w 0x2812330c66102ed 0x224c4424a05924a 0x14ec39648938956 0x31c1188162944b)) (q (w 0x1bea063c00900ba 0x4bc20040d181a2 0xa843414231872a 0x27dc37b42a18dc6) (w 0xd541a884c493ef 0xd441c0882e86a3 0x85427988f686a3 0xd4428f851d0452)))) (q (q (q (w 0x9b40778251000e 0xf4c1694229856e 0x1bf408a82f30a3a 0x8413680ef1092) (w 0x6c01481a9035a 0x28dc402401b8452 0x45623a895a8043 0x1a6c33a80210a9d)) (q (w 0x1acc034888d0526 0x1b2400682530c8e 0x16ec304855d0036 0xadc1b180fb0a7e) (w 0x6a615d84ee8043 0x454114c77f1291 0xd4600f87a485e7 0x8540cd84bb0989))) (q (q (w 0xcd43bf82b7000e 0x1ed44308115105e 0xbcc1a8844b04a2 0xcd426384811092) (w 0x6a40108115105e 0x19d210ac2bb0036 0x346369869b01a2 0xbce34a89390d99)) (q (w 0xaec00d81a90041 0x153c51b85a88043 0x944349821f03da 0x120425288490a4e) (w 0x191c32584c7098a 0x1acc06882970ac2 0xaec010835110c2 0x1b2400d81a9042a))))))) (q (q (q (q (q (q (w 0x45407d800d056e 0xb1a00dc38715ae 0x99455040219536 0x2444b5870c81a3) (w 0x24540ce411580ca 0xaec56980d1022a 0x3bc0c280830056 0x3be38685fe81a3)) (q (w 0xbe174802f062d 0x6a208ac0fd0fdd 0x14425040d181a2 0x14402d41a98672) (w 0x1fc3f3832d00c2 0x8561c3835080c3 0x87e4a787f709c1 0xc5e09c807d0305))) (q (q (w 0xb4c18585ab113d 0x280c4338847098e 0xbc439e435188ea 0x21ac38642f18856) (w 0x1472178c42b05e2 0xe9427983e9119a 0xcac39881d086ab 0xb3c57641d186fe)) (q (w 0xc5e0c783168657 0x12ee1f3846115f5 0xf9c25d846111f9 0x8161028a408977) (w 0x158636b86f90d7d 0xe3e209838f1019 0x16da2adc55b1579 0x28c20045ab89fe)))) (q (q (q (w 0x1bdc2f681290c4e 0x1be612d82428def 0xf8237ec7371529 0x2b343e243e187e6) (w 0x1cde57e853a8e63 0xd92327c0fb0c9d 0x29921b2c39701ae 0xb9c4d243978e6e)) (q (w 0xd9e31d83668e7b 0x189c323827b0e1d 0x1774401462781f6 0x9841f980888bbb) (w 0x145607d85148113 0x205a323c12f02ed 0x10941c6840d0632 0xe4c26b470f948e))) (q (q (w 0x187c2a385bd03ea 0x5425486230c3a 0x19140f58303007e 0x196c381853f0b22) (w 0x4241a486570f3e 0xb3c4d441098882 0xe4e4db86d883eb 0xb4a063c0c71121)) (q (w 0x19c04a435586aa 0x1eb21c0c3810a7f 0x16f638682d305ca 0x22da30fc7430db1) (w 0x27232bc1f91232 0x180436c409d894a 0xb3425a881e8c03 0x138e27186d88cb7))))) (q (q (q (q (w 0x1214167830d01dd 0x131445389c4861b 0x1d0e3cb827e890b 0xe3421f84cf09c5) (w 0x191e03c8646899f 0x1f0a3cfc42b1095 0x1ed612287a58b46 0x1ef23f3c94b0db1)) (q (w 0x24b23dec0fb00f2 0x139c46447ef84de 0x197a3fbc0fb072a 0xc7c200465f825e) (w 0x4a41b2431f825a 0xda6440836886cb 0x13ee45484fb101d 0x1fd40fc81e9094d))) (q (q (w 0x242c28f41e981f6 0xeb61d686d8894f 0x1b62104c2090db1 0x13e436c420b8416) (w 0x137e26f86d889f3 0x1b6226ec4dd0db1 0x112436c44e189c2 0x1c7638e86d88893)) (q (w 0x1b62227c4cb089d 0x132c10944d989b2 0xeee26583ba8427 0x1b62278c4f10db1) (w 0x3ec28944f789ee 0x143e07d850e8a27 0x1b62288c0fb0a21 0xea436c43a5874a)))) (q (q (q (w 0xee626583b88753 0x1b621d9c3b30db1 0x3ec29343b18762 0x14a607d85288a4f) (w 0x1b62279c4f30db1 0x83436c420f841e 0xb1e07d82c6841b 0x1b622edc4cb0bb5)) (q (w 0x132c22647e58fca 0x1fd63ff86d8889b 0x1b623ffc8530db1 0x132c11948039152) (w 0x201626588988467 0x1b62406c8670db1 0x228c36c4817915a 0x1bd637a86d8903f))) (q (q (w 0x22d2380c0fb0e01 0x1ff436c484981f6 0x20ee41d86d88ffb 0x23ea425c8590db1) (w 0x92c36c48538996 0x216645586d88497 0x1b62433c4cb1135 0x132c47046eb8dd6)) (q (w 0x220626588d490d7 0x1b6244cc93f0db1 0x250c36c489b91b6 0x22a626589329147) (w 0x257a32ec0fb0cb9 0x240436c48ab8996 0x18a631486d8915b 0x1b6245ac9b30db1)))))) (q (q (q (q (q (w 0x265c36c48c99326 0x235626588f8919b 0x1b62382c0fb0e09 0x1d7436c47238e46) (w 0x142e28586d88ebb 0x1b6217cc2f90db1 0x132c1af48db93f6 0x238648b86d886bf)) (q (w 0x1412126c24d0db1 0x247436c45058996 0x17662ec86d891f3 0x1b622d4c0fb0b51) (w 0x1fec36c48fb9426 0x174607d85d08ff7 0x1b62480ca510db1 0x210436c47558eaa))) (q (q (w 0x242e52086d89083 0x1b6248aca5b0db1 0x28bc36c49179302 0x242607d89089233) (w 0x1b6248ec0fb1519 0x3ec4bb41d983b2 0x203e40786d8925b 0x1b623edc0fb0fb5)) (q (w 0x243c36c493395ba 0x24fe50a86d8921f 0x1bea4a1c4cb1595 0x132c44546fb81f6) (w 0x252e26589f29117 0x1b624a7cad50db1 0x3ec2c7442b8856 0x256e57386d88b1f)))) (q (q (q (w 0x1b622d3c5a70db1 0x2ba436c495f95d6 0x1b6407d829a92d7 0x25de2658a0c8537) (w 0x1b622f5c4cb0bd5 0x21dc36c46258c4a 0x1d863b086d890ef 0x41a284c4cb0a11)) (q (w 0x3ec01e410781f6 0x183e07d860e807b 0x1b62007c0fb001d 0x3ec3e849819372) (w 0x10f607d843c8fa3 0x1b62133c2670db1 0x132c3c845438a86 0x1d4e26587528f23))) (q (q (w 0x1b62319c0fb0c65 0x233c36c486d90da 0x25064a086d8919f 0x1b6248dc4cb1235) (w 0x12cc36c4925924a 0x264e4f086d88967 0x1b6243ac8750db1 0x6cc36c48d191a2)) (q (w 0x1dbe3b786d88367 0x1f5227ac4f50db1 0x3ec58447d581f6 0x33607d80cc932f) (w 0x1b624d2ca4b0db1 0x23f436c48c39186 0x3ec45986d891fb 0x26664cc86d89167))))) (q (q (q (q (w 0x1b624aec0fb12b9 0x282c36c42f185e2 0x81610286d89353 0x1b624d9c0fb13b1) (w 0x87c36c40b38166 0x158607d8560843f 0x1b624dbca050db1 0x2b6c36c45258a4a)) (q (w 0x8607d80209373 0x1b621a8c3510db1 0xcac36c49c59432 0xe3e07d838e8657) (w 0x132e07d84cb13ed 0x1bda25dc4bb0db1 0x3ec08446f781f6 0x42641e86d881f7))) (q (q (w 0x1b621aac3550db1 0x78436c479f8f3e 0x13ee27d86d883c3 0x4c236cc2950261) (w 0x964098483d84ae 0x14dc25a850293b3 0x110424745038a72 0xa5c293448f92da)) (q (w 0x99c225884093c3 0x2754111863293e7 0x88e3e1855f03e6 0x265a4fbc2570c31) (w 0x139438049fb83f2 0x1d40bb4a0389c2 0x16c44e08526940b 0xf4408949c189ce)))) (q (q (q (w 0x282e08d866a87a3 0x2012506c2970261 0x2382509c6c905aa 0x285625b8925159a) (w 0x12dc425894d1601 0x12dc1de874c9433 0x28be08d892c9457 0x28ac3ee84fd0971)) (q (w 0x1eac53386de89fb 0x1acc0fc827f0fae 0x250c3e185a30abe 0xd7c1558291089a) (w 0x195a515ca1909fa 0x9fc2d187ab04b2 0xa443e181f90abe 0x286427e835f0556))) (q (q (w 0x13f41af82ab0d66 0xaac15e4a399432 0x286411a84fd06be 0x16dc52a86b89483) (w 0x44c4f380210e8a 0x267408d817902fe 0x8d40cd82751482 0x76c1558291032e)) (q (w 0xf2c1e984e503ae 0x1cc4453888b05a6 0x13f41af8a39096e 0x28bc4ce40219432) (w 0x199a0bcc2350442 0x46c0bf892d0322 0x2b4c0a3899d0016 0xf2c1f381790042)))))))))) (q (q (q (q (q (q (w 0x118439882d307a6 0x28e4250849d0676 0x75c51588a70982 0xd7c14882ab0562) (w 0x12dc50c84fd1116 0x51e3df86148043 0xac449b41798196 0xb3c25b835f0466)) (q (w 0xf640fc863282ff 0x1b6c38081470d66 0x16bc35941478d92 0x279430d87dd0822) (w 0x51c2728021096e 0xd7a0a3c02102fe 0xaac282417f8562 0x5e40c141db8336))) (q (q (w 0xaf430d89b50bb6 0x1e1c580849d06de 0x8d40a3835f03ae 0x12dc0ed81850042) (w 0x8ce25b8484828f 0x138405783d10315 0x13dc29983c9043e 0xac413a84c5129a)) (q (w 0x8d40a382330556 0x61425b81970336 0x3b40c287b0828f 0x2b4c262818b129a) (w 0x66c13a82b1096e 0x51c1198235032e 0x22ca0a3c2350ea2 0x1b2c34086d51522)))) (q (q (q (w 0x24943cf84110d92 0x87e35f86590c86 0x24b44ef87d70c7d 0x1acc10f844d03f2) (w 0x12dc30d87c30abe 0xac454282910042 0x14e210fc1470556 0x2b4c15c86b31016)) (q (w 0x8410f83970c36 0x225c26a421f896e 0x51c10f84b7077a 0x87e0cb8a06828f) (w 0x91e26a8247112d 0x1b541b385f51425 0x25b439986cb0dae 0x12dc470844d1126))) (q (q (w 0x17a41b184270562 0x84123837b139e 0x2272123c4d5096e 0x91c0bf4275914a) (w 0x26a445388b082ff 0x5fe25b82b102fe 0x19aa123c9cd08b5 0x1b64357436781be)) (q (w 0xa54496436f8cfa 0x18443a58a4c877b 0x9542bf85570c6a 0x4c4148848487a3) (w 0x51c25b852307a2 0xf4e32c878d0c86 0xf662e788611109 0x287c119c2ab0465))))) (q (q (q (q (w 0x11341ec850d07a6 0x88429843d38042 0x127625b835f03b6 0x12741e982330d69) (w 0x1a0a119c147046a 0xf421dec821077a 0x4940df87b90a7a 0x183c302827f04b2)) (q (w 0x11340a38523052a 0x1f0c2af85bb03f2 0xef432c878d0c86 0xf4e010817f0466) (w 0x16b224ec4410d09 0x14d41af84e507b2 0x12741e843d9896e 0x75c09887b904b2))) (q (q (w 0xef41e983d90522 0x7e432c86430f1a 0x51c291844d0466 0x87a119c02102fe) (w 0x14d41af84e51142 0x1d441fe435f896e 0x2a141dec7c30b76 0x8d413b81f906be)) (q (w 0x1e34119817f028e 0x24dc29c435f8cb2 0x11d4542844f144a 0x1b2a10fc4b7043e) (w 0x16e416343d395de 0xd7c35943d98a22 0x8d4119821f03b6 0x76e0bf8021096e)))) (q (q (q (w 0x11b436d825907b1 0x87e0a384b70982 0x424259814f0421 0x271421683630896) (w 0x13c458083590bd2 0x8d410f89cf124a 0x5fc01084b70336 0x254a084c27703b6)) (q (w 0x1aca119c535079e 0x87c470835f8556 0x4260ed84b70212 0x87e0a389d90db5) (w 0x16dc1fe82530ea9 0xd7c36586810b4e 0xaac25b85330822 0x424272821f1242))) (q (q (w 0x76c0bf81470042 0xa4411985388213 0x12dc010817f0212 0x61c09187bc8043) (w 0x61453689ea8213 0x136c36b41238066 0x82c27041478d7e 0x14b40a3838d072a)) (q (w 0x1b2c20881230956 0xcc57c86c9084a 0x48e2778185112e 0x27bc3c2830d098d) (w 0x109425584b7033a 0x2a940198427129a 0x13bc0c2861b112e 0x19404c41238246)))))) (q (q (q (q (w 0x67424184c6828f 0x25340198123028e 0x109c0c284ef112e 0x7c005412395a6) (w 0x56c02e8111028f 0xcc0c289b1012e 0x48c169894d09de 0x48e56984270852)) (q (w 0x195a0adc0f507a9 0x1d240ba417f8582 0x180405787fa83b7 0x9d416940af8c52) (w 0x112445c84ab1096 0xe441e3862e843f 0x9d618382d88467 0xb1a099c1330945))) (q (q (w 0x18ac30442ab84b2 0xc1e1f8888685b3 0xdca186c7f31085 0x1e9a1afc07f0e1a) (w 0x19ec335437380fe 0x2b5c1b9800a8723 0x177c4cd43738162 0x40400d86c90cb2)) (q (w 0xdcc058838d0196 0x4341bc41019012 0x57a1e3c005066e 0x14086805d0862) (w 0x57a1eacad3030a 0xf521ecc04d00ae 0xf1c4de83b7079a 0x174505815e878f)))) (q (q (w 0xed41bc43d58326 0xadc1ea8390876b 0x32c4de83b7079a 0xdcc0808ab5078e) (w 0xed21c8c0b10d26 0x1a4c1e383b58196 0xe4419b83730162 0xe3416c41018202)) (q (w 0xf9406586c905aa 0x294a080c10106e7 0x85408243918326 0x2a1e3c1010162) (w 0x2c450d43d58672 0x429878e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206317045658073587751),(1,220453289410566),(7,53174921293816299727917475598088454154),(13,136903090692231),(16,16979959863),(17,14429577351),(19,14430126215),(23,8560226112736668622983),(26,112163676537001),(27,779210706667028619),(30,18136064244224910237581330),(37,94018982731912),(40,114363102224523),(47,2312459644815663473045341129138190),(48,114363102503051),(52,139104932716622),(67,716152614698401870),(68,9335043359741346840601),(78,130300517253179),(86,120960977133715),(87,8338914727845095194738),(89,1058472916428152946),(95,64383048328715367900954771),(98,136904701657254),(99,544757696257681158551681302667),(100,64078972100324597892792456),(102,409860003831472142),(104,113811735502881),(113,118477903405421912725274630),(114,1058470170803519626),(119,1053962173800898758),(125,307043890381960378622180409382),(128,950373333110866071),(131,1441184320109928477),(132,50033080918045),(134,113809252540550),(138,968389382498607239),(145,139103053266977),(152,4026990624),(153,4243160996958571937803),(154,27202970889757340920266758),(163,83022926962826),(165,1751915099662180358),(166,1040455773166624934),(167,981897982156300435),(168,17594266599438),(169,8043618172539877081231),(173,118208171532426),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(188,837752551536787511),(190,11585118260682304167978),(191,94912114339020486635610145),(197,10470228001),(200,716156463458975879),(202,3309620),(212,1062978718636040331),(213,127005875314841),(217,9187537021626939244658),(221,128103306305670),(222,139104932913365),(227,307042076919304344603996602374),(230,129205167038621),(231,1058470170803527819),(232,1058459725644382346),(234,128654337351821),(236,1058472919582482546),(237,26599578134303431016497166),(240,136901345615986),(244,4243016879569526505487),(250,118211393167499),(257,34456525938062699905761286),(258,68312352552513623454531698),(260,102816485367922),(261,99517816004722),(262,100617327632498),(263,102816350888050),(265,819754100241612915),(266,13892771975),(271,1139539913844940914),(272,1116994974383554617),(273,517972786523103285),(276,75264118759690552886296783),(278,815239503753166984),(279,139102986379445),(280,104576326557677776622018591),(281,517967839459205205),(291,57181517660198),(293,136904970133618),(294,1017931727581429874),(295,1040449725517078711),(305,540463294990155800),(307,1121523313090666610),(309,103367400792108542871592982),(314,13208332681419567013961),(322,11585037213481465954335),(324,9335156003616356540603),(333,563012631691485213),(336,1135033560404377661),(337,558479892791328796),(341,1441218405239021600),(345,12765664863547799822362),(346,623988277582909994478114914452),(354,26296239735143762701262866),(355,175925887434784),(357,216059672625224),(364,47834259308566),(369,14462706763836066160646),(376,1040453024588947570),(377,69521278119894782356971552),(380,71032952232058840738758770),(387,4464584999879651811380),(390,76171514154726118462701683),(392,986402131471908998),(393,963870386419859479),(394,12322888959833724805134),(395,87421711728779),(397,27506161805062804009533446),(399,12765556771658379026443),(401,12765628834200420605963),(402,32039633624114613744893962),(405,1035946126091075698),(422,1630361895557537869),(424,136904701567090),(426,9187446934790850691186),(427,111611974221965),(431,954876934013632651),(434,856757880895007686586643243027),(435,391843406298734618),(436,6774550139004043850762386988482574),(437,1504246261309030414),(438,1504245711217672206),(439,7600896313666168094752),(441,14161600663),(448,932357833546244238),(455,4612167953621134778447),(456,8117274542246364086411),(457,1058472919313989746),(459,16980467900),(460,34759827421229969580310534),(461,1139547609620979900),(466,118211795902578),(468,120410819158130),(470,120410953375858),(472,118211661160562),(473,120410684416114),(474,7637861882502268059679),(476,963886882650996851),(477,981901281160478835),(478,1116994974384357408),(483,963886332626845847),(488,7505377955900374533739094030622775),(489,119857236893723),(490,1058459725509836934),(492,8117481711128026448011),(493,3948013107173992423450),(494,1540279456911474758),(495,1540279456911474710),(496,12618117929805699014681),(497,1540278906820018198),(502,118211594018951),(509,1558296054712647754),(510,1441254145809383456),(511,1558296054712582170),(512,1558295504352788506),(514,121510397894811),(523,416),(526,1139531116543705242),(532,7785458331099983962250),(533,995415378846400626),(535,8486213926214093299735),(536,932353984919879819),(537,309521584070549424160954171448),(538,12765628834750780792858),(539,12322888959833657655327),(540,37783396497499936803749944),(541,10551929453568162258958),(542,113260301123606),(547,4206335084793312657414),(548,129208120270962),(550,15436898419),(551,15705333875),(561,9187528014428556943513),(574,1121530463137374361),(578,16980476092),(583,517973337956999210),(585,59930498015284),(589,1058470170803470504),(593,517946396431958042),(595,13208990254245236752422),(604,16711844013),(605,70428452356703584060072050),(606,16980279496),(609,15839592655),(613,981902374229180438),(615,97863179329587),(618,139102986281117),(620,134705409843314),(621,481935743771099215),(622,134155586912370),(623,134155586650226),(624,134154512908402),(625,124258908258418),(629,13651153627726985224245),(631,10604445729),(632,139104933027954),(633,136905641074802),(634,1121525514999603314),(635,139104664330354),(636,139104664068210),(637,76171477279255118063509618),(639,413),(641,1139531665427103925),(642,9335169523759611019379),(643,16980467944),(644,1135041810433212531),(645,9298276030114096889970),(647,1693419988130267224),(648,1693419988130267192),(649,1693419988130136120),(650,66527433523256),(651,16711491737),(653,76470461755878696518049929),(656,86446239720617418101612566),(658,8338896712343852466290),(659,1711436585663037500),(660,1711436585662906428),(661,58830449360938),(663,1040455773166624950),(669,1139539912368390332),(671,936861433173614734),(672,16979959965),(673,1135044011000389746),(674,9150296712869919252510),(675,213856219643910),(676,1058472370632253579),(677,216055242899462),(678,218254266155014),(679,3178548),(680,513442246847520786),(681,222652312666118),(682,224851335921670),(683,3350580),(684,3449143),(685,1058470171944542394),(686,3514655),(687,3547451),(688,1053955568677117978),(690,6789217058629136621718),(691,3547417),(692,1549697656571709014030),(693,3383583),(695,129207784554701),(696,139104932913321),(697,1049465171377447046),(698,3547423),(700,3318049),(701,3219508),(702,3252276),(704,3187043),(705,3186987),(706,905309847033135252),(707,819742001720664094),(709,3252585),(710,1819512527466618890),(711,56628540162062),(712,3547439),(713,3186995),(716,127008760782983),(717,1040449725651321031),(718,120407060603014),(720,23878351220444054044270614),(721,3547447),(722,9298280538115193716918),(724,32989308665882),(725,321),(728,14020088512500852293692),(729,13208332681419566997559),(730,10551929453568162258970),(733,3547457),(734,968390482010407071),(735,3099395317538511470598),(736,3318099),(737,3318109),(738,490950639137423432),(740,1139539913039552719),(744,409871001766641678),(745,3514703),(748,8338874179505261527154),(750,1010262439420710375717817466898),(751,3449175),(752,3514711),(755,3383643),(756,16980582478),(757,69521278363136448215449715),(758,3514715),(760,3431499767861029175324),(761,1824024375511933004),(763,1058466323049701515),(764,8486497689285240144072),(767,1053962173532463302),(768,1017933926738837618),(769,371),(771,1139531664084762781),(772,428),(775,1441184320109936669),(777,3416427),(778,30790016974870),(779,58830449360955),(780,517946396499173398),(781,1933519),(783,9335174026812032729202),(785,68177036410932),(786,76473745587107379573063794),(787,2176968032515577339926),(790,42041298039091981039655947453574930446),(791,63779392733266),(792,517963990832963606),(793,63779392602162),(795,1288072926217846806),(797,335),(800,3449209),(801,3449191),(802,13208386729564038815782),(803,10551947481162623213590),(804,15503843497),(806,563016481593065532),(807,32989308600346),(808,120407194820742),(809,17531416866987303042629638),(810,1053962173599563979),(812,420),(813,16980222140),(814,4243215057748501389391),(815,11585118278274758623263),(816,17044175241230),(818,136351656902713),(821,17594266632214),(828,1116992773615460380),(829,8043618172539943247899),(831,15503851689),(838,86446239810705903323439126),(848,8486186851288941322263),(856,927827290380279867),(861,138550948626493),(862,8043708259925788049435),(871,9187577553474702426318),(885,120410953269362),(886,14430126151),(887,112710680551560),(888,129206509478030),(889,102260688543771),(890,1058473471284658290),(891,409868250168680467),(892,11437526291493953937430),(893,409860003831472150),(894,11621714496409299034126),(895,46184589230132),(896,66528238829624),(897,3481959),(898,517972787932479526),(899,1058466873409683663),(900,118211460325511),(901,463899351538876426),(902,14228791503),(903,503678055741790088286143465109240276279323),(904,26038706231),(905,114363101986887),(906,118207768813703),(907,1121523862779265176),(908,17833685125296119890395142),(909,1040455772025569414),(910,842271545871089778),(911,1035949424760234190),(912,1396182408629731366),(913,9298276030114432434290),(914,118211527385238),(915,128107534688406),(916,1121530462063968462),(917,1040451924674601102),(918,139103993397456),(919,513442246847520791),(921,3481935),(922,3416379),(923,139103993209020),(924,513443896517615634),(925,102814874558598),(926,127007486197961),(927,1139531116141191322),(928,3481903),(929,94902890714779852763906054),(931,127008023109782),(934,139103053766856),(935,3416445),(936,16644489273),(937,9335038907277064642675),(938,139104932528242),(939,6789122481387425939603),(940,120410952876179),(941,139103791874253),(942,1139547610090455154),(943,3416411),(944,139104932921458),(945,2914918868503589281814),(946,16980246733),(947,16711999669),(948,517964540790104090),(949,1053963273782313099),(950,8486484121853924925523),(951,1139531664151781490),(952,1035930179346415677),(953,8633787858466026315806),(954,128658296430691),(955,563016481593032760),(956,119857236664347),(957,118211795402899),(958,1040445876622377142),(959,8486488679886492393677),(960,138553096110173),(961,1040445876622377096),(964,127007553347719),(965,11585118287070851473434),(966,3449203),(967,287236849089221411937397956634),(968,9187460449436949430387),(969,7674750867052342616200),(970,1139531115805253786),(971,265742618007257094),(972,28588510363654),(973,481913750316793862),(974,9298275992726473170974),(976,1360145915297710094),(977,1630414672786972770),(978,311),(979,13893157006),(980,136349642858551),(981,1117021362931564587),(982,114363102445727),(983,1612345298024710199),(985,129207784136843),(986,30239925518358),(987,129207784546474),(988,139103993348266),(989,1612403022720712742),(990,43432857034778),(992,139104597278781),(993,432),(994,139104597401820),(995,104576031409769848825667615),(996,1139531116342493384),(997,995409880751382726),(998,139104060407989),(999,13355929156955451023419),(1000,3948067152569081397327),(1001,13893181575),(1002,50031738830877),(1003,58827899101234),(1004,15839584457),(1005,62266542610603327629811734),(1007,1612416766616289350),(1008,1058466323049865370),(1009,463919145969901590),(1010,986406529451376754),(1011,118207567519858),(1012,118211393175753),(1013,990912328974876819),(1014,120410617782426),(1015,136903493329049),(1016,136904835498156),(1017,138555176853619),(1018,1017933926604423282),(1019,4612231017210795745367),(1020,139104060407869),(1021,120410952876146),(1022,124259646742642),(1023,9298276030116244635762),(1024,129204025663563),(1025,76171477279255118197964914),(1026,981902930495455347),(1027,27506272503542194532073478),(1030,136904701550706),(1031,1099007517198532722),(1032,1292566082363932698),(1033,8634067138824709456076),(1034,1441220603993653277),(1035,1139534964968824946),(1036,1139531115805270173),(1037,56826413324833400894414988),(1038,16711999696),(1039,1058472920455127154),(1041,1040449725517127830),(1042,32039965665507386935296006),(1043,127008761110697),(1044,118211594346675),(1045,1504253408134668358),(1046,1302582),(1047,114363102478471),(1048,932356186828890247),(1049,1504245711217672223),(1050,1035946125889749192),(1051,8486466158589753508040),(1052,16711606441),(1053,124259109585010),(1054,32989040082969),(1055,1121523315976364201),(1056,1121520564311597170),(1058,1040455772629557383),(1059,16712106215),(1060,113652309244507546731610184),(1061,1139540462795399282),(1062,68723436568618),(1063,7933036788388799283335),(1064,12765561280205473407007),(1065,1135044010798981235),(1066,108816532174561988473061446),(1067,11437373169657520209951),(1068,1062978720179503218),(1069,43432857034774),(1070,8117409652433872838689),(1071,127008023134415),(1072,16980582607),(1073,118211795427475),(1074,8634058125577939419334),(1075,1040451375120064627),(1076,26297235985448724523532298),(1077,579422437386274564424498511987),(1078,1139531116543623282),(1079,9335038905074752634913),(1080,186368428949510),(1081,1121525513791840425),(1082,1058466873409724530),(1083,1139547610090717298),(1084,1040449725516931207),(1085,579425459663930110651060027592),(1086,139103993135292),(1087,225331384385924658206408327174),(1088,8117553798412569755763),(1089,1666466567536140370),(1090,9335110971468910543052),(1091,57731206152244),(1092,9335174027361318961352),(1093,1139547059865100403),(1094,1441220604195176480),(1095,16711614581),(1096,990879339733221515),(1098,118211594150041),(1099,139103053611165),(1100,118209782112370),(1101,136901480063090),(1103,127008761372873),(1105,986399381619105906),(1108,981902930159935603),(1109,1139547059932209267),(1110,990912325082046578),(1111,118210789040281),(1112,1139527267380592797),(1114,9187577556224219463794),(1115,11437499272096421175334),(1116,129207784661197),(1117,14429634631),(1118,1630361895557636173),(1119,2957364),(1120,120410953146515),(1121,8670956121169920614514),(1122,127008761258150),(1123,1139540462862295195),(1124,1121520564580032626),(1125,127008022642823),(1126,9335038901779036323954),(1127,9187518997333362139250),(1128,8154429267762761384050),(1129,63475173277808086433841299),(1130,1135044010866090099),(1131,13959536745),(1132,1845914700889494800027447644577810),(1133,1099002568590942322),(1134,15503851721),(1135,1666466566462398514),(1137,121510733349021),(1138,136904768422005),(1139,127008022716551),(1140,118210788843655),(1141,1044962122311057576),(1142,6863008549520195027115),(1143,127008023060630),(1144,15772483789),(1145,12618090908207934595091),(1146,129207784562893),(1147,136904835760332),(1148,1121511768487010418),(1149,986406529921523826),(1150,1017931725836279922),(1151,6287829244992428595538186706436102),(1152,1139547609687883890),(1153,16711999714),(1154,355814609279770649),(1155,8117414156033902870561),(1156,517972787932512298),(1157,8338910223695174844530),(1158,13208990287230585585702),(1159,1017933924591100018),(1160,1116992773749678110),(1161,1139539913509388494),(1162,9335174026812368273522),(1163,1058472919582457970),(1164,990912327095312498),(1165,8080637785666051260531),(1166,9150404802557564420126),(1167,779210707002572936),(1169,1292580927314640918),(1171,986399382491603098),(1172,1058462474557808840),(1173,15435489319),(1174,517946946456313882),(1175,129206509420683),(1176,11806479223651947700256),(1177,1017931725567844466),(1178,13825720335),(1180,562999985160060959),(1181,513441697225924626),(1182,15772278923),(1183,1139528917520367730),(1184,1121520566325100658),(1185,9335169523212405391475),(1186,1058460275534569670),(1187,16711811273),(1188,136903426433228),(1189,569518312461471699435135221875),(1190,1736913),(1191,986406528176250994),(1192,113812741644303),(1194,64987511238522682488291475),(1195,13208805619307515797602),(1196,1049465170840576134),(1197,8634067138824910782578),(1198,463914196288331787),(1199,8523382168583935721586),(1200,12618036865563303231567),(1201,136904701190297),(1202,1414162721406165018),(1203,1121530463137489065),(1204,936862535436583047),(1205,118208171499634),(1206,424),(1207,5903674262249538740366),(1208,1058466322848104590),(1209,8117490733720645378202),(1210,139104932528309),(1211,1135044010798899315),(1212,1288072926284996630),(1213,1695853),(1214,118211392749703),(1215,986399382491603083),(1216,1058473471284396146),(1217,70730204169238078947442826),(1218,1441220608355901472),(1219,1824007878944710662),(1220,200119438647377),(1221,2072781),(1222,139102986346675),(1223,32039412254177976394047494),(1224,120960977551507),(1225,1139547607003398258),(1226,1040448076048335047),(1227,58827831918618),(1228,9187537018878160076914),(1230,1139531116342476954),(1231,118209782145162),(1232,13893181582),(1233,15436529703),(1234,139104932405362),(1235,1630433364417462314),(1236,1139527816330846322),(1237,7600896314770914394139),(1238,85765866643483),(1239,129207784399021),(1240,114358605643809),(1241,58827899101210),(1242,981899631557959818),(1243,139104932823154),(1244,118211795402866),(1245,127004733890631),(1246,995415378779332754),(1247,8634112154473641828406),(1248,7707625170971705306018316785516572),(1249,130304208887976),(1251,990912328102027403),(1252,1058466873409249419),(1253,127008761258153),(1254,359),(1255,16712040679),(1256,12322906976431257542670),(1257,6789108968389319221384),(1258,1414189110893436978),(1259,990912328639144093),(1261,71334740861516985543000203),(1262,1630362445917470779),(1263,1139539913509150906),(1264,1711436585663037499),(1265,1058466322915647630),(1267,136353804386393),(1268,1049465171444646094),(1270,927841589400092687),(1272,136905037045961),(1273,1121524962358108274),(1274,9335151500564874297500),(1275,517946396431818774),(1276,9150404784419448447030),(1277,517972784979566618),(1278,11437499272096421175318),(1279,11437373171306787553299),(1280,1035941176207327271),(1281,7748434218219788238904),(1282,10551893411576601034759),(1283,1121523315976356008),(1284,119860592730187),(1286,68723436617760),(1287,1117019163639873575),(1288,1900751),(1290,1139547609620652146),(1291,11437373169657520111647),(1293,968358042658816138),(1294,118207768879242),(1295,8634112156672665083962),(1296,224308425990216),(1297,85214298890254),(1299,1711436585126035516),(1300,27448549437),(1302,139100906021032),(1304,1058466873409659027),(1305,1058466322915647623),(1306,14698537099),(1307,1751932692720738310),(1309,127008760971369),(1310,136905573703833),(1311,129207314784426),(1313,1751930493697449994),(1314,139103993389225),(1315,1139531116342124698),(1318,921139219441970303187357696050),(1319,139103993299061),(1323,13283268087715086483494),(1324,139104127451336),(1326,122115158916690875658321970),(1327,222653185146895),(1328,950361788171845811),(1330,16980467920),(1332,94904882967645613053100074),(1333,932340241360199822),(1334,139104060121269),(1335,111829881547431942942285874),(1339,1892553),(1341,15054155518791203438630),(1342,13208409245362749341734),(1343,708172432675393188987698151455),(1344,28589382844431),(1345,6752323570481717518472),(1347,16711803049),(1348,118211795673235),(1351,4575283464422002081798),(1353,1504246261309030431),(1354,10551803340134145040398),(1355,16711999672),(1356,9335043388333549133978),(1358,8117490718327281238164),(1359,66196547657538609962229900),(1361,76472675473257231524511897),(1362,13893181609),(1363,7674566196924746129544),(1364,1117005969499996217),(1365,139100905865373),(1366,7859141725703172726934),(1367,111829881506892948957519927),(1369,1824007880823758854),(1372,136904701304985),(1373,13208386729564038815799),(1375,66800715464475091397607563),(1376,9298140900131283918875),(1377,1135035761441079339),(1379,7674750846159473983628),(1380,139102449696968),(1383,569517102945257196904988704902),(1384,116562125734086),(1385,10604478497),(1387,118211393020039),(1392,8486488680436583743688),(1393,7859263322892843270280),(1394,11437526324480443850790),(1400,856730678146176996341057290266),(1401,12765561280206010277919),(1402,87420973473926),(1403,28110587807869520008265734),(1404,7932820613957418115208),(1406,16980467913),(1407,8523382168583599734931),(1409,7674777867757506617480),(1413,1558357077607989274),(1415,12765664862997775466522),(1417,9150638968851158327395),(1422,1121498023584923801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc241c3870e11 0xf1c05881010852 0x127650d84ee8853 0xf1c1f2892f0851) (w 0x51e05881468853 0xf1c1d183e515a1 0x1c340a383768967 0x12cc19b83a307ca)) (q (w 0xf645694147878e 0xe442904337830a 0xf6402383788967 0x7a4359404782be) (w 0x1a94023867b02ee 0x10c2023c4b3030a 0x18242ae8047009e 0x1a4c065800501fe))) (q (q (w 0x20141e483cd0162 0x4041e3814707ca 0xd0c418800a808f 0x201416880b1008e) (w 0x10a41e3814707ca 0xd0c1da8692808f 0xf1c1f2880505a2 0x2c424e8429028e)) (q (w 0x1de4335404f878e 0x2174335811b0722 0x11c027800501fe 0x32c40283cd0792) (w 0x51c1f281010162 0xb4a023c693078e 0xd7c196804d158e 0xdda026c70d00fe)))) (q (q (q (w 0x11c1d2870d07ca 0x7c0864047878e 0xaec00fc0b1008e 0x13e20189bc808f) (w 0x2c41eb82150205 0x21c3d34047808e 0x11c36480f907ca 0x11e00f80b106c6)) (q (w 0x21e1688329076d 0x1a0435981250801 0x2c41ea41018d96 0x40e00f804701d6) (w 0xf6430485ed0201 0xd0c1e682b902f6 0x13c18c838d076e 0x7c02380ed010e))) (q (q (w 0x3ac18881030162 0x11e00f80b1008e 0x11c1b9818106f1 0xeec215401f803e) (w 0x18c55f8162808f 0x144427386dc809f 0x21e47a856e80c7 0xe82069c0d30df1)) (q (w 0xb641df80a710e2 0xec03a82db0fc6 0x215a053c1510cd6 0xda41b540eb8ea2) (w 0x11b423486948203 0x14540cf82d508aa 0x198c12d80d307c2 0x18242f087c30b46))))) (q (q (q (q (w 0x34e28686910a8a 0x40e42f801f0e8d 0xe5a0a3c0df05b1 0x7a6155817b8522) (w 0x236c16983cf10e9 0x856224881f1172 0x156a12dc63b06d9 0x27442c43118892)) (q (w 0x20e444d819c813b 0xd7e1738928865b 0x13121b4c42b136d 0x1404169436b929a) (w 0xde61d182d286e7 0xe8616983a30f91 0x1f921dac3b10015 0xe9c05f43b7866a))) (q (q (w 0xeee4088170817f 0x91450b803b0405 0x15d42d185b50876 0xeee09783ba8407) (w 0x142a07bc0f715fd 0x23bc16943bf8892 0xfa446583b4878f 0xf1c25888590666)) (q (w 0x200a1dac449102e 0x112400483b10a4a 0xf864dc83c687ab 0x2c02c84ad10b1) (w 0xf843db88cb07aa 0x13d40d940598892 0x16422483e10666 0x65c4764059876a)))) (q (q (q (w 0x138c4c0820b035e 0xec447e89330976 0x1edc46580590016 0x151a02cc44907c2) (w 0x1b22038c07700e2 0x25ba0cbc0cb0e8e 0x79c10141af831e 0x37c0a887c300e6)) (q (w 0x1164180850e8367 0x13e4407420388de 0x139426f433389f6 0x20ac2df43b583da) (w 0x17441fd84010076 0xe541f883ef0636 0x10040a585e487ab 0x52e18d83f506da))) (q (q (w 0x10ac216835900c1 0x9417b83928637 0x18ec54940259196 0xd660f28a9485ef) (w 0x16ec2af8a69058d 0xfd6308847087c3 0x1e82214c0df02a1 0x10b64b687411502)) (q (w 0x5fa218c0e907d1 0x384122417f8586 0x3a43f344558aa6 0x1276073875688df) (w 0x1d8a1d8c3b112a9 0x59c56944b185aa 0x11e02389bc8967 0xdd225bc1670fb5)))))) (q (q (q (q (q (w 0x48432744bb8e1a 0x13e61d488ce8983 0x13ee06f89230b69 0x13f64298977080d) (w 0x1aa435b89310dc9 0x7ec122450f8dce 0x149614a89b28a43 0x14b651a8a310015)) (q (w 0x2e2298c3ad0815 0x273432240b983da 0x12b40d481d08a7b 0x133412041a986fe) (w 0xa020e8c2590a26 0x19aa120c27f0082 0x112a11cc5a90472 0x28cc296427f8206))) (q (q (w 0x15162248722899b 0x17622b7c2e70ef9 0xac40b2457f8892 0x24b4352416580ca) (w 0x169e13881188563 0xdf207dc0fb091d 0x96a165c2cb0baa 0x225c281425b85b6)) (q (w 0x86c16342af855e 0x38a12ec1ff04ba 0xac11640e38a96 0x193436d422d81e2) (w 0x193c0e087968a07 0x16b63e1855f0502 0x23aa2d7c9a30f69 0x152c2e345b98892)))) (q (q (q (w 0x2ec0b2819c8b7f 0x32457183e882cb 0x171e4d986d68193 0x23a2e7c4af0c35) (w 0x1c0c880c902ae 0x3e438a802b0306 0x27ec36b40c9830a 0xae415d86a50d66)) (q (w 0x3e401181830236 0x14fc19f4191830a 0x3940c5813b136a 0x60c15c897d0322) (w 0x140c2844d0046 0x8e47380c901f2 0x242013c3a5004d 0x9c1698067129a))) (q (q (w 0x62c474801d05da 0x8c06481850102 0x9e22587fe8047 0xb4c0ce82ed0f25) (w 0x213a064c06700ca 0x64601184ef030a 0x322176c02309dd 0x8b408b81110186)) (q (w 0x64417680f10056 0x3260118ad3030a 0x646011802b09dd 0x2532116c4a10dad) (w 0x64407881110186 0x6140648ad309de 0x4fc20440238046 0x271c00540c9875e))))) (q (q (q (q (w 0x32656980230192 0x16a40b482c30c31 0x1acc349829703f2 0x3cc392809881e3) (w 0x1740c280f10d4a 0x234427788e30066 0x2c0a180c9146a 0x238a078cad30046)) (q (w 0x3c407480bb0b0a 0x32656984ef0192 0xebc09f886f0db9 0x1e5436e40f195a6) (w 0x324078800b0286 0x23a064cad30046 0x30c0c8c2d30066 0x17419b80530662))) (q (q (w 0x3c436e800b084a 0x2b4c2778023030a 0x2a7c0c840f18192 0x61402e80530662) (w 0x2be20c8cad309de 0xad2176c8e30066 0x25541768161044e 0x64400580bb075e)) (q (w 0x2b4c2778023030a 0x324078859d0a46 0x1d62064c02315a6 0x8c00540f181ea) (w 0xc5a0c8c0c901e2 0x32c4fb422781da 0x112a176c66d062e 0x230c20f842312be)))) (q (q (q (w 0x1a941768531015e 0x64411386b30576 0x2bd40c141918192 0x8c0c8818b01da) (w 0x1944064818501e2 0x1f9a064c0230192 0x1a041e98295125a 0x62c07680230016)) (q (w 0x1acc06482bb0d4a 0x17b45138af081e3 0x182435d87810c96 0x129425684b509fe) (w 0x24401982d306c2 0xd6c25085c68323 0xc6c0c8872505a6 0x1a9406484bb125a))) (q (q (w 0x12402b811b0576 0x3c403e818300aa 0xa540c2818b01da 0x26e2024c6b30d02) (w 0x1a0414a8049125a 0xaec0c186a50236 0x1acc07680f100fa 0x2a024c1850316)) (q (w 0x20d202ac15b035e 0x186412683a50892 0x32c076866d04ae 0xb3c15d86a5062e) (w 0x1dec00540578d66 0x8c02b80f182b6 0x21449e805480af 0x15e024802300ae))))))) (q (q (q (q (q (q (w 0x95c30c827f0499 0xc5c06580ed0cda 0x1a94011808500aa 0x12402b86b30576) (w 0x16c01b81d280ab 0xc5c03e805d01da 0xcf407880378272 0x8c0c2805700aa)) (q (w 0x15616880490192 0x5fa02bc139018d 0x31e3e185a30abe 0x8c18b800b12d6) (w 0x12435982bb0d4a 0x5fe30c842a81e3 0x95c0bf83810b79 0x56c0c0866d00ae))) (q (q (w 0x1acc07880cb01da 0x61415d86a500aa 0x1932024c0490192 0xbdc3494055852e) (w 0x12416a86bf06f6 0x13bc45782bc81e3 0x1382078c0f10092 0x3c20adc3a509e6)) (q (w 0x2340af40f1870e 0x43405d8af9016a 0x1004208831906ea 0x1a4c1c6812f15e6) (w 0x61415e80f307d2 0x1acc56980f10046 0x17b402480c90d96 0x23602484ef0c12)))) (q (q (q (w 0x27820bfc04909dd 0x3c4262418189ce 0x192c36e8181094a 0x60635986db09fe) (w 0x12340c8c4a50989 0x221436b8441063a 0x1b2c22681231156 0x1afc36a84170c26)) (q (w 0x3c402480c90302 0xc3c04c4181811a 0x6140d7c3eb05f6 0x11bc005805d01e2) (w 0x2b4c011808d02fe 0x2620e9c0490302 0x89e02e810b8216 0x1b5c16984ad06c1))) (q (q (w 0xe341d28401063a 0x20d430485ed0d96 0x46c0a980910066 0x74c113815f07b2) (w 0x61435f800b00ba 0x12456980f10046 0x60423780c90856 0x672046c08d02fe)) (q (w 0x1fc581803114d6 0x1fe56984ef030a 0x78403f846f0015 0x24627780230856) (w 0x218c08984b91639 0x25220bfc0e90176 0x2c03f80610fde 0x2b4c0118a8702fe))))) (q (q (q (q (w 0x1a92030c18509de 0x32c07982530c32 0x2be44ac894b0a3e 0x17e438f8033100a) (w 0x2b4c011809100c2 0x147a030c18509de 0x1864129879113d2 0x252c06580f30d4a)) (q (w 0x16142f5407f8046 0x3a405d886307d2 0x1fe2778ad300fe 0xfa416980b51539) (w 0x24607480bb10c6 0x2c086805d0129 0x1fc454809102ff 0x1842778ad30046))) (q (q (w 0x3c404681850d66 0x5fa03fc0c90092 0x2520bfcad3030a 0x1741c8815382a6) (w 0x6bc0c282268303 0x2c0bf805d0302 0x8c030807f08de 0x13bc3598ad30192)) (q (w 0x234024818501e2 0x75c26d822c80c3 0x2d40ae822b033a 0xfa40898031071a) (w 0x2ec074818515f2 0x40c35f80c90d96 0xb4c033835d06a6 0x244208806110c6)))) (q (q (q (w 0x2ec07481850b0a 0xac203fc04915a6 0x4bc28188d508c6 0x1acc14b84110d96) (w 0x10ac43388970dba 0x2b4c03080c90206 0x23602486930092 0x3c40c2815302bd)) (q (w 0x1fc005805d0192 0x2340248ad30046 0x3c40c2810a8123 0x8c03f800b00ba) (w 0x2d60248ad30122 0x25204cc0310131 0x2640ce81dd13b6 0x2d41f582eb05a6))) (q (q (w 0x17403080f1030a 0x234011807f0016 0x2b4c04880c30182 0x54c48340618092) (w 0x2c02e808d00c2 0x324011818515a6 0x13bc03f80f10092 0x14c55340498092)) (q (w 0x238c005803311f6 0xeb429887e50862 0x13bc0118185028a 0xec2030c04915a6) (w 0x2c38e813d0176 0x2b4c27780490046 0x6744a6809880ff 0x217415482a50186)))))) (q (q (q (q (q (w 0x16c086842b120e 0x1842778023030a 0x17402481410012 0x57202dcad300fe) (w 0x12a046c0c1054a 0x2340e5819d0062 0x2b4c03f814100ba 0x2460c2804909de)) (q (w 0xb4a05ac031011d 0x10ac061804d05ca 0xaa40b1815d009e 0x16c02980b5033a) (w 0x50402e808d0122 0x1240c2806100fe 0xa3a026cad309de 0x14e15b804f8426))) (q (q (w 0x206c00581410396 0x6140cd80650552 0x2b4c27780490046 0x234029405b809a) (w 0x1bba029c1850092 0x16c0ce84ef0062 0x140a030c18515a6 0x61442e85a70822)) (q (w 0x26203fc4ef0062 0x1fc06182d30616 0xa4415680610dba 0x2402d819d00a6) (w 0x2b4c0a0808d009a 0xd40c2804909de 0x18403f80c305a6 0x14c14882ad0dba)))) (q (q (q (w 0x2340ce8009009a 0x1242778ad30282 0xc4025805b030a 0x6140a0808d033a) (w 0x16c56984ef0092 0x6740188110806b 0x4f407480bb011a 0x8c0c280350016)) (q (w 0x16c56984ef0092 0x67410380be806b 0x2ec2c2803105a6 0x2c57c813d01d2) (w 0x16c01a805d00ce 0x8c0c284ef15a6 0x8e02482b90092 0x63c48f801d07d5))) (q (q (w 0xd60ce80f90102 0x1b1c2c780710a9d 0x7bc098829704f2 0x253404b404983ee) (w 0x1dbc49f8035005a 0x8fc21581ed0092 0x60c09d8023116e 0x68c040818f01f2)) (q (w 0xafc2d6402d8f4a 0x25f4016811b001a 0x2040c780f90306 0x3615d86a50016) (w 0x2c00688e70da9 0x57a006c2b90d66 0x1c9c169806706ba 0x2ac4a6836b098e))))) (q (q (q (q (w 0x4dc0c783e9074e 0x1c5a006c00d01ea 0x23c0dd851f036e 0x3b43328178805b) (w 0x20b400683170576 0xf3402b40358572 0x11a024c18f1122 0x1241e48035075a)) (q (w 0xc5c0768009003e 0x238c2984047801a 0xaec2bf80370caa 0x17404a81390012) (w 0x20d401a818f00fa 0x11c04a838b070e 0x17403e82b9031e 0xaec0c7802d001a))) (q (q (w 0x3b402e807d000a 0x260a006c00d062e 0xb6002878905ea 0xd62a685cb064d) (w 0x19aa01bc0cb0ff5 0x5438240478252 0x10c29540158026 0x7e412240498082)) (q (w 0x1364c381948097 0x20f2029c43f0fbd 0x7b42674057852e 0x16e0d185b3048a) (w 0x244a02ec4250d01 0x7441ef40618892 0x1f632085590bbe 0x12e203fc3a91281)))) (q (q (q (w 0x154c2c44081901a 0x24637986ca811b 0x12a04cc26f0ac9 0x151c305404b81be) (w 0x2d62a582e28157 0x234a05fc4e70f1d 0x83407380c1827e 0x26142a740c38766)) (q (w 0x3a614b89b28193 0x672076ca450339 0x1b72078c4d50f9a 0x3e635280f59262) (w 0x1b72085c0910f79 0x110c3fb862f149e 0x104436b85550bfa 0x2bcc3e3831f01ba))) (q (q (w 0x1b6c1ca83650c8e 0x42c01186c90d66 0x157420b875f08a2 0x43636586090bc2) (w 0xd8c03083db0dad 0x53a09bc0230d92 0x6fc48589170f6e 0xa5c32f864f03da)) (q (w 0x1b741ed86d70892 0x4bc20b8735026e 0x42c01186c90d66 0x42e365810d06c6) (w 0x44c01580b10209 0x209458740b18232 0x1d1c364876901ae 0x17b4065806d00e6)))))))) (q (q (q (q (q (q (q (w 0x4bc30486fb019a 0x42c35f84870d66 0x7f40f98a80820b 0x1f0c066855f050a) (w 0x43608586af0d86 0x46618c838706e9 0x1ac3a386c9161e 0x1bec066875f0196)) (q (w 0x434359812f082e 0x40c3644105820a 0x4de49c86e6821b 0x4e61d28829127d) (w 0x32c26c87c10775 0xb4a09dc3eb07ce 0x4ec17584610eb6 0x4ec44f84bc8277))) (q (q (w 0x70c2158139129a 0x41403086c30d5e 0x297c2cb413b8216 0x35c09ec21b0402) (w 0x1bec06689971366 0x1abc11a813b0d92 0x18436181670d7a 0x1df2030c10b020a)) (q (w 0x22c4364872505d6 0xa4406580df1352 0x2aa41b781310c4e 0x1abc08280610d3e) (w 0x277c29d40618216 0x225c386856e8277 0xe0c09d4141884e 0x219209dca650892)))) (q (q (q (w 0x1494340414f8f96 0x225c0a9c12f0dae 0x21920a7c14f05ce 0x4ec0a9415d8eca) (w 0x54e08280610d66 0xabc26a86490339 0x53c0ae82e702a6 0x414030813b0d66)) (q (w 0xaf2030c061070e 0x24e4363413b82ce 0x53e030810b0d5e 0xce410281d90339) (w 0x1bd20a9c4490012 0x20ec16982e708ee 0x40c0a9800b041a 0x1124413884511ea))) (q (q (w 0x1bdc09e89b282a7 0xdd418c812f132e 0x8d402f806b070e 0x54c359813708a2) (w 0x4ec0828061029e 0x67c03587a080bf 0x1b2a030c46b06ee 0x12ac078405f80be)) (q (w 0x1b5c16089b281e3 0x1acc091809101e2 0x42c35f84b30c92 0xaca082c05f02ce) (w 0x18f42e285e7082a 0x130c23680630872 0x94c132819d095e 0x139c1f883ef0226))))) (q (q (q (q (w 0x2c2a089c0e7090e 0xb5431e83710bce 0x127412984330a26 0x24f400580bb0226) (w 0xe541c38789030a 0x13bc0d580230d92 0x171c36d86dd09ce 0x1acc09786dd052e)) (q (w 0x12cc0b386cb020a 0x44e02f810b0d7e 0x1924091876f0c0d 0x1b7407486d6826f) (w 0x4bc09b815301d3 0x59c25986cb0d66 0x42c02f86bf0226 0x24414b80be8227))) (q (q (w 0x1b2435986db0dba 0x1a9436581050046 0xad205fc05f0226 0xd7c3fe883b0416) (w 0x1c6c07280b30176 0x1e24224893d0016 0x61427780e9070e 0x4bc0898ad3026e)) (q (w 0x42c35f80bf0d66 0x17e02f86cb02ce 0x4bc05fc7bd0d7d 0x153a082c6b30d96) (w 0x37c086410b9486 0x44e0f2864e821b 0xa44205811b02e6 0xb4c3e285390796)))) (q (q (q (w 0x222c25587d90e9a 0x32209bc7c30aea 0x1e403986c7146e 0x193424985268193) (w 0x1b7414b84e7130a 0x192c3e185bb027b 0xa5c089414f89fe 0x1b6c09b814e8227)) (q (w 0x4de243805f0d66 0x37451b825f0a9d 0xa5c42d87bd0262 0x85436e86c902a7) (w 0x1acc09b805f043e 0x13120aec6bf0db6 0x1f20bcc4ab0b92 0x4dc188407d81be))) (q (q (w 0x15fa09bc05f02ba 0x11243fa83a90166 0x1b7414b85b08167 0x21a20aec4110246) (w 0xe3416c83df07de 0x46c09581270816 0x18242f0855d0c6e 0x14440f9830682ff)) (q (w 0x5a416182810eee 0x1934293834f02fe 0x3c436e829709ce 0x18f4325855f02ba) (w 0x11440d584ff0f86 0x1acc27786c900be 0x1afc0118ad30db6 0x1862078c13702ce)))))) (q (q (q (q (q (w 0x5fe352875101be 0x8c35986c901e2 0xac57140f1826e 0x14b4440801f0303) (w 0xcd439e88e30e0e 0x8c0c2805f01e2 0x59c09b8ad309de 0x1b74201809c81e3)) (q (w 0x104420f84251006 0x247c0ce409d95a6 0x166401581ab1506 0xbbc3c1419b8892) (w 0x66c05982d3129a 0x2c01584491172 0x17c04e89c9115a 0x2b4c35984ef030a))) (q (q (w 0x276078813702ce 0x1afc078c9ad0f79 0x24d43d041378d66 0x1f0c2c886b30dae) (w 0x113c0b388c5033e 0x17c09b88e3013a 0x109402a86dc826f 0x4dc35986db15a6)) (q (w 0x15602f81670822 0x6b400580390f31 0x32c06b80dd04a2 0x12dc10b822f131a) (w 0xeac1e586c913ea 0xb4a09bc05f0746 0x204c09b886b113e 0x274227805f1116)))) (q (q (q (w 0x1a0409089b2826f 0x1acc09b86bb0dae 0x67209bc055013a 0x227c435419b855e) (w 0x222c26a819b059e 0x2340d3419b889e 0x1e840958127002e 0x53c3de807910b6)) (q (w 0x1f0c2c8823508a2 0x5e00b8150811b 0x7f40648a37085a 0x2614426864f0a9e) (w 0x1b0c36381c3052e 0x1b6c27f85b7011a 0x1acc22788270336 0x17c04e8055026e))) (q (q (w 0x222c1bc8812811b 0xef2064c44f113e 0xa5c3eb4137811a 0x1ae435586e903f2) (w 0x27427f85b70a1e 0x3e4359414f811a 0x17c06480f9829e 0x23427f85b700aa)) (q (w 0x64c05840c9813a 0xa4409882530cca 0x21ac1e683cb0a6e 0x32407c888b1026) (w 0x23427f85b7026e 0x15404e805f02ce 0x67c51d8062811b 0x66c03c87a10586))))) (q (q (q (q (w 0x13fc31e844f104e 0x1b22064c7c30b22 0x8c35980f982fe 0x1b5c35f80c9026f) (w 0x23435986db15a6 0x27402f816700aa 0x12943fc89b280ab 0xc644ce84910236)) (q (w 0x1d3416989910756 0x2361c3806105ce 0x1b9435c87530f56 0x2c07b87c30b22) (w 0x32651a844f108a 0x1f5c0f982c504c5 0x3243748297111a 0x13fc20b85b70c26))) (q (q (w 0x2c04d80f70d92 0x28d42278235108a 0x27437286b900be 0x4ac00987188193) (w 0x1b2402585b50876 0x19642ae85590a5e 0x1ae406486ab0c12 0x2a009c09d089e)) (q (w 0x12e4228a3501ee 0x16443a981c30119 0x28d4422800b0096 0x10641648848811b) (w 0x170c2f9860d0242 0xd3c0ca857b007a 0x139c4c2864d0a4e 0x26c04686dd052e)))) (q (q (q (w 0x12c36486d70016 0xfdc22888450d66 0x16ec02f8a35089e 0x13fc325863d0f86) (w 0x15400984170c26 0x40c07c4013813a 0x4e02a80130d66 0xeac38688dd05a5)) (q (w 0x2e2025c13f148e 0x19c16987d70756 0x5840af82e70522 0x192c2c8815d00c2) (w 0x113c07384ff0f86 0x2ec36b86b3030a 0x1e24005813f09de 0x4dc5698a35070e))) (q (q (w 0x59c36d805500be 0x12a009c013013a 0x1bb4316404b9116 0xeb4127874d00f2) (w 0xeb44cf882280ab 0x8e40834061946a 0x13fc2db8121052a 0x37c3fd86c8811b)) (q (w 0x22b43b5800a8173 0x3de35889b28193 0x48449a86fd0f15 0x15a207cc1670d02) (w 0xfa423480cb033e 0x24d40e1847705d6 0x1b7407c80c911c6 0x21e436b86bf00aa))))))) (q (q (q (q (q (q (w 0x17c04e8167075a 0x19b202ac6b30026 0x1354044819d0356 0x1b72044c4250ede) (w 0x484340808902a6 0x15436486bf0f7a 0x1acc36d801300be 0x10fc45e85f080ab)) (q (w 0xfc436e850b0a52 0x674380854107de 0x7b40008217043a 0x1e8416082c30fae) (w 0x8d422881ab126a 0x164427f864b0d92 0x105c30980230f86 0x1acc56986d7030e))) (q (q (w 0xfdc0b3805509de 0x1b6c02f8013013a 0xbac47d877c8003 0x6000813a80ab) (w 0x2592064c43f09bd 0x22434081c30242 0xf82044c7c30abe 0x1b7414b81078386)) (q (w 0x1b2411a87c30112 0x27436b805f00c2 0x4c36d80010d66 0x344061800a80c3) (w 0x59c03084ef15a6 0x17c0008a350026 0xe0c3be40018276 0x9f4122401385ce)))) (q (q (q (w 0x5cc51b854e80bf 0x2262b086ca80c3 0x2c3a061c7bd01ed 0x29fa07bc6cb1412) (w 0x1afa0a7c6090aba 0xfa41c686cb0f8e 0x1a3406586090bda 0x244c304855d029e)) (q (w 0x24407b4153889a 0x1b2430485ed029e 0x54c000844d1226 0x130207bc6b30002) (w 0x11344a1414f852a 0x26ac06141538002 0x1acc07881670d86 0x69403040c382a6))) (q (q (w 0x1b5449a82230f42 0x1094409838d0dae 0x18242ae81670186 0x54c35987c30b22) (w 0x30e00080f71116 0xe82078c5ab03d1 0x1bdc0e340f78fd2 0x334008852b091a)) (q (w 0x1234428834f0df6 0x17b403586130232 0x1b5c30480cd082e 0x148c00087750d96) (w 0x46635981530186 0x3de07b83190c2d 0x46c090870f0d01 0xd2431084a882bf))))) (q (q (q (q (w 0x70c4ee8a5f0a56 0x148c07b86c901ae 0x19ac20b86130dae 0x57c304855d02e6) (w 0x196420b878d0c26 0x46444587750dae 0x406181530d66 0x35c1a3898e8187)) (q (w 0x3de00887690462 0xc6416c816f04b5 0x1094523840d071a 0xb6c08d81210d02) (w 0x1acc09e86da8233 0x30c27f85b70c96 0xf0437f413d890e 0x19344c28203117a))) (q (q (w 0x16dc31e86430c26 0x196420b82970c5e 0x1b5436e84e709fe 0x1dd436b86b30db6) (w 0x30e00080c3027a 0x14ac008803f0aa5 0x9ec13c866b02e6 0x65431c8a4d03fa)) (q (w 0x18242ae82930aae 0x53a09ec6590f1a 0x53e304855d06b2 0x16a405081f30079) (w 0xf044e0403d8cd6 0x4bc090827b0c9a 0x5fe5528ac882a7 0x1a020cdc70d06ed)))) (q (q (q (w 0x1c340bf41a7948e 0x1dbc26a86bf033a 0x18242e984370d02 0x37c313417f8daa) (w 0x5fa0d7c7510d4a 0x1b2402e840d0632 0x40d383ad0752 0x1b74090811b0186)) (q (w 0x2b220bfc0910d66 0x205c38680ef05ca 0x7d416940ef8896 0x226456b81390016) (w 0x186a09cc0ef0352 0x15cc26341a78956 0x1d941ba8343000a 0x1ac0d383870bfe))) (q (q (w 0x4e4304855d02e6 0x4061813b017e 0xb944dc82d2800b 0x160bf80048273) (w 0x1b720dbc871073d 0x14c3964005800a 0x25a456441c79226 0x72e26e800b09ee)) (q (w 0x28d41d681150015 0xba40054115921e 0xddc0e583a91592 0x15740b9806b070e) (w 0x5e4225890f0c12 0x436e80bf146a 0x2fe002817f0186 0x1fec36485b50d49)))))) (q (q (q (q (q (w 0x157406580c3000a 0x5fc05f866b0c12 0x4c406b893a800b 0x2fe364866b0b52) (w 0x2440b981130d65 0x44e00286090aba 0x1bdc2008413036d 0x17b4037831d086a)) (q (w 0x18242ae81730022 0x261454041798cd6 0xd20bfc4ff0b6e 0xc541b683450086) (w 0x107c19d8026806b 0x4c2013c6870016 0x3f4013866d04c2 0x1fec3f2853101e6))) (q (q (w 0x9e08d83ad129e 0x182079c17f02a1 0x49c079816f01ba 0x97c304855d0d92) (w 0x48401381310db6 0x30c00082970a46 0x9e00286b30226 0x139443a84110a51)) (q (w 0x7b430084e10896 0xeb439a874f0502 0x15b401b817081e7 0x9c05f829701e6) (w 0x411a86b3052e 0x9e08980050186 0x1abc05fc4b10dd5 0x112c0658319076e)))) (q (q (q (w 0x405787fb0fca 0x46c01380c30226 0x1854052873881e7 0x3cc36480df0262) (w 0x9c110869d0186 0x30c01b866b01e7 0xd9c36440378226 0x9c34e80f3006e)) (q (w 0x230c50e87fa806f 0x2bc046844b0cf2 0x23614b81310d4a 0x199404681af0d91) (w 0x9c01b82970262 0x30c0898001000a 0x9e09c83ea800b 0xd9413580dd07a9))) (q (q (w 0x174c2ae865d05b6 0xde30485ed0bc2 0x236011854901c9 0x151c00a80dd02ed) (w 0x8cc0fe841b0bde 0x1dd453783230fee 0xdc35f808d0dae 0x1e345878319068e)) (q (w 0x19643b4855d0bda 0x1b5422681870c12 0xe5436d86b30002 0x24400280230d92) (w 0xc7412d40378d96 0x71c04b86d700d6 0x1afc16d86590c86 0x13dc3e286d6811b))))) (q (q (q (q (w 0x2341bd894d0fa2 0x13543b7819d0062 0x8c36481850246 0x1afc27786cb15a6) (w 0xffc4008a26811b 0x1f8c1f888068187 0x96c0b6807500de 0x1d601186c90802)) (q (w 0x258416c83f111b1 0x1054209807507f2 0x17b42ae85e106ca 0x8c36482db0c12) (w 0x1d4061808880eb 0x1b7414b864f037e 0x192c0b386cb011a 0x1afc30485ed09fe))) (q (q (w 0x2a94532887a80eb 0x13543b2876f033a 0x2261c380230246 0x10fc29382030b89) (w 0xe3427084e309ca 0x121c32c86430c7a 0x6fc0618413082a 0x192c30485ed0c9e)) (q (w 0xbfc192408d89fe 0x100418c8045106e 0x30c20a8413011a 0x13fc3258023090e) (w 0x6fc1b186090bda 0x197c0f680e90c9e 0xe1c04486dd052e 0x1f0c2af86cb15a6)))) (q (q (q (w 0x59c36a86db00ea 0x2443598001006e 0xbc0054037800a 0x2ec0dc870d05a6) (w 0x7c088811715c6 0x1afc1948031146a 0x2a6408c840d033a 0x61402e886f1546)) (q (w 0x2b4c27780230d92 0xb2a017c11b02ce 0x96c1f883ef068a 0x8c36487e3062a) (w 0x54a03ac6090ba6 0x1dd431784d30406 0x18f4273815d099a 0x1e3432184ff0c96))) (q (q (w 0x1d435f83870cb2 0x5a40b5802f0dba 0x2260b381870daa 0x2363f0844b09b9) (w 0xea400587d305a5 0x232048ca350766 0x13fc325852909ca 0x2442058411052e)) (q (w 0x46c1c3877f0112 0xbc36e80750d7e 0x1b5436d816902d6 0x18da017c023030e) (w 0xac00540758aba 0x26442038ae30286 0x96c18c8881081a 0x61403a80cb02da))))))))) (q (q (q (q (q (q (q (q (w 0xbc56984ef0c12 0xdc0c3805d0d66 0x59c00086d50d7e 0x1d600280230d92) (w 0x204c43781590e6d 0x1ac1c68097011e 0x1b240b3817707c6 0x1bbc2f0855d0046)) (q (w 0x55c0874089830a 0xc6413489b1081a 0xc5412d86a506f6 0x224065816d01be) (w 0x1d43b7819d0062 0x18242e9818509aa 0x1acc0178ad309de 0xb6c01b818700ba))) (q (q (w 0x59c00086d50d7e 0xc600280230d92 0x59203ac1810015 0x39c551810f04d2) (w 0x2c09f80bb0a36 0x2b4c277818501a2 0x268c50b4089946a 0xc404486a50ea2)) (q (w 0x61c36486dd00ba 0x59c01186590ab2 0xc60008005006e 0xf8c03783f10731) (w 0xb6c0bb87e3140a 0x122424f86d680bb 0x1740b6825b0632 0x1934293834f094a)))) (q (q (q (w 0x8c364844d09ce 0x17842ae84ff0c96 0x1760df86d50c12 0x1bc05485550bb9) (w 0x15740bb8a0507c6 0x122c13a406f8bc2 0x17342eb832706fa 0x96c1a280450aaa)) (q (w 0x5b406e80d7062a 0x1b2416d805d00de 0x190c30485d30046 0x193c2d486d50cb2) (w 0x28c40744045852e 0x193406884110016 0x28d414b8523026e 0xbc01880450d7e))) (q (q (w 0x41fb86b30db6 0x3a202ec037000a 0x302037c38713c6 0x20c0bb800b0196) (w 0x1dfc048806f00d6 0x2b4c2778023070e 0x1afc02e8a3502ce 0xa5c2d481ed008a)) (q (w 0x1b6c01780310a46 0x157401b83f70d66 0x600080050c12 0x1640e81bd1299) (w 0x131c256847f06a9 0x49c385402f898a 0x25dc20540318256 0x14241f4403790a6))))) (q (q (q (q (w 0x259c0ce4045908e 0x17613384f1142a 0x1be4468253152d 0xe4c46284f905a5) (w 0xcbc19d800b035a 0x20fc48788410936 0x277c1cb40898892 0x1dc41cd88b0811b)) (q (w 0x7cc018408f8522 0x13c439440318f42 0xb543754091875a 0xc6406580be8183) (w 0x2fe1d6840f0ff6 0x1b3a061c94711c5 0x141a068c3ad09e2 0x32c02240e988ea))) (q (q (w 0x1bc36e40458ece 0x427f85b7000a 0x1dd40af40058d66 0x1acc04687bd0dae) (w 0x3ce32c878d089a 0xf449a803113a9 0x2b8416988b90dae 0x3cc36e87f3052e)) (q (w 0x1acc22686bf02ce 0x1b543e1855f0b22 0x1420b8613020a 0x7cc4ea40318002) (w 0x1ef406e8061006a 0x1b7414b8935087a 0x1acc1fb816701e6 0x1f0c2af85d30aba)))) (q (q (q (w 0xb6c30485e111e6 0xc436a86bf0d92 0x41400284170c26 0x2534471895a800b) (w 0x1b7407c881d14ee 0x1acc04486d700ba 0x1b2408c87bc8063 0xf635f86b30122)) (q (w 0xa0c0e1802f0dad 0x5cc2b6894d0e6a 0x1afc19580bf0236 0x1b7414b8167126a) (w 0x1401886d5007a 0xbe3598001020a 0x35c06e81070069 0x1f0c05387bd0ba6))) (q (q (w 0xbc36482db0c12 0x24d401e86dd052e 0x1acc11a83f702ce 0x1401886d50d7e) (w 0x4ec002c001020a 0xc642686e2805f 0xfa41f583a30b35 0xf6279851c806b)) (q (w 0x17623b89cb0b71 0x22642989770e0d 0xb4a02ec44900b9 0x29e22480b31172) (w 0xe7205fc3870bfd 0x35e26b84d30786 0x5ac0d1805f0b1d 0x17e01186c901be)))))) (q (q (q (q (q (w 0x3ce0f982990fad 0x36c06a85bf05c1 0x7c43cd40f981be 0x544122807303f6) (w 0x23fa07ec6590ab2 0x41601d81a300e6 0x163c02085530b19 0x41e06a80db02de)) (q (w 0x168c0b8810502e9 0x152c2b141058aea 0x1382008c01100f6 0xcec48d407b879e) (w 0x10c2087c0090292 0xebc3f54111875e 0x38402d82d88227 0x16cc4ae89ff088e))) (q (q (w 0x168c24381a305b6 0x45e32c86430f86 0x4663ae8a6110ed 0x15ca090c0230d91) (w 0x112200ec097003a 0x1a4a04bc43f155e 0x253453241278002 0x4de255884b0257)) (q (w 0x4e636a85b30d7d 0x190c22d846d0a0d 0x3c43708a0f0cb2 0x3c6046843f046a) (w 0x69c32c86430271 0x3c4090808d087e 0x1acc50686dc81e3 0x163a09cc0f104b2)))) (q (q (q (w 0x46c13e818300d6 0x90c06580e10b5a 0x1f0c2d181a30e42 0x1b7414b813b84b2) (w 0x61409086b30daa 0x1b6c07881270272 0x4e61da823e81e3 0x147c28e88df13d1)) (q (w 0x26dc068842a8287 0x52611a82bc81a3 0x11b436a81a3048d 0x55e16188b682a7) (w 0x56612981430d91 0x1174319846d11c9 0xfac1f482d5071a 0x1f0c2d182450196))) (q (q (w 0x1b240aec6590c86 0x2e606580b882bf 0x59637181170d8d 0x1acc36a81170d7d) (w 0x151c0e08132822f 0x57436489ff01c2 0x22dc122871104a6 0x168c37186d30346)) (q (w 0x1b52099c1f90f86 0x151c07086c902ba 0x78c2a78245013e 0x94c12a892d0482) (w 0x4cc4468297109a 0x218435981f90ab6 0x168c27f85b7089a 0x4ce07887c30abe))))) (q (q (q (q (w 0x186c45a849506e9 0x25242798387010a 0x52407881a9046a 0x14043f841338266) (w 0x147a0b3c51d0a3e 0x1aca0b4c03d11ee 0x5b6099816b818e 0x14640b8c43f02a5)) (q (w 0x27c416984f3116a 0x9c4137819d095e 0x12fa0bac23502d2 0x13d421f849502a6) (w 0x2145358375033a 0x5d40c58387150e 0x6140b681a9057a 0x4ce07882350266))) (q (q (w 0x54e3f98ae105a5 0x22dc4ff80710e21 0x1b1c37181a304b6 0x6544ff845482db) (w 0x213412a81c103c6 0x16dc0fc816d111a 0x1acc3e185a309fe 0x1b2408780e50632)) (q (w 0x4cc07888b902a6 0x43e0a4844d011a 0x50c55980e10d91 0x94c12a892d032a) (w 0x7e44468297048a 0x1acc36e86cb1346 0x13fc2db8235021e 0x19643c687c30b46)))) (q (q (q (w 0x113404680f10266 0x1acc4d18156821f 0x1f0c2d18235021e 0x10fc06087ae821f) (w 0x8d432c8643015e 0x15c44a866e8183 0xeb406086b50dc6 0x1a0202bc235057a)) (q (w 0x1acc36e829b001a 0x4cc06880570d96 0x8d4078810f057a 0xf4256836a80af) (w 0x594446825302d2 0x4cc27f85b70d66 0x15c364810f01e2 0x2340b8850680af))) (q (q (w 0x45c090405780ae 0x15e099810f00ae 0x13fc2db81e901e9 0x5ac060c6db0d66) (w 0x3c4224808c81e3 0x8441df40f580ae 0x11dc1d988eb0332 0x112405980a71006)) (q (w 0x1c042d18138814f 0x11b44c040b38f86 0x11240598515033e 0x11c427685108167) (w 0x6342bb858b0afa 0xfc427f829b0c7a 0x1acc228812107e6 0x96436e86cb0166))))))) (q (q (q (q (q (q (w 0x3c405380c1013a 0x1b6c07a823500ae 0x29e5368974813b 0x2ce02b80e90139) (w 0x25e3658603012d 0xdc08987b30015 0x1194186802910a6 0x27423a80c50112)) (q (w 0x13f2014c0570166 0x273c04e4037892a 0x2cc04e803700ae 0x2c72014c02900ae) (w 0x1b7201bca9712c6 0x16dc03740898166 0x15c04486b309fe 0x11d4508406f813a))) (q (q (w 0xc3404b86b28113 0x1bc01181210112 0x2cc04e80570052 0xb4c185881c8053) (w 0x22d437a808709e6 0x274014844908ea 0x22da014c23500ae 0x7e43eb81a3057e)) (q (w 0xc60fc81c30062 0x291a02bc88f0a4d 0x2ec1dc406f8772 0x10945238161079a) (w 0x225c23d8760812f 0x13c423e8aab1202 0xe3416b83dc813b 0x7b40f78a03110e)))) (q (q (q (w 0x145409082c113aa 0x90a059c7c30abe 0x1eb2060c0e10342 0x765088387003a) (w 0x1ad415181a315c9 0x3144d188b6818b 0x9640988523046a 0x3160aa87c30b46)) (q (w 0x1b2c025841d00dd 0xd0440c404b8206 0xe402586cb1116 0x46c04f8ab30a8e) (w 0x78c2a781950946 0xa4c4fe88b70342 0x168c0a480c50d66 0x96409882910f86))) (q (q (w 0x16dc12c83fd0052 0x21400e403989fe 0x524006818f003b 0x1be00681488097) (w 0x153c3d089ff00e1 0x1b2436b89a30d7e 0xa411a804b00de 0xa4c3e185a30b22)) (q (w 0x12e12c81310d66 0x26a40258a771161 0xe412c81310522 0x12e03887a08073) (w 0x13fc2db803907f9 0x8dc025403984b2 0x16443eb854f03ee 0x1b6a025c2550f86))))) (q (q (q (q (w 0x4ec36a40398072 0x1acc1608121030a 0x322037c0390292 0x12943eb89dd03da) (w 0x31629b85330522 0x11b425f801314b1 0x139427b85110e1a 0x632009c141018a)) (q (w 0x654059857907e6 0x4843eb81ef0d7e 0xb04059c2590dae 0x18f411a81550026) (w 0x96420b861309fe 0x252009c6d708a2 0xe1c042837506ae 0x262c46686ca810b))) (q (q (w 0x2cc08d812514ee 0xb0422886d71366 0x1acc0638013010a 0x524000802100de) (w 0xe430485e1030a 0xa8a000c6db0052 0x8943aa401383e2 0x11ca01cc75d0232)) (q (w 0x4c11f406f917e 0x4e3e185a30262 0x4c4009829d14f9 0x14342918a1f07a2) (w 0x19643c686430346 0xe401486b50002 0x401482350896 0x2162b88a068027)))) (q (q (q (w 0x1d82048c09106d1 0x2ce23a8085089e 0x401482350026 0x7416683408027) (w 0x63c18b808f1032 0x2acc34986cd001a 0x79c0ca84a300c2 0x32c341829303c6)) (q (w 0x183c09881a30342 0x13fc2db88b713fa 0x4c3e185a30aea 0x902030c0290002) (w 0x3844ff8547057e 0x914388815d0d92 0x1f0c2af85a30346 0x1f5a047c25303f2))) (q (q (w 0x18404786df057e 0x4009802903f2 0xa411a844b0072 0xa411a80b30002) (w 0xe4009c16b0002 0x401482350896 0x11d400987608073 0x1aca000c0010072)) (q (w 0x43e185a30062 0x1cba009c0290dae 0xb1c11f8243053e 0x1f0c2d184ff0b6e) (w 0x66c16a87ba8063 0x129402b40398e1a 0x15e0b4837f098a 0x1b6a030c0010db9)))))) (q (q (q (q (q (w 0x13fc2db80611262 0x1c4411f40618d66 0x257403b80710f2e 0x1b2401c89ff0d8e) (w 0x112c11a80af00fe 0x196432185a30026 0x1ac3e186b30346 0x456186e30b1e)) (q (w 0x18744c440398052 0x27fc3e787d100e2 0x3400e86c90d8e 0x1b4c3ea8689031e) (w 0x1b8c0d1858f0072 0x1f0c2d186e71586 0xa400084170c26 0x3603081490d66))) (q (q (w 0x1afa00ec70d0451 0x15a01cc6d70096 0x2234129864b052e 0x223401c84ff0b6e) (w 0x4c030800d052e 0x1acc01484ff0b6e 0x90c0388010801b 0x7dc2a7805f0076)) (q (w 0x68c2c789b30586 0x1b5414b884d02fa 0x1f0c2af85a30dba 0x436b86b30386) (w 0x72006c00d0052 0x28a41fa401180fe 0x12406087428027 0x155c2fe8039888a)))) (q (q (q (w 0x1b7414b817d1366 0x96435981c3018e 0x157c2d1800d08a2 0x1b5c09080010f86) (w 0xe201dc0610052 0x153c16189b30b02 0x1eac14b817d018e 0x1b5c01d86b90dd2)) (q (w 0x157c2d1800d08a2 0x48401480010f86 0x12944e7403980c2 0x105c30986b313ba) (w 0x8d42d2843f0dae 0xe400680290002 0xb4a006c6a50003 0x49a014c7f31512))) (q (q (w 0x20b2006c00d0576 0x251416940398002 0x2ab40198acf0e1a 0x2c07389d30176) (w 0x8c0c2801b0a92 0xce277826d15a6 0x2a01dc4410279 0x24f437886c90052)) (q (w 0x3343af806b01ee 0x2b0436986fb082e 0x121c15e801b06c6 0x3422688610ab6) (w 0x12bc0b382d28053 0x284430d847f095a 0xa5c006813104a6 0x32014c6b30052))))) (q (q (q (q (w 0x26ca025c36300d2 0x1e8c41b403b8076 0x186c460847f094a 0x287c00583871422) (w 0x28d415e801b0d6e 0xa400684170c26 0x94405b840a80af 0x6c4061813f015a)) (q (w 0x94c1c38a870d0a 0x1b9c005888d029e 0x16dc51a82bd0036 0x123a02fc00d09fe) (w 0x28da030c1c30322 0x153c4d98a5f002e 0x3cc14b8195085a 0x2c04d80610dc6))) (q (q (w 0x6c02b805f070e 0x12c014800d057a 0xec3714017946a 0xee006850d1582) (w 0xec179897b091d 0x5c35986d70386 0x3200bc04b0052 0xcb200bc0170112)) (q (w 0x5c00682bd0b9e 0x112c08a80108053 0xe9412483e88023 0x13cc2b9851d02b6) (w 0x12040ce84b9017e 0x444f9801b1422 0xa400b800d057a 0x46349800d0112)))) (q (q (q (w 0x129418c89f1106d 0x67200bc48f1212 0xf44f9801b8972 0xcc36b81c3002e) (w 0x13bc13680230daa 0x9b454b8a87070e 0x3415e84ef0d66 0x1a2a006c0390022)) (q (w 0x460068001005e 0x4400680050d25 0x277446b8458800b 0x4635986d70882) (w 0x49c07287f312fd 0xc140a54017811a 0x19743b480dd078a 0x1b2c097839504d6))) (q (q (w 0x23cc1bd8011002e 0x10dc16d83150632 0x2b4c35981890daa 0x17842e9844d0a1a) (w 0x105c30986090bda 0x49c090896d0e06 0x3400286bf00f2 0x2ae427740118d26)) (q (w 0x4400080050d4a 0x14c4784011824e 0x5e1c488731332 0x2544bf802b0115) (w 0x1b5c18e86cb0dde 0x1c0c21b8319002e 0x1b5416d896d0e66 0xb3400686bf0242)))))))) (q (q (q (q (q (w 0x9b40b4838900ce 0x1a940c28ad309de 0x49c00280110002 0x2040d5819c801b) (w 0x34349401784ce 0x1a9400884ef002e 0x60008127000a 0x1312002c25f0c45)) (q (w 0xe4000400d895a 0x2008c2770003 0xa9c00040178412 0xae15280008053) (w 0x2017c71d0001 0xa3c0004033828a 0xee15680008073 0x7fa01ec0110391))) (q (q (w 0xadc000404b8022 0x15e15c800080a7 0x202fc28d0001 0x83c0004061850e) (w 0x1a6154800080cf 0x203bc28b0001 0x231c00040819146 0x23646480008117)) (q (w 0x2047c9d70001 0x23e400040958bee 0x2be48c8000815b 0x4d2059c0110545) (w 0x73400040b78022 0x2fe39d80008177 0x2060c1cf0001 0x28b400040c38512)))) (q (q (q (w 0x31e0088550818b 0x2064c9af0001 0x4432940cd91fa 0x38600881b281bb) (w 0x2027c04f0001 0x4412e40019036 0x39e008810681cb 0x412074c0110e71)) (q (w 0x4401840f18022 0x28c4df84d68023 0x1342018c0d50142 0x2864df86ad13f2) (w 0x2152051cb130dc1 0x3ce52180f90c16 0x19da07ac44112ad 0x1a642c3869b102a))) (q (q (w 0x1a941ca814681ef 0x1a9207cc6c90d96 0x10bc30a40eb81d6 0x41632c8559047e) (w 0x39e0a880e702e5 0xa44083c1ed0071 0x7c412a823e821f 0x13bc01d80968227)) (q (w 0x456011818515a6 0x1ee425580610a09 0x7ec52f4061889a 0x45e37281950e42) (w 0x45c08cc0fb0e09 0x19642ac81130b1e 0xc406d879a822f 0x15740a880e7024b))))) (q (q (q (q (w 0x1564089878d0c12 0x45c093c1e50cb2 0x1e6c52f81ea822f 0x90c0fd819501b6) (w 0x1b8436f82590e42 0x148c4958113022e 0x19642ac896d0e82 0xa4400282c6825f)) (q (w 0x14ac25283490a0a 0x13fc2db8523091e 0x165407284d2800b 0x1e6c00180e309d2) (w 0x1a7c018801905b6 0x16dc0f28a1102a2 0x71432c878d09fe 0x116c236845f0d52))) (q (q (w 0x25b438189bf03c6 0x1aac35480050d4e 0xe09786a7137e 0x8fc14881bf020d) (w 0x24743b981a3000a 0x1a2c34c86970b0e 0x19642ac80030d2a 0x2bf4444400380c2)) (q (w 0x218404384ab1226 0x67454386c2800b 0x68c2c780790232 0x19ba030c1a3024e) (w 0x1b0448280878a2e 0x184071c19d150e 0x2a3a030c5230042 0x123c29581a50692)))) (q (q (q (w 0x3964b6874103d6 0x1c1452b82df0155 0x27c02480e503c6 0x17a43de885b00f2) (w 0x18435389bf0d52 0x25b4381850d0a46 0x113400180050d26 0x90c036810a8007)) (q (w 0x1ba412c80e70226 0x19642ac86090aba 0x157407340058346 0x3540bf40618c12) (w 0x121c03082590486 0x2ae32c85590346 0x44c2a78a430485 0x1e432c85591552))) (q (w 0x2ac00240e580da 0x1e62002c4870006 0x1b441ba83190dee 0x1b140898971070e) (w 0x1cc03c806d000a 0x121c0d1806100d6 0x2c6590ab2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6936696433977102327948),(1,626467179828455837911460241440),(2,2765612308261699674776452982667816175969501215),(6,15772287181),(7,53174921293816299727917475598088454154),(8,4612199459574925017120),(9,563007684627464253),(10,517972787932028935),(11,12148170866),(13,136903426212008),(14,9187514497032538194127),(15,14161666199),(16,16979959863),(17,1761313),(18,1058472920454586482),(19,968387733029568626),(20,16980091061),(21,12685058205),(22,8634116677870652866695),(23,98415552807026),(24,916146359717950851494646571027),(25,14698127515),(26,1040451924875903126),(27,136904701214873),(28,103366039781530),(29,16980091037),(30,163834346430474),(34,9298280536464851623959),(35,409845160357314579),(36,58830448975883),(37,1378131176279400466),(38,409856155473633286),(39,56826228947471803238989939),(40,114363102224523),(41,183),(42,8523382168583197343858),(43,159),(44,1058472920454709362),(45,886458763679773548575596142614),(46,1058472919515447410),(47,1466523),(48,3911173644626761605134),(49,13873086517063852032056),(51,12013690994),(52,12684992669),(55,65977744687156),(56,213860313350159),(58,64383085141138172070215818),(59,12684976283),(61,995412629731557490),(62,127243907144467899847467039),(63,1121520566727778418),(64,120410080436338),(66,1139547610426392758),(67,1121522762394681368),(68,16711999695),(69,139104060407963),(70,136904365744242),(71,120960977617053),(72,1139547609352487026),(74,129207314825355),(75,5131991912145547659635698408038515),(76,9187293788211378331798),(78,9335174024608378724466),(80,7505115550092952816780514607906870),(81,9150639029324633497699),(83,139104932954293),(86,136903292002418),(87,120960977100914),(88,529902114440348991574622019732),(89,68173814988828),(90,30830486416546749686562822),(91,3320540048901900681222),(92,986350994248163351),(93,15772000413),(95,10537361542),(96,129207784521867),(97,1139545410597699773),(98,16980091048),(99,62675652861970),(100,15772434605),(102,124259243548786),(104,9335174024062515658866),(105,7895918115859816964126),(107,916177787546131378791088799762),(110,1992482575180009390086),(112,513458189967294495),(113,616563659440349759827440042015),(114,614080525880391556779007533071),(116,62676256841746),(117,11438098318468906893343),(118,1139539913844621484),(119,76473192202799566863065202),(120,130870426294833414276374550),(121,59485386955572693166281499572210688010),(122,108206535633367170219335783),(123,792357796619683900137452863518),(124,8043744286520898011167),(125,37480943641132247355310118),(126,284758549830647678342118236182),(128,826971452515142071626267508750),(129,15503909071),(130,8486213926214160539698),(132,50033080918045),(133,247726568888262666),(134,1040445317067300887),(135,93468823625779),(136,120410952900755),(137,1396179110094872614),(138,9335038876487181557793),(139,337598992569852521040077745948216694931487),(140,4575310503067901050918),(144,704545),(145,139103053266977),(146,503656787627270488489826096162393540517911),(149,16980467924),(152,4026990624),(155,139103993290866),(166,1040455773166624934),(168,17594266599438),(172,916150893189882492748799877170),(175,616549754395036704839307771942),(185,1288047087694594062),(188,2535583483127539239161829783756826),(189,16980467773),(191,4612230971576566300687),(202,3309620),(203,127007485247511),(205,116562125701262),(211,16980467919),(221,128103306305670),(229,5132009242097909916771000570167410),(234,128654337351821),(237,26599578134303431016497166),(240,136901345615986),(257,113652235457531251960594505),(293,136904970133618),(336,1135033560404377661),(341,1441218405239021600),(355,175925887434784),(364,47834259308566),(376,1040453024588947570),(380,71032952232058840738758770),(390,76171514154726118462701683),(393,963870386419859479),(405,1035946126091075698),(409,9150643533480057020530),(422,1630361895557537869),(424,136904701567090),(434,856757880895007686586643243027),(438,1504245711217672206),(441,1121531011081502901),(455,4612167953621134778447),(457,1058472919313989746),(459,16980467900),(470,120410953375858),(473,120410684416114),(479,76171477279255116050219122),(483,1040449725651320982),(493,3948013107173992423450),(495,1540279456911474710),(497,1540278906820018198),(502,118211594018951),(509,1558296054712647754),(512,1558295504352788506),(514,121510397894811),(523,416),(532,391843406298734606),(533,995415378846400626),(541,10551929453568162258958),(548,129208120270962),(550,15436898419),(551,15705333875),(577,14430101639),(578,16980476092),(595,13208990254245236752422),(604,16711844013),(613,981902374229180438),(624,134154512908402),(625,124258908258418),(629,13651153627726985224245),(631,10604445729),(632,139104933027954),(635,139104664330354),(637,26297162157928485549760538),(639,413),(644,1135041810433212531),(645,9298276030114096889970),(648,1693419988130267192),(649,1693419988130136120),(651,16711491737),(656,11437499269896189689875),(659,1711436585663037500),(661,58830449360938),(663,1040455773166624950),(670,517972787999858726),(673,1135044011000389746),(674,76171477279255116385763442),(675,213856219643910),(679,3178548),(681,222652312666118),(682,224851335921670),(684,3449143),(686,3514655),(691,3547417),(693,3383583),(698,3547423),(704,3187043),(705,3186987),(707,819742001720664094),(711,56628540162062),(712,3547439),(713,3186995),(720,23878351220444054044270614),(721,3547447),(722,9298280538115193716918),(727,1035927973544738838),(730,10551929453568162258970),(733,3547457),(736,3318099),(743,15772278957),(745,3514703),(751,3449175),(752,3514711),(756,16980582478),(758,3514715),(768,1017933926738837618),(772,428),(777,3416427),(778,30790016974870),(781,1933519),(783,9335174026812032729202),(786,76473745587107379573063794),(792,517963990832963606),(793,63779392602162),(795,1288072926217846806),(801,3449191),(806,563016481593065532),(812,420),(813,16980222140),(816,17044175241230),(818,136351656902713),(821,17594266632214),(828,1116992773615460380),(831,15503851689),(848,8486186851288941322263),(890,1058473471284658290),(891,409868250168680467),(897,3481959),(898,517972787932479526),(901,463899351538876426),(902,14228791503),(905,114363101986887),(909,1040455772025569414),(912,1396182408629731366),(917,1040451924674601102),(921,3481935),(926,127007486197961),(927,1139531116141191322),(928,3481903),(934,139103053766856),(936,16644489273),(938,139104932528242),(943,3416411),(950,8486484121853924925523),(951,1139531664151781490),(953,8633787858466026315806),(955,563016481593032760),(964,127007553347719),(966,3449203),(972,28588510363654),(973,481913750316793862),(974,9298275992726473170974),(978,311),(979,13893157006),(980,136349642858551),(983,1612345298024710199),(985,129207784136843),(987,129207784546474),(988,139103993348266),(990,43432857034778),(993,432),(994,139104597401820),(1004,15839584457),(1008,1058466323049865370),(1014,120410617782426),(1017,138555176853619),(1018,1017933926604423282),(1021,120410952876146),(1023,9298276030116244635762),(1034,1441220603993653277),(1035,1139534964968824946),(1047,114363102478471),(1049,1504245711217672223),(1053,124259109585010),(1054,32989040082969),(1059,16712106215),(1069,43432857034774),(1072,16980582607),(1076,26297235985448724523532298),(1078,1139531116543623282),(1086,139103993135292),(1087,225331384385924658206408327174),(1089,1666466567536140370),(1103,127008761372873),(1116,129207784661197),(1117,14429634631),(1126,9335038901779036323954),(1134,15503851721),(1137,121510733349021),(1145,12618090908207934595091),(1146,129207784562893),(1152,1139547609687883890),(1153,16711999714),(1157,8338910223695174844530),(1158,13208990287230585585702),(1160,1116992773749678110),(1162,9335174026812368273522),(1171,986399382491603098),(1178,13825720335),(1190,1736913),(1192,113812741644303),(1199,8523382168583935721586),(1206,424),(1208,1058466322848104590),(1209,8117490733720645378202),(1212,1288072926284996630),(1216,1058473471284396146),(1218,1441220608355901472),(1219,1824007878944710662),(1225,1139547607003398258),(1226,1040448076048335047),(1230,1139531116342476954),(1232,13893181582),(1233,15436529703),(1234,139104932405362),(1235,1630433364417462314),(1236,1139527816330846322),(1243,139104932823154),(1245,127004733890631),(1247,8634112154473641828406),(1248,7707625170971705306018316785516572),(1249,130304208887976),(1256,12322906976431257542670),(1265,1058466322915647630),(1267,136353804386393),(1270,927841589400092687),(1276,9150404784419448447030),(1280,1035941176207327271),(1284,119860592730187),(1288,1900751),(1291,11437373169657520111647),(1294,118207768879242),(1296,224308425990216),(1297,85214298890254),(1306,14698537099),(1310,136905573703833),(1311,129207314784426),(1313,1751930493697449994),(1326,122115158916690875658321970),(1327,222653185146895),(1341,15054155518791203438630),(1342,13208409245362749341734),(1344,28589382844431),(1347,16711803049),(1364,1117005969499996217),(1373,13208386729564038815799),(1385,10604478497),(1394,11437526324480443850790),(1403,28110587807869520008265734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1444055c3090025 0x139c12c82ab0eee 0x18f400286e10dc6 0x1600184ff0b6e) (w 0xaac28880ab0a25 0x2ae12c85b70c7a 0x163c50880710d1d 0x7b40fd8039037e)) (q (w 0x144439080e788da 0xa7c31e85590a9e 0x4c427f86590522 0x1a6434d85870346) (w 0xc00286950f3a 0x20cc3f08aa8800b 0x261c02185110d46 0x694385845308ae))) (q (q (w 0x10401e41078d56 0x134c1c6810703d6 0x160c2c9804b0c66 0x5cc04f81950a9e) (w 0x174c2ae848702a2 0x1d0427f863d0c12 0xf632c878d12da 0x1a8c1ba83190ded)) (q (w 0x27b40bf8971070e 0x16dc4c2803d00d6 0x1ab435589f909fe 0xc00286a70d16) (w 0x71408580fc800b 0x2b94373870501f6 0xf632c85590346 0x5442c7812500c1)))) (q (q (q (w 0x15640d18ae50f1a 0x155453d40418cb2 0x163c01880db038a 0x68c32c878d02a2) (w 0x5fa025c96d0e06 0x10432c878d0062 0x27e1c387128083 0xf412c80410485)) (q (w 0xf60d186590ab2 0x1ac03c87a70d89 0x1b943d7804b05aa 0x25b4381803d0146) (w 0x10627380aa807b 0x13fc01e86e10dc6 0x5401f87988147 0x90a00ac58f0a56))) (q (q (w 0x543cd80191222 0x1ebc2698ae503f6 0x1a6434b87730346 0x1c0c05186950f3a) (w 0x19643c6855912da 0x149c1a78af6807f 0x2a406e821b0c9a 0x69400c87048147)) (q (w 0x5440b980490146 0x134c32586090aba 0x1c0c10186590f1a 0x28e27f863d12da) (w 0xc002803f0d49 0x94c06f815e800b 0x15640d1823f048a 0xb5448640a98cb2))))) (q (q (q (q (w 0x1b241f483eb0a12 0x3760d180cb01be 0x3f64b68703094d 0x182083c06b0f4d) (w 0x7c40fd84871502 0x33c04340a98152 0x2a1c360408782a2 0x2a4071412580f2)) (q (w 0x1a4c22680050192 0x184220804a8153 0x94c04f80fc8097 0x25b438180dd0486) (w 0x1ac0d186590ab2 0x8643cd8014813f 0x19ac1218245014a 0x2aec382830301e6))) (q (q (w 0x1b404f86c30882 0x68c025807300f2 0x15644b687030a1a 0x238c36640158cb2) (w 0x64c032898702c6 0xa4414f82a1032a 0x142428e82530262 0x1b2433787f307d2)) (q (w 0x67406580db019e 0x21c0a8843b02e6 0x5437186090aba 0xbf4088834280cb) (w 0x24c00380090376 0x7744e181df009e 0xddc26384c505a2 0x26841c384b906ea)))) (q (q (q (w 0x1e409286c1033a 0x1a4c00a806500d6 0xe00280030152 0x6418185551441) (w 0x3d2002c7050a7a 0x1ac4f68009870e 0xe00186a4809f 0x19642ac82c30485)) (q (w 0x1a940d1812101be 0xe36a800300cb 0x1a4a032c0650da9 0x1fcc1b940038006) (w 0x8f44c380d6810f 0x54421d817301aa 0x15742e081a103ce 0x24e32c878d0c12))) (q (q (w 0x1b452f8a430a41 0x1d042ac809303d6 0x1604221896d0cb2 0xc10b81950a9e) (w 0x28f2049c695090e 0x7940a84087810e 0x1edc043866f019e 0xc2268093037e)) (q (w 0x12ac05340938d2a 0x2aa049c0030126 0x1b8c04fc4e709fe 0xe5a049c0930dc2) (w 0xc04980a78052 0x2a606a85208127 0x184039806d0f32 0x68c2438003042e)))))) (q (q (q (q (q (w 0x2ae04986590ab2 0x95c41e810f0209 0x11343db80870cc6 0xe1c24c8374810f) (w 0x3640ac40d78c36 0x1c40fd8245047e 0x163c03580d70d1e 0x85c2a78087037e)) (q (w 0x1e342ac81a30006 0x1c605580930cb2 0xac28880e70a9d 0x244407b879d0e42) (w 0x85c05580710d32 0x18f42db81a30006 0x24c32c855909fe 0x1c63528003014e))) (q (q (w 0x47c34181930131 0x32c0678a430cde 0x18242ae815102e6 0x79c0548a5e810f) (w 0x6542a780870127 0x15640018217007e 0x26603886950cb2 0x1b8408f80b30555)) (q (w 0x5440b980871486 0x148c0ca854f0126 0xc10b86950132 0x13fc2db86090aba) (w 0x12a043c6590ab2 0x156410b80a91502 0x29f2049c1a30cb2 0xfc28680930ee6)))) (q (q (q (w 0x25b43818003042e 0xfe04381a300e2 0x1a4c02580790bd1 0x45c349404b8a1a) (w 0x68c01f85230096 0x13a01fc071010e 0x12e354896d0e06 0x85c286870b0009)) (q (w 0x2844fc80a2800b 0xc402480050d56 0x1ab4025815102e6 0x19643c686090aba) (w 0x1aa44df868b0d4e 0x1c2c00c845e800b 0x5cc01880490aa6 0x1c0c304855d02a2))) (q (q (w 0xc632c878d12da 0x79c0f280fb08bd 0x1429181950062 0x1a9c34589bf0d52) (w 0x1c44b68703007e 0x1a4c0328003042e 0x13ea002ca230007 0x26c54040318eda)) (q (w 0xc436484830016 0xe1c4f1837705aa 0x1ecc10b800500d6 0x46c3de86c1089a) (w 0x27c37040058006 0x140ce8a23024a 0xc22680c90dc6 0x68c089810a800b))))) (q (q (q (q (w 0x1564243806100da 0x46c002866b0cb2 0xf8a002c6930006 0x14352403180b6) (w 0x1ee403b8396800b 0x160028003089a 0xf428680930029 0x5634980050daa)) (q (w 0x68c29185e9022d 0xf608d87bd0daa 0x90c0fd80190aa5 0x65403782590e42) (w 0x7143e185a30226 0x190c55d83030232 0x1a5c0d187050cb2 0x54291803d0d2a))) (q (q (w 0x2200ac0050006 0x1aa435386590c86 0x1ef40b9869f00d6 0x1f0c2ba80150d16) (w 0x1600180050236 0x260f381130329 0x563e185a314be 0x64c0a680970da1)) (q (w 0x67c12c87a90076 0x47405486150cf2 0x5bc00a80a50252 0x2143e185a30236) (w 0x16d40cb4015889e 0x663e185750cd6 0x79c0724015802a 0xfe0f38242807b)))) (q (q (q (w 0x1404280150079 0x85c0ce4015889e 0x129424880430f32 0xb1c23c8291090a) (w 0x67c11d81e308ce 0x44c3cd40438042 0x16dc227804303d6 0x105c30985a309fe)) (q (w 0x5cc2c880db01aa 0x1b5c0a887c30aea 0x1a943498005002a 0x10e0bd82c6802b) (w 0x1f6443e802901d9 0x542558021000a 0xa621486c8802b 0x1a92025c5a3007d))) (q (q (w 0x110c2754015802a 0x13e4c385fb032a 0x116014804502a1 0xe340f5823d09ad) (w 0x28fc3f6843f037e 0x1e343e185911172 0x16e06580350cb2 0xaac05981f114b9)) (q (w 0x1b4c3748109130e 0x10402786d080cb 0x13c03286c6809f 0x1e340b9811b00b6) (w 0x196406d855d0b76 0x54430487c309fe 0x114014848708a2 0xda014c015000a))))))) (q (q (q (q (q (q (w 0xa434940378176 0x11604f86988053 0x2052014c9350051 0x25ca027c54f04aa) (w 0xa44343819311c6 0x1f0c2dd8131102a 0x8ec3cd81ea80b7 0x16c01a406584aa)) (q (w 0xa7c0ca89870da2 0x1b9433980650262 0x36c06780d50196 0x18242ae81730236) (w 0x1043e1859102a2 0x169436e84ff08a2 0x157421d86c9113e 0x169401e844f0c12))) (q (q (w 0xa42278015000a 0x11442d28044806b 0x1a6c014844f000a 0x542014c035002a) (w 0x40c0144035821a 0x11c05a403d800a 0x132c07c86cb0602 0x240c44188468083)) (q (w 0xd40144045872a 0x151c0274035800a 0xf8c1ca86d3016e 0xf416a86c911e6) (w 0x46c0b7810712e2 0x1f0c00c85e10b76 0x1400a80290c12 0xd4039806d00d6)))) (q (q (q (w 0x2c1c38788802b 0x26c2a980088033 0x1f0c2d18a350032 0x37c0a8807300da) (w 0x26227852f0d92 0x1b2406f83630081 0x544004807300da 0x14bc36480df08a2)) (q (w 0x140148015089e 0x132002c6a50d26 0xce40604009930a 0x160298004802b) (w 0x1408a803315a5 0xc3401b844e8053 0xfc400989c0806b 0x1d4403e806307de))) (q (q (w 0x13bc36e80350db6 0x61c228802315a6 0x18f432581210d4a 0xfdc01484ff0cb2) (w 0xd2c1fd4013800a 0xb74434887f0202 0xa41f786da8053 0x4a409682d9008a)) (q (w 0x18c42e985ed0f1a 0x182432c8661072a 0x1afc03c80130d96 0x1409086a501be) (w 0x37c49a86608027 0x46c00281210d4a 0x4e02980130006 0xa6019873d124d))))) (q (q (q (q (w 0x23c1d5801f00e9 0x28d40c288e305a6 0x1c6a00fc4ef15a6 0xe143c48053089e) (w 0xcd4194801f05ce 0x1456980130052 0x19844a88400806b 0xb201bc6090bda)) (q (w 0xb5401b402d8106 0x237400f403d85b2 0x68405a401f8652 0xdc50b812d0252) (w 0x168c16a830104b2 0x8c3e180f90c62 0x37c1ca86db06c6 0x22422881210d4a))) (q (q (w 0x1401a86cb0026 0xe5401e403580a6 0x37c08d80330d96 0x4c09086a50006) (w 0x14c002803515a6 0xb6c01840038d26 0xe02b8002800b 0x2b424b84050071)) (q (w 0x3141398535002e 0x13c43aa89a5136e 0x14c48a80d10c3e 0x33407f40138006) (w 0x4aa018c44900b2 0x4dc21587c509ee 0x9401840338006 0x15ac2db80428063)))) (q (q (q (w 0xc4c34986bf12f2 0x4c33284ef0066 0x95c34f401380a6 0xc12540338cd2) (w 0x67423c82f8806b 0x3243ff8333059e 0x3c33440378892 0x1e42dd85750ace)) (q (w 0xf7c0ed85e300da 0x19944f38037071a 0x1a4c00984ef006a 0xc01883130d92) (w 0x198c12b868a801f 0x1a944d185a08027 0xde030866e8063 0xc403c86a5019e))) (q (q (w 0x3c43e14031890e 0x1a7c36080cf007b 0xc01880418cd2 0x95c01b40318d26) (w 0x4c03c84870d4a 0x3c27780310066 0xc048400f80a6 0x14dc27b83c68027)) (q (w 0x32c32d87fb05e2 0x1994098885b0522 0xc635f80030026 0xde42d80e10d3d) (w 0xc01886c90626 0x33c336403189de 0x542021c85b0d4a 0x1b1c067801103ce)))))) (q (q (q (q (q (w 0x199402186690d3e 0xc4277800306a2 0xc4c00180368063 0x13bc01880378d92) (w 0x41410d879a8063 0x19bc33881310b1e 0x216c06a80cf01b6 0x199403c800f0062)) (q (w 0x10435284ef0026 0x4e01884ef0006 0x1f0c2c880650021 0x36c35086750ce2) (w 0xc42d80d5019e 0x42020c6a500f2 0x1a7c50086c70066 0x3c00180130082))) (q (q (w 0x13bc01b803109de 0x11141a6400f8d26 0x3a009c5fb10d2 0x42007c05700a6) (w 0x1a944d186dd04ae 0x1852018c0030cda 0x69c007403383da 0x106081800e806f)) (q (w 0x18040e583ed005d 0x1c340778a35075a 0x1042258817019a 0xde01b800f0006) (w 0x21b2007c861001d 0xc16988cd00be 0x12d4045873e8087 0x382021c74d0086)))) (q (q (q (w 0x11e35280458006 0x34c34c404d80a6 0x3c364804d0d16 0x3e2778053006e) (w 0x10436480470d25 0x3c018403780a6 0x2652007c053006e 0x14c017871b1076)) (q (w 0x6d40ce402f8006 0x242c37a8393002e 0x1e017800705ea 0x5e3e1804b02a1) (w 0x285a007c4ef001d 0x15c007402f8f4a 0x216c07886c0801f 0xf2018c0030f86))) (q (q (w 0x17c41d40378006 0x174169403d8fea 0xc224803d1172 0x2872020c053007b) (w 0x3c1d687fb012a 0x37c01840478006 0x104023804b8d92 0x20ba020c6a50d26)) (q (w 0x20451a800b070e 0x14c0208003066a 0x1b5406f80368083 0x6a023c6c90d4a) (w 0x3c28b832b03c2 0xd402580350006 0x173c0ce401b8d4a 0xc00781e10a2e))))) (q (q (q (q (w 0x1afa00dc6930036 0x9142cf87331066 0x7b423c8981033e 0xccc2718319033a) (w 0x2c16a83e50182 0x9406680cb0e36 0xc22480c900b2 0x37c42d86be804b)) (q (w 0x1a9400d80250d92 0x23d400a8006804b 0x112406480250a5e 0x1c82003c0410006) (w 0x1b5400ac1a301d2 0xc4098855901aa 0xc36d82590cb2 0x9600d80070d4a))) (q (q (w 0x32c013837f0019 0xc36d8259002e 0x11c012801b0d4a 0x1e0298693000e) (w 0xec25581230a71 0x2c2006c00715a6 0x1514271890b017a 0xc224800f077e)) (q (w 0xd43a8803d0066 0x37c0068023030a 0x3600386a50242 0xc28b81e10339) (w 0x1c56980bb001e 0x5c3a8802e802f 0x484352800d1346 0x1e0298693000e)))) (q (q (q (w 0x150a006c0450d91 0x109448040178006 0xc1a8401b8076 0x844c94025801a) (w 0x192013c003011a 0x35406d82551502 0x1b544d180370022 0x25b43a086dd0dae)) (q (w 0x1c2258003004e 0x4634986a5004a 0xeb402f80551339 0x253433f40258006) (w 0x12d42108538804f 0x21b427080c312be 0x9600183ad004a 0x10c16782e70335))) (q (q (w 0x216c0a8806b0d7e 0x9601286c901be 0x216c0a88aa9007d 0xdb2017c6590ab2) (w 0x1afc49a8a091176 0x1ccc01780cb0dae 0x94003801112da 0x36352800d0206)) (q (w 0x4400180b9005d 0x1ec05740258206 0x6439580670766 0x1ac0178a350006) (w 0x9436480df02a2 0x5e200cc6a50022 0x1b5c36586bf0012 0xbc06d86db0dba)))))))) (q (q (q (q (w 0xc00884ff0b6e 0xf5c003800d0032 0x38436440098206 0x2635280030012) (w 0x52006c03f02a1 0x35436a85590006 0x1b6c12c82ab001a 0x19642ac84ff0b6e)) (q (w 0x1a4c35280110012 0x112c312400980a6 0x6c01d89a9013a 0x5c011800f0006) (w 0x36004800715a6 0x1fc002801d0d7d 0x8c006844b0daa 0x190c2ef855901be))) (q (q (w 0x1a9400380030cb2 0x31a002c0090242 0x7b410c890b0136 0x112c4d185af142e) (w 0x19642ac8005001a 0x1a94003802301be 0x1a4c00180090242 0x1244dd8832800b)) (q (w 0x18dc05280b70642 0x7a006c96d0e66 0x3435f8029070e 0x285c0cf81a11346) (w 0x1b5c1fb825901d6 0x1436d8ad302aa 0x157432c855901be 0x48435280070c12)))) (q (q (q (w 0x26a4013400d8012 0x84091876f033a 0xec12c8a171346 0x1436d800315a6) (w 0x48435286590ab2 0x261c00940118012 0xd944e88833025a 0x24d450483db071e)) (q (w 0x1b5c09080030d7e 0x177c20b86130ebe 0x15744b687330cb2 0x2436580070c12) (w 0x144000800a8027 0x6007803903aa 0x10fc23c89a70991 0xac285819d03c6))) (q (q (w 0xe1c05f800100d2 0x68c4d18013005a 0x3ac50b81ed0342 0x3400886dd04b2) (w 0x105c32c86130ab2 0x1b5c0018ad3030a 0x1b6c09086a5000e 0x14c3498009000a)) (w 0xae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u120 := (R (R (R Z4137 u48 48) u56 56) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1259 u17 17),(R Z2302 u61 61),Z3786⟩,⟨(R u72 Z331 72),(R (R Z1470 u31 31) u61 61),(R u120 Z2691 120),(R (R Z3952 u48 48) u112 112)⟩,⟨Z560,(R u34 Z1801 34),Z3007,Z560⟩,⟨(R u95 Z767 95),(R u72 Z2041 72),Z3493,(R u95 Z767 95)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1305 18),Z2363,Z3816⟩,⟨(R u1 Z420 1),(R u32 Z1516 32),(R (R Z2750 u119 119) u125 125),Z4039⟩,⟨Z621,Z1868,(R (R Z3123 u108 108) u128 128),Z621⟩,⟨(R u23 Z934 23),(R Z2089 u33 33),Z3578,(R u23 Z934 23)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),Z2499,Z3860⟩,⟨Z497,(R u32 (R u24 Z1620 24) 32),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z4108⟩,⟨Z652,(R Z1901 u97 97),(R u63 Z3265 63),Z652⟩,⟨(R u23 Z1037 23),(R u34 Z2122 34),Z3633,(R u23 Z1037 23)⟩⟩,⟨⟨(R u72 Z277 72),(R u32 Z1413 32),Z2623,Z3918⟩,⟨Z532,(R Z1768 u33 33),(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨Z720,Z1955,Z3341,Z720⟩,⟨(R Z1126 u88 88),(R Z2195 u59 59),Z3722,(R Z1126 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,(R Z2324 u111 111),Z3792⟩,⟨Z344,(R u95 Z1476 95),Z2710,Z3960⟩,⟨Z590,(R u34 Z1813 34),(R Z3016 u114 114),Z590⟩,⟨(R u32 Z783 32),(R u120 (R u72 Z2053 72) 120),Z3505,(R u32 Z783 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2375,Z3833⟩,⟨(R u1 Z426 1),Z1534,(R (R (R Z2779 u22 22) u50 50) u56 56),Z4045⟩,⟨Z631,Z1880,(R Z3200 u61 61),Z631⟩,⟨Z951,Z2096,Z3591,Z951⟩⟩,⟨⟨(R u65 Z225 65),Z1370,Z2525,Z3868⟩,⟨(R Z510 u66 66),(R u34 Z1720 34),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R Z4115 u48 48) u112 112)⟩,⟨Z659,(R u34 Z1911 34),Z3318,Z659⟩,⟨(R (R Z1048 u17 17) u22 22),(R u98 Z2148 98),Z3661,(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨(R Z298 u66 66),Z1428,(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z542,Z1779,Z2969,Z4167⟩,⟨Z725,(R Z1982 u55 55),Z3445,Z725⟩,⟨(R u23 Z1141 23),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3735,(R u23 Z1141 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1282 u81 81),Z2329,Z3800⟩,⟨(R u72 Z401 72),Z1500,(R (R Z2724 u55 55) u61 61),Z3970⟩,⟨(R Z613 u108 108),(R u98 Z1837 98),(R Z3093 u59 59),(R Z613 u108 108)⟩,⟨(R u72 Z808 72),Z2067,Z3543,(R u72 Z808 72)⟩⟩,⟨⟨(R u72 Z184 72),(R u82 Z1331 82),(R Z2379 u112 112),Z3840⟩,⟨(R u65 Z447 65),Z1546,Z2787,Z4055⟩,⟨Z637,Z1887,Z3223,Z637⟩,⟨(R (R Z966 u81 81) u87 87),Z2106,Z3596,(R (R Z966 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1391 u123 123),Z2594,Z3879⟩,⟨Z519,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4131⟩,⟨Z666,(R u98 Z1932 98),Z3324,Z666⟩,⟨(R (R Z1070 u81 81) u87 87),(R u98 Z2161 98),Z3684,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z316 23),Z1440,(R (R (R Z2670 u20 20) u50 50) u56 56),Z3935⟩,⟨Z547,Z1789,Z2992,Z547⟩,⟨(R Z747 u31 31),(R (R Z2005 u111 111) u119 119),Z3464,(R Z747 u31 31)⟩,⟨Z1239,Z2231,Z3745,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1290 18),(R Z2351 u48 48),Z3808⟩,⟨(R (R u72 Z405 72) u88 88),Z1507,Z2736,Z3979⟩,⟨(R Z617 u108 108),Z1852,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z617 u108 108)⟩,⟨(R u82 Z907 82),Z2080,Z3572,(R u82 Z907 82)⟩⟩,⟨⟨Z194,Z1344,(R u63 Z2399 63),Z3849⟩,⟨Z455,(R u127 (R u95 Z1595 95) 127),(R u120 Z2795 120),Z4063⟩,⟨Z646,Z1894,(R (R Z3227 u125 125) u128 128),Z646⟩,⟨(R u82 Z1011 82),(R Z2114 u97 97),Z3616,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1401 32),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z528,Z1754,Z2946,(R (R Z4138 u48 48) u112 112)⟩,⟨Z705,(R u98 Z1942 98),Z3333,Z705⟩,⟨(R u82 Z1109 82),Z2174,Z3697,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z320 23),Z1452,(R u120 Z2680 120),Z3944⟩,⟨Z556,(R Z1794 u97 97),Z2998,Z556⟩,⟨(R u95 Z753 95),(R (R Z2010 u111 111) u119 119),Z3473,(R u95 Z753 95)⟩,⟨Z1248,Z2281,Z3765,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1260 u17 17),Z2307,Z3787⟩,⟨(R u72 Z333 72),(R (R Z1471 u31 31) u61 61),(R u120 Z2692 120),Z3955⟩,⟨Z562,(R u34 Z1802 34),Z3010,Z562⟩,⟨(R Z772 u111 111),(R u120 Z2043 120),Z3495,(R Z772 u111 111)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1306 18),Z2364,Z3817⟩,⟨(R u1 Z421 1),(R Z1525 u22 22),(R (R Z2752 u119 119) u125 125),Z4040⟩,⟨Z622,Z1872,Z3177,Z622⟩,⟨(R u23 Z935 23),Z2091,Z3579,(R u23 Z935 23)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3861⟩,⟨Z498,(R u32 (R u24 Z1623 24) 32),(R u120 (R (R Z2908 u88 88) u119 119) 120),Z4109⟩,⟨Z653,(R Z1903 u97 97),(R u63 (R u32 Z3268 32) 63),Z653⟩,⟨(R u23 Z1038 23),(R u34 Z2125 34),Z3635,(R u23 Z1038 23)⟩⟩,⟨⟨Z282,(R Z1418 u20 20),Z2630,Z3919⟩,⟨Z536,(R Z1769 u33 33),(R (R Z2964 u123 123) u125 125),Z4157⟩,⟨Z721,Z1958,Z3384,Z721⟩,⟨(R u24 (R u23 Z1130 23) 24),(R Z2196 u59 59),Z3724,(R u24 (R u23 Z1130 23) 24)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1271,(R (R Z2325 u111 111) u125 125),Z3793⟩,⟨(R Z352 u87 87),Z1481,Z2719,Z3964⟩,⟨Z593,(R u98 Z1826 98),(R Z3017 u114 114),Z593⟩,⟨(R u32 Z789 32),(R u120 (R u72 Z2056 72) 120),Z3517,(R u32 Z789 32)⟩⟩,⟨⟨(R u72 Z172 72),(R u82 Z1325 82),(R Z2376 u112 112),Z3835⟩,⟨(R u65 Z441 65),Z1535,(R u120 Z2781 120),Z4048⟩,⟨Z632,Z1881,(R Z3201 u61 61),Z632⟩,⟨Z952,Z2097,Z3593,Z952⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1372 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3873⟩,⟨Z512,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,(R (R Z4124 u48 48) u112 112)⟩,⟨Z660,(R u34 Z1916 34),Z3319,Z660⟩,⟨Z1057,(R u98 Z2151 98),Z3665,Z1057⟩⟩,⟨⟨Z300,Z1429,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨Z543,Z1780,Z2972,Z543⟩,⟨Z726,(R Z1983 u55 55),Z3460,Z726⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3737,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1285 u81 81),Z2335,Z3803⟩,⟨(R (R u72 Z402 72) u88 88),(R u32 Z1501 32),(R (R Z2726 u55 55) u61 61),(R (R Z3972 u48 48) u112 112)⟩,⟨(R Z614 u108 108),(R u98 Z1838 98),(R Z3094 u59 59),(R Z614 u108 108)⟩,⟨(R u72 Z814 72),Z2074,Z3553,(R u72 Z814 72)⟩⟩,⟨⟨(R u72 Z185 72),(R u82 Z1332 82),(R u63 Z2394 63),Z3841⟩,⟨(R u65 Z449 65),(R Z1547 u96 96),Z2788,(R (R Z4056 u48 48) u112 112)⟩,⟨Z638,Z1888,(R (R Z3224 u125 125) u128 128),Z638⟩,⟨(R u82 Z998 82),Z2109,Z3602,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z2598,Z3880⟩,⟨Z522,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2934 u59 59) u61 61),Z4132⟩,⟨Z670,(R u98 Z1936 98),Z3325,Z670⟩,⟨(R (R Z1071 u81 81) u87 87),(R u98 Z2163 98),Z3686,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u23 Z317 23),(R Z1441 u96 96),(R (R (R Z2673 u20 20) u50 50) u56 56),Z3938⟩,⟨Z548,Z1790,Z2994,Z548⟩,⟨(R Z748 u31 31),(R Z2006 u111 111),Z3465,(R Z748 u31 31)⟩,⟨Z1242,Z2233,Z3747,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1293 18),(R Z2355 u48 48),Z3809⟩,⟨Z406,Z1510,(R (R Z2747 u119 119) u125 125),Z3980⟩,⟨Z618,Z1854,(R (R Z3119 u123 123) u128 128),Z618⟩,⟨(R u82 Z910 82),Z2083,Z3574,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1349,(R u63 Z2401 63),Z3854⟩,⟨Z486,(R u127 (R u95 Z1598 95) 127),(R Z2804 u114 114),Z4064⟩,⟨Z648,Z1898,(R Z3229 u128 128),Z648⟩,⟨(R u82 Z1012 82),(R Z2115 u97 97),Z3619,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1404,(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨Z529,Z1763,Z2948,(R (R Z4139 u48 48) u112 112)⟩,⟨Z715,(R u98 Z1943 98),Z3335,Z715⟩,⟨(R u82 Z1119 82),Z2185,Z3704,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z322 u8 8),Z1453,Z2681,Z3945⟩,⟨Z557,(R Z1795 u97 97),Z3001,Z557⟩,⟨(R u95 Z756 95),Z2011,Z3488,(R u95 Z756 95)⟩,⟨Z1251,(R Z2297 u61 61),Z3773,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,Z2309,Z3789⟩,⟨(R u72 Z335 72),(R (R Z1473 u31 31) u61 61),(R Z2697 u114 114),Z3956⟩,⟨Z564,(R u34 Z1810 34),(R Z3013 u114 114),Z564⟩,⟨Z777,(R u72 Z2044 72),Z3496,Z777⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),Z2365,Z3823⟩,⟨(R u1 Z423 1),Z1532,Z2753,(R (R Z4041 u48 48) u112 112)⟩,⟨Z628,(R Z1875 u33 33),Z3195,Z628⟩,⟨(R u23 Z936 23),Z2093,Z3582,(R u23 Z936 23)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3863⟩,⟨(R Z506 u66 66),(R u32 (R u24 Z1624 24) 32),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z4112⟩,⟨Z654,(R u34 Z1906 34),(R u63 (R u32 Z3271 32) 63),Z654⟩,⟨(R u23 Z1039 23),(R u34 Z2128 34),Z3639,(R u23 Z1039 23)⟩⟩,⟨⟨(R u72 Z287 72),Z1423,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z539,Z1777,Z2965,Z4160⟩,⟨Z723,Z1971,Z3424,Z723⟩,⟨(R u24 (R u23 Z1132 23) 24),Z2211,Z3725,(R u24 (R u23 Z1132 23) 24)⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R (R Z2326 u111 111) u125 125),Z3794⟩,⟨(R u72 Z380 72),(R u95 Z1485 95),(R (R Z2721 u55 55) u61 61),Z3965⟩,⟨Z594,(R u98 Z1828 98),Z3071,Z594⟩,⟨(R (R Z799 u8 8) u48 48),Z2064,Z3524,(R (R Z799 u8 8) u48 48)⟩⟩,⟨⟨(R u72 Z173 72),(R u82 Z1328 82),(R Z2377 u112 112),Z3837⟩,⟨(R u65 Z443 65),Z1536,(R u120 Z2782 120),Z4049⟩,⟨Z633,Z1882,Z3220,Z633⟩,⟨Z963,Z2102,Z3594,Z963⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1379 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3874⟩,⟨Z513,(R u98 Z1735 98),Z2922,Z4127⟩,⟨Z663,(R u34 Z1917 34),Z3321,Z663⟩,⟨Z1058,(R u98 Z2152 98),Z3670,Z1058⟩⟩,⟨⟨(R u23 Z314 23),Z1430,Z2647,(R (R Z3931 u48 48) u112 112)⟩,⟨Z545,Z1781,Z2978,Z545⟩,⟨Z729,(R Z1984 u55 55),Z3462,Z729⟩,⟨Z1235,(R (R Z2222 u111 111) u123 123),Z3739,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u81 81),Z2337,Z3805⟩,⟨(R (R u72 Z403 72) u88 88),(R u32 Z1503 32),Z2732,Z3975⟩,⟨(R Z615 u108 108),(R u98 Z1841 98),(R Z3096 u59 59),(R Z615 u108 108)⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),Z2076,Z3559,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩⟩,⟨⟨(R u72 Z186 72),Z1341,(R u63 Z2396 63),Z3847⟩,⟨(R u65 Z450 65),(R Z1548 u96 96),(R u120 Z2793 120),Z4059⟩,⟨Z643,Z1892,(R (R Z3225 u125 125) u128 128),Z643⟩,⟨(R u82 Z1000 82),(R Z2111 u97 97),Z3613,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1395 32),Z2604,Z3881⟩,⟨Z524,Z1746,(R (R Z2935 u59 59) u61 61),(R (R Z4135 u48 48) u112 112)⟩,⟨Z671,(R u98 Z1937 98),Z3327,Z671⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2166 u108 108),Z3690,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨Z318,(R Z1442 u96 96),(R u120 Z2678 120),Z3939⟩,⟨Z551,Z1791,Z2995,Z551⟩,⟨(R Z749 u31 31),(R (R Z2008 u111 111) u119 119),Z3467,(R Z749 u31 31)⟩,⟨Z1245,(R Z2249 u48 48),Z3756,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1297 18),Z2361,Z3810⟩,⟨(R u1 Z411 1),(R u32 Z1512 32),(R (R Z2748 u119 119) u125 125),Z4034⟩,⟨Z619,Z1866,(R (R (R Z3120 u108 108) u123 123) u128 128),Z619⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2086 u33 33),Z3575,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z206 1),Z1355,(R u63 Z2402 63),Z3858⟩,⟨Z488,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u120 Z2897 120),Z4104⟩,⟨Z650,(R Z1899 u97 97),(R u63 Z3235 63),Z650⟩,⟨(R Z1021 u88 88),Z2117,Z3620,(R Z1021 u88 88)⟩⟩,⟨⟨(R u72 Z275 72),(R u32 Z1406 32),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨Z530,Z1764,(R (R Z2959 u123 123) u125 125),(R (R Z4140 u48 48) u112 112)⟩,⟨Z718,(R u98 Z1948 98),Z3337,Z718⟩,⟨(R u82 Z1120 82),(R Z2191 u59 59),Z3706,(R u82 Z1120 82)⟩⟩,⟨⟨(R u72 Z328 72),Z1464,Z2682,Z3949⟩,⟨Z558,(R Z1796 u97 97),Z3003,Z558⟩,⟨(R u95 Z758 95),(R (R (R Z2037 u8 8) u48 48) u56 56),Z3489,(R u95 Z758 95)⟩,⟨Z1254,(R Z2299 u61 61),Z3774,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,(R (R Z2323 u111 111) u125 125),Z3791⟩,⟨Z341,(R u95 Z1475 95),Z2700,Z3959⟩,⟨Z588,(R u34 Z1811 34),(R Z3015 u114 114),Z588⟩,⟨(R u32 Z780 32),(R u120 (R u72 Z2047 72) 120),Z3500,(R u32 Z780 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2374,Z3830⟩,⟨(R u1 Z424 1),Z1533,(R (R (R Z2776 u22 22) u50 50) u56 56),Z4044⟩,⟨Z630,(R Z1877 u33 33),(R Z3199 u61 61),Z630⟩,⟨(R (R Z941 u17 17) u20 20),Z2094,Z3589,(R (R Z941 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1368 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3866⟩,⟨(R Z509 u66 66),(R u32 (R Z1629 u31 31) 32),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z4113⟩,⟨Z657,(R u34 Z1910 34),Z3317,Z657⟩,⟨Z1043,(R u34 Z2134 34),Z3644,Z1043⟩⟩,⟨⟨(R u72 Z288 72),Z1424,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z541,Z1778,Z2966,Z4161⟩,⟨Z724,(R Z1979 u55 55),Z3439,Z724⟩,⟨(R u24 (R u23 Z1135 23) 24),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3733,(R u24 (R u23 Z1135 23) 24)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1280,(R (R Z2328 u111 111) u125 125),Z3795⟩,⟨(R (R u72 Z400 72) u88 88),(R Z1498 u125 125),(R (R Z2722 u55 55) u61 61),Z3969⟩,⟨Z612,(R u98 Z1829 98),(R Z3092 u59 59),Z612⟩,⟨(R u72 Z805 72),Z2065,Z3540,(R u72 Z805 72)⟩⟩,⟨⟨Z176,(R u82 Z1329 82),(R Z2378 u112 112),Z3839⟩,⟨(R u65 Z446 65),Z1545,(R u120 Z2783 120),Z4053⟩,⟨Z634,Z1886,Z3222,Z634⟩,⟨(R (R Z964 u81 81) u87 87),Z2103,Z3595,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1384 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3875⟩,⟨Z518,(R u98 Z1736 98),Z2932,Z4128⟩,⟨Z664,(R u34 Z1922 34),Z3323,Z664⟩,⟨Z1069,(R u98 Z2160 98),Z3683,Z1069⟩⟩,⟨⟨Z315,Z1436,Z2655,Z3934⟩,⟨Z546,Z1782,(R Z2991 u50 50),Z546⟩,⟨Z735,Z1988,Z3463,Z735⟩,⟨Z1236,Z2226,Z3742,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,Z2339,Z3806⟩,⟨(R (R u72 Z404 72) u88 88),(R u32 Z1504 32),Z2733,Z3976⟩,⟨(R Z616 u108 108),(R Z1850 u108 108),Z3112,(R Z616 u108 108)⟩,⟨(R u82 Z906 82),Z2077,Z3560,(R u82 Z906 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1343,(R u63 Z2398 63),Z3848⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1592 95) 127),(R u120 Z2794 120),Z4060⟩,⟨Z645,Z1893,(R (R Z3226 u125 125) u128 128),Z645⟩,⟨(R u82 Z1010 82),(R Z2112 u97 97),Z3614,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1400 32),Z2610,Z3882⟩,⟨Z525,Z1751,(R (R Z2938 u59 59) u61 61),(R (R Z4136 u48 48) u112 112)⟩,⟨Z702,(R u98 Z1938 98),Z3328,Z702⟩,⟨(R u82 Z1107 82),Z2170,Z3696,(R u82 Z1107 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1447,(R u120 Z2679 120),Z3940⟩,⟨Z554,Z1792,Z2997,Z554⟩,⟨(R Z750 u31 31),(R (R Z2009 u111 111) u119 119),Z3471,(R Z750 u31 31)⟩,⟨Z1247,Z2276,Z3763,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1303 18),Z2362,Z3813⟩,⟨(R u1 Z417 1),(R u32 Z1513 32),(R Z2749 u119 119),Z4038⟩,⟨Z620,Z1867,(R (R (R Z3122 u108 108) u123 123) u128 128),Z620⟩,⟨Z917,(R Z2088 u33 33),Z3577,Z917⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),Z2488,Z3859⟩,⟨Z489,(R u32 (R u24 Z1617 24) 32),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨Z651,(R Z1900 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z651⟩,⟨Z1023,(R u34 Z2119 34),Z3632,Z1023⟩⟩,⟨⟨(R u72 Z276 72),(R u32 Z1407 32),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z531,Z1765,(R (R Z2960 u123 123) u125 125),Z4153⟩,⟨Z719,(R u98 Z1950 98),Z3339,Z719⟩,⟨(R u82 Z1121 82),(R Z2193 u59 59),Z3719,(R u82 Z1121 82)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z1469 u31 31) u61 61),(R u120 Z2690 120),Z3951⟩,⟨Z559,Z1799,Z3004,Z559⟩,⟨(R u95 Z762 95),(R u120 Z2040 120),Z3491,(R u95 Z762 95)⟩,⟨(R Z1256 u17 17),(R Z2300 u61 61),Z3784,(R Z1256 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
