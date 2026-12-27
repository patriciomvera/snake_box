import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136351925076026) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446959) (lf 133605361344659) (lf 2039929)) (node (lf 10403094675) (lf 66524816023607) (lf 68725987057755) (lf 3490079)) (node (lf 8117288054694580748428) (lf 11806492703664302850080) (lf 15504007367) (lf 3408215)) (node (lf 12416524455) (lf 1053955576194228362) (lf 1135039063399170220) (lf 3408255))) (node (node (node (lf 13355901063) (lf 133054732320846) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 16443482325) (lf 1121530463204868280)) (node (lf 954862087519248530) (lf 106115288703129) (lf 121510733455517) (lf 3506479)) (node (lf 4362346521) (lf 43435608825863) (lf 132506789404841) (lf 3490145)) (node (lf 10994736874783114616842) (lf 15906480269) (lf 132506990543024) (lf 1966192))) (node (node (node (lf 10403029131) (lf 128658296356966) (lf 10403029131) (lf 10403029131)) (lf 133603213598867) (lf 66526963769417) (lf 139104597410012)) (node (lf 1946378251) (lf 1414163272303001626) (lf 12987084341976316444752) (lf 3440955)) (node (lf 1482925) (lf 5973286983) (lf 1630361895557480490) (lf 3539307)) (node (lf 4094009387) (lf 114363102445710) (lf 16309313715) (lf 138548666662936))) (node (node (lf 3154239495) (lf 1098979476296319124) (lf 1558296054712647754) (lf 3260675)) (node (lf 120409073885339) (lf 68723570860061) (lf 194620672491619) (lf 3342661)) (node (lf 100616656707719) (lf 58829979623499) (lf 68727060930605) (lf 3178869)) (node (lf 1360113478899384334) (lf 132506252353741) (lf 139104664576181) (lf 113261912113206)))) (node (node (node (node (lf 9799024774) (lf 123158187999296) (lf 9799024774) (lf 9799024774)) (lf 106114751783085) (lf 6241820755) (lf 13872528070710125199448)) (node (lf 12013723795) (lf 66524816023605) (lf 68725718605853) (lf 3227941)) (node (lf 990879889489035404) (lf 12953518240) (lf 1908841) (lf 3539287)) (node (lf 15637815465) (lf 6241755211) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 126458467762266) (lf 110512261243017) (lf 110512261243017)) (lf 63225475784723) (lf 22951952466) (lf 68727329366077)) (node (lf 100065759912082) (lf 136902151184553) (lf 139103322218709) (lf 3309875)) (node (lf 106113677893785) (lf 6912794631) (lf 136905372803241) (lf 3260771)) (node (lf 102815948431499) (lf 43435743043599) (lf 64329148555347) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 138553901154406) (lf 13624270987) (lf 13624270987)) (lf 1482805) (lf 136904298930377) (lf 8658067553)) (node (lf 3959644179) (lf 12550815914) (lf 12987084341976047943712) (lf 3309885)) (node (lf 56628003282983) (lf 14027399367) (lf 129758144512202) (lf 3342701)) (node (lf 11879686315) (lf 62127843434573) (lf 2007157) (lf 113260167282716))) (node (node (lf 9961593105863866925062) (lf 170428060852274) (lf 121510733439179) (lf 3350935)) (node (lf 981870491076804746) (lf 68723839311917) (lf 16242229475) (lf 3244363)) (node (lf 819750800968704134) (lf 58829979607051) (lf 13429788193594314162220) (lf 3252619)) (node (lf 97318524477583) (lf 1080987069898653896) (lf 139104664330421) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 133053792796736) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 7852499029) (lf 16712114409)) (node (lf 14161436819) (lf 94300641405253634983526424) (lf 53332555702301) (lf 3162407)) (node (lf 19193397274) (lf 178126521466952) (lf 66527500755017) (lf 3473755)) (node (lf 1400875) (lf 7315628109) (lf 13577380161132188794928) (lf 1490998))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (lf 63225878437907) (lf 6510288981) (lf 14020102025498824769596)) (node (lf 101715094446217) (lf 9150418326558640242840) (lf 139103322218653) (lf 3424567)) (node (lf 105563922071704) (lf 127007083520135) (lf 1080992019110232232) (lf 3424615)) (node (lf 129204361715851) (lf 1504246261309030414) (lf 1666395641519816754) (lf 113259898847256))) (node (node (node (lf 7453250302387237781643) (lf 133057014022256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094107701) (lf 1117015867454554264) (lf 8658034753)) (node (lf 6107389979) (lf 102816283967642) (lf 123709622460577) (lf 3440961)) (node (lf 56628003266567) (lf 14564335817) (lf 129207784521898) (lf 3457393)) (node (lf 1062946280693907596) (lf 62128917192777) (lf 68727329415221) (lf 128653330300956))) (node (node (lf 113259295359110) (lf 12416639143) (lf 120960977617098) (lf 3547567)) (node (lf 1286173) (lf 1581121) (lf 57731273482279) (lf 3457359)) (node (lf 1384489) (lf 120410416455883) (lf 139104127639757) (lf 3539321)) (node (lf 96768768688270) (lf 63228026200147) (lf 1135041812513849524) (lf 105565599039546)))) (node (node (node (node (lf 10134610055) (lf 123159127523406) (lf 10134610055) (lf 10134610055)) (lf 1080961229026328744) (lf 14295916693) (lf 16712016057)) (node (lf 117108525703317) (lf 106115288719529) (lf 123709890977997) (lf 3244331)) (node (lf 1318945) (lf 14228750536) (lf 13282196222757367775272) (lf 3318163)) (node (lf 32438747488267) (lf 13758980237) (lf 132507057660081) (lf 1785946))) (node (node (node (lf 2885902347) (lf 131956428636256) (lf 2885902347) (lf 2885902347)) (lf 102816485367955) (lf 6510288921) (lf 139104597410012)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 9298154428528259072156) (lf 3211577)) (node (lf 368681) (lf 1035941177416278150) (lf 58830516477995) (lf 3359083)) (node (lf 1053937981860438154) (lf 113813078204559) (lf 16443662547) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 138554706460786) (lf 1171471) (lf 1171471)) (lf 12148170901) (lf 51133398278219) (lf 3162371)) (node (lf 102814874558611) (lf 68723839311931) (lf 123709555343520) (lf 3178821)) (node (lf 10847144912192706764806) (lf 14564270217) (lf 62129722712109) (lf 3391859)) (node (lf 26941189316623) (lf 132505178595533) (lf 13724936101522781667380) (lf 138548935098396))) (node (node (lf 3422773267) (lf 35737953558581) (lf 120410617757850) (lf 3359007)) (node (lf 121506840682651) (lf 35737953509409) (lf 1612345298024710182) (lf 3260753)) (node (lf 3825606697) (lf 120410416439435) (lf 132507057627309) (lf 3391869)) (node (lf 35737416622125) (lf 7718199315) (lf 1990887) (lf 126456320278586))))) (node (node (node (node (node (lf 1138823) (lf 138550948364346) (lf 1138823) (lf 1138823)) (lf 62126769446957) (lf 119860996235410) (lf 66528306077753)) (node (lf 12013707411) (lf 66524279136297) (lf 53332555816989) (lf 3522847)) (node (lf 990879889489084564) (lf 106115288670369) (lf 15504007335) (lf 3424599)) (node (lf 15637749927) (lf 1053962173263995018) (lf 1974385) (lf 3441023))) (node (node (node (lf 13356032135) (lf 136353267253326) (lf 13356032135) (lf 13356032135)) (lf 32439284441139) (lf 14832803989) (lf 2072701)) (node (lf 954862087519273109) (lf 136902151184565) (lf 139103053766861) (lf 3522863)) (node (lf 6509830169) (lf 6912811079) (lf 136904835915977) (lf 3514795)) (node (lf 10994736881380184383498) (lf 1695823) (lf 132506722107568) (lf 1982578))) (node (node (node (lf 13624254603) (lf 131956831289446) (lf 13624254603) (lf 13624254603)) (lf 1089973376620331187) (lf 136904298930389) (lf 3129472)) (node (lf 3959660571) (lf 1414163272302936090) (lf 12986944727638820388896) (lf 3506491)) (node (lf 12081004712) (lf 7047028807) (lf 130307900334283) (lf 3178861)) (node (lf 4094042157) (lf 113813011087502) (lf 16309182643) (lf 100066027552796))) (node (node (lf 5301723143) (lf 1499191) (lf 1558296054712647706) (lf 3285391)) (node (lf 120409073868947) (lf 35738221977629) (lf 194621209362531) (lf 3211591)) (node (lf 100617059360903) (lf 58829979639883) (lf 62129722466349) (lf 3277173)) (node (lf 1360112928808026126) (lf 132506252353737) (lf 139104933028053) (lf 119858981978166)))) (node (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 7852433491) (lf 13872528070710125199416)) (node (lf 14161207443) (lf 35737953443865) (lf 68725987057749) (lf 3260709)) (node (lf 2214813711) (lf 12953452704) (lf 66528037642343) (lf 3359067)) (node (lf 12416524425) (lf 7315497035) (lf 62129454063665) (lf 1245208))) (node (node (node (lf 92369178402950) (lf 128657491050586) (lf 92369178402950) (lf 92369178402950)) (lf 32439284424723) (lf 22951952454) (lf 68727329235005)) (node (lf 100065759912070) (lf 136902151184537) (lf 123709890928797) (lf 3326259)) (node (lf 123705863938201) (lf 12027736546106405347334) (lf 132506789159081) (lf 3309923)) (node (lf 129205167038635) (lf 1504246261309063238) (lf 64329148424243) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 3825639475) (lf 123709622395033) (lf 8658067521)) (node (lf 6107127827) (lf 12550815898) (lf 123709890961617) (lf 3350935)) (node (lf 56628540153895) (lf 14564270279) (lf 129758144512170) (lf 3285391)) (node (lf 15906218155) (lf 53331750412361) (lf 68727597867123) (lf 119857237147676))) (node (node (lf 113811198697611) (lf 170428060852262) (lf 121510733439131) (lf 3449251)) (node (lf 981886983818403986) (lf 68723839311901) (lf 16242262243) (lf 3342667)) (node (lf 1035927981531660455) (lf 12175256455500821782538) (lf 139104396091627) (lf 3375481)) (node (lf 96218744414351) (lf 1728595) (lf 1135043461982863572) (lf 131953610063926)))) (node (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 132504104607917) (lf 14564368595) (lf 16712114393)) (node (lf 7748434236364146507923) (lf 94300641436780481642561560) (lf 68725987057693) (lf 3211559)) (node (lf 157232310468622) (lf 1679561) (lf 66527500754985) (lf 3490139)) (node (lf 32438747504683) (lf 14027432139) (lf 13577380161131920359472) (lf 1523770))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 11289668611578937106450) (lf 8120901717) (lf 14020102025498287898684)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 139103053717661) (lf 3506487)) (node (lf 123156108116120) (lf 127007486173319) (lf 1117020816129196200) (lf 3457383)) (node (lf 129205167022219) (lf 1504245711217672206) (lf 1666395641519685682) (lf 119856968712216))) (node (node (node (lf 112160656171146) (lf 136355548954736) (lf 112160656171146) (lf 112160656171146)) (lf 7852204085) (lf 1117012018828214424) (lf 8657969249)) (node (lf 50031738707987) (lf 35738222026805) (lf 123709823844560) (lf 3506497)) (node (lf 56628540137479) (lf 15638077641) (lf 1941613) (lf 3482023)) (node (lf 1433647) (lf 12396644407632502292552) (lf 68727597867093) (lf 131951865233436))) (node (node (lf 113261375774858) (lf 12282388647) (lf 990912328639266970) (lf 3383707)) (node (lf 33537319477275) (lf 35738222010417) (lf 1612345848116297798) (lf 3490127)) (node (lf 3288670247) (lf 129206509478091) (lf 139104127639725) (lf 3187075)) (node (lf 96768768655502) (lf 63227623530515) (lf 2040051) (lf 113262180548666)))) (node (node (node (node (lf 11208351879) (lf 126457662455886) (lf 11208351879) (lf 11208351879)) (lf 1080969475564880044) (lf 14832836821) (lf 16711884985)) (node (lf 117110136348821) (lf 106115288719513) (lf 139103322218715) (lf 3408175)) (node (lf 2214830105) (lf 1630279) (lf 13282196226605859799080) (lf 3375457)) (node (lf 58827831894059) (lf 14832771277) (lf 132506789224625) (lf 1835104))) (node (node (node (lf 5033385995) (lf 133055940280416) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 8120901705) (lf 16980541676)) (node (lf 7969822190145161560200) (lf 33539064422427) (lf 1843297) (lf 3309881)) (node (lf 160532187676712) (lf 126457260597382) (lf 1630362445917470794) (lf 3391851)) (node (lf 1053944578930204810) (lf 114363102478534) (lf 16443662515) (lf 131951596797976))) (node (node (node (lf 3154239499) (lf 138555109113976) (lf 3154239499) (lf 3154239499)) (lf 16443154611) (lf 51133398278171) (lf 3187075)) (node (lf 120407060603027) (lf 33539064504349) (lf 1013430876934635680) (lf 3195205)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 68726792478797) (lf 3424627)) (node (lf 25841409253391) (lf 123709085573321) (lf 13724936103172250435636) (lf 136351119769646))) (node (node (lf 5570256915) (lf 66524279136309) (lf 1810525) (lf 3408159)) (node (lf 121506572230805) (lf 11806492703664571351088) (lf 15638257863) (lf 3277139)) (node (lf 7046832169) (lf 129206509461643) (lf 139104127393965) (lf 3416479)) (node (lf 62125695688749) (lf 63228026183699) (lf 1990839) (lf 128655343566906))))) (node (node (node (node (node (lf 1204359) (lf 113262583201856) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 133055135768722) (lf 66528305946681)) (node (lf 14161191059) (lf 66524279136281) (lf 68725718605909) (lf 3178789)) (node (lf 990879889489084556) (lf 106115221553312) (lf 15503777959) (lf 3473751)) (node (lf 12416589993) (lf 1679437) (lf 70926084186217) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 138552290541646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225610018867) (lf 5973368903) (lf 70926889361469)) (node (lf 100615582834823) (lf 136901614280857) (lf 121510733389981) (lf 3211569)) (node (lf 6510092321) (lf 6912860231) (lf 128108608430249) (lf 3539297)) (node (lf 102816082665643) (lf 44535523139599) (lf 1085497268139327664) (lf 2031736))) (node (node (node (lf 10403045515) (lf 133056342933606) (lf 10403045515) (lf 10403045515)) (lf 1089971177462849682) (lf 123709622493337) (lf 8658067577)) (node (lf 6107144219) (lf 1414162721943142426) (lf 12987084341976316444704) (lf 3522875)) (node (lf 1368103) (lf 5973352521) (lf 130307900334251) (lf 3244397)) (node (lf 7315267629) (lf 1712209) (lf 133605898215603) (lf 102265050841116))) (node (node (lf 43433863536647) (lf 31339772796967) (lf 1558296054712582170) (lf 3293443)) (node (lf 120409073868939) (lf 68723839311925) (lf 194621209395299) (lf 3293511)) (node (lf 127005875364007) (lf 50033081278475) (lf 13429734148749316948012) (lf 3309941)) (node (lf 97318524510375) (lf 1008921229322191048) (lf 139104933028021) (lf 123157516910646)))) (node (node (node (node (lf 2617368583) (lf 128655746220096) (lf 2617368583) (lf 2617368583)) (lf 106114751783081) (lf 6241853525) (lf 13872528070710125068344)) (node (lf 12013756563) (lf 66524816023593) (lf 53332555767837) (lf 3309861)) (node (lf 157232310468622) (lf 106115221553312) (lf 62129454243913) (lf 3391835)) (node (lf 15637881001) (lf 6241787981) (lf 13577380161132188991568) (lf 1277980))) (node (node (node (lf 109962438189190) (lf 131956025983066) (lf 109962438189190) (lf 109962438189190)) (lf 63225878470707) (lf 22951903302) (lf 14020102025498824900700)) (node (lf 100065692762246) (lf 136901614182553) (lf 139103322218701) (lf 3359031)) (node (lf 123708011454621) (lf 127007486189767) (lf 1117024664621465800) (lf 3342691)) (node (lf 102816082649227) (lf 12322785372643846045710) (lf 63228563054643) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 136904298930329) (lf 8658034801)) (node (lf 3959644171) (lf 12550750362) (lf 123709890961569) (lf 3375425)) (node (lf 30239724199943) (lf 15638012103) (lf 129758144315562) (lf 3375473)) (node (lf 15906250925) (lf 62128917192783) (lf 66528306159669) (lf 123155772080156))) (node (node (lf 113811198697607) (lf 170427993702438) (lf 121510733373595) (lf 3482023)) (node (lf 981886983818403978) (lf 95509714816837451367415836) (lf 1892455) (lf 3359055)) (node (lf 1035923583082487942) (lf 12175328513094859710474) (lf 132507057873101) (lf 3424633)) (node (lf 792729753094504590) (lf 6107603027) (lf 1135043461982863540) (lf 136351656640566)))) (node (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 132504104607913) (lf 14832804051) (lf 16712114361)) (node (lf 86321931657363) (lf 106115288719541) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 19193397262) (lf 1745097) (lf 66528037642313) (lf 3539291)) (node (lf 58827026571307) (lf 14832738507) (lf 132507057856721) (lf 1572928))) (node (node (node (lf 2885804043) (lf 126458870415456) (lf 2885804043) (lf 2885804043)) (lf 11289920815357093109778) (lf 6510288969) (lf 14020088509751603462204)) (node (lf 7969714099905612644488) (lf 1531963) (lf 139103053652125) (lf 3522871)) (node (lf 123158188531868) (lf 126457663258823) (lf 1117024664621220008) (lf 3309929)) (node (lf 837765199746654346) (lf 114912858300559) (lf 1666395090623021106) (lf 123155503644696))) (node (node (node (lf 112161729912970) (lf 138554572243056) (lf 112161729912970) (lf 112161729912970)) (lf 7852236853) (lf 1117015867454455960) (lf 8657969217)) (node (lf 50031738707979) (lf 35738222026797) (lf 123709823844512) (lf 3522881)) (node (lf 10846928735012546469894) (lf 14027399305) (lf 68727060930667) (lf 3506545)) (node (lf 26941189349415) (lf 12396716465226540220488) (lf 68727597867061) (lf 133051376877596))) (node (node (lf 113261375774854) (lf 828762948696850582) (lf 120960977617050) (lf 3244303)) (node (lf 51129505521691) (lf 35738222010401) (lf 1612345848116297766) (lf 3539279)) (node (lf 3825541159) (lf 129207314784459) (lf 139104396091597) (lf 3219847)) (node (lf 96218677297294) (lf 7718264915) (lf 2040039) (lf 119859250413626)))) (node (node (node (node (lf 13355835527) (lf 128656685744206) (lf 13355835527) (lf 13355835527)) (lf 1080969475564880040) (lf 16443449557) (lf 136905641238745)) (node (lf 954848893111279762) (lf 136902151184567) (lf 123709890977949) (lf 3440943)) (node (lf 4362346525) (lf 5302198343) (lf 136905372803303) (lf 3408225)) (node (lf 58827026554891) (lf 15906513101) (lf 132506990739664) (lf 1884262))) (node (node (node (lf 5033517067) (lf 136354475212896) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 8120901657) (lf 16980541660)) (node (lf 1269787) (lf 32439015923739) (lf 53332555800609) (lf 3359035)) (node (lf 1417385) (lf 1646665) (lf 1630362445917470762) (lf 3441003)) (node (lf 1417261) (lf 936862535504150670) (lf 134706483716275) (lf 133051108442136))) (node (node (lf 5301723147) (lf 12416622741) (lf 51133398212635) (lf 3195139)) (node (lf 102814874558603) (lf 68723570860085) (lf 1859683) (lf 3227973)) (node (lf 96218610196615) (lf 1663051) (lf 68726792478765) (lf 3473779)) (node (lf 1360113478899417126) (lf 132505178595529) (lf 139104933028083) (lf 102266795671606))) (node (node (lf 5570453523) (lf 35737953558569) (lf 53332555817045) (lf 3440927)) (node (lf 121506840682637) (lf 11806492703664571351072) (lf 15638257831) (lf 3342675)) (node (lf 7046897705) (lf 129207314768011) (lf 1080994218401956012) (lf 3359103)) (node (lf 35737416622121) (lf 12470512453668838203410) (lf 1892535) (lf 131953878499386))))) (node (node (node (node (node (lf 1204363) (lf 119859653066816) (lf 1204363) (lf 1204363)) (lf 11216124826914795126824) (lf 5973385299) (lf 66527500640313)) (node (lf 10403111059) (lf 35737953542169) (lf 68725718605901) (lf 3195173)) (node (lf 990878240020267148) (lf 12953518256) (lf 1044962122311188646) (lf 3490135)) (node (lf 11879653513) (lf 5436448843) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 123159932829786) (lf 110511187370119) (lf 110511187370119)) (lf 63225878454323) (lf 188022394601542) (lf 68727329366109)) (node (lf 83573018345606) (lf 106115288604825) (lf 139103053766813) (lf 3277107)) (node (lf 35736342732825) (lf 5302181895) (lf 136905372803273) (lf 3162467)) (node (lf 129204361732267) (lf 44535523106831) (lf 1990771) (lf 2064508))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 1089973376486105234) (lf 136903762026649) (lf 8658067569)) (node (lf 50031738724379) (lf 102816351084699) (lf 12987084341976316379168) (lf 3277117)) (node (lf 30239724216359) (lf 7047094345) (lf 130307900137643) (lf 3309933)) (node (lf 7315365933) (lf 53331750412365) (lf 1099011914909499570) (lf 105563585773596))) (node (node (lf 5301985295) (lf 1396146674501828646) (lf 1558295504352788506) (lf 3326211)) (node (lf 837755303000948874) (lf 35738221912093) (lf 15705358563) (lf 3162443)) (node (lf 127005338427527) (lf 58829174300683) (lf 13429788191944845393964) (lf 3342709)) (node (lf 97318524510351) (lf 1080978823360118984) (lf 136905641074869) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 132503030849705) (lf 7852466261) (lf 13872528070709319761976)) (node (lf 14161240211) (lf 66524816023577) (lf 68725987057741) (lf 3326245)) (node (lf 157232310468622) (lf 630857) (lf 62129454243881) (lf 3440987)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 13577380161132188991536) (lf 1425454))) (node (node (node (lf 109962438312073) (lf 133055537627226) (lf 109962438312073) (lf 109962438312073)) (lf 63225610002451) (lf 1777753) (lf 14020102025498824900668)) (node (lf 1253401) (lf 7084382990303170461848) (lf 123709890863261) (lf 3408183)) (node (lf 123708011454617) (lf 113812943986823) (lf 1117024664621465768) (lf 3408231)) (node (lf 129205167055019) (lf 1504246261309063182) (lf 1666395641519816786) (lf 105563317338136))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 136903761928345) (lf 8658034785)) (node (lf 6107127819) (lf 102816283967642) (lf 123709890896033) (lf 3408193)) (node (lf 56628540203047) (lf 13490512009) (lf 1062978719843958954) (lf 3441009)) (node (lf 15906218125) (lf 62128917192781) (lf 68727329415253) (lf 126454307012636))) (node (node (lf 95667109314694) (lf 12416639155) (lf 120410684874907) (lf 3514795)) (node (lf 981886983751221386) (lf 95509714830349899516968988) (lf 57731273482311) (lf 3440975)) (node (lf 1035927981128999046) (lf 12175328519691929477130) (lf 132507057873069) (lf 3449251)) (node (lf 96768768688294) (lf 7718215763) (lf 1117027414004367540) (lf 138550679928886)))) (node (node (node (node (lf 13355786375) (lf 119860592590926) (lf 13355786375) (lf 13355786375)) (lf 864788446912544936) (lf 16443416787) (lf 16712016089)) (node (lf 99516339658901) (lf 101717107974297) (lf 123709890978005) (lf 3162411)) (node (lf 19193348110) (lf 1745101) (lf 66528037642281) (lf 3244381)) (node (lf 58827831877675) (lf 15906480331) (lf 132507057856689) (lf 1687630))) (node (node (node (lf 5033287691) (lf 128657893703776) (lf 5033287691) (lf 5033287691)) (lf 102816619602099) (lf 8120967257) (lf 139104664527069)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 8265136760400524181660) (lf 3178809)) (node (lf 123158188531864) (lf 113263121064070) (lf 1925227) (lf 3342697)) (node (lf 1053944579064430763) (lf 114912858267791) (lf 16443662563) (lf 126454038577176))) (node (node (node (lf 112161730035853) (lf 136355683172466) (lf 112161730035853) (lf 112161730035853)) (lf 12416622771) (lf 1794139) (lf 8657838145)) (node (lf 85232590957988797898440714) (lf 35738222026781) (lf 123709823778976) (lf 3547567)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 62129722712141) (lf 3539313)) (node (lf 26941189349391) (lf 123709085573325) (lf 13724918087124272185396) (lf 136349911810076))) (node (node (lf 1204243) (lf 1515577) (lf 120960977551514) (lf 3244315)) (node (lf 51131384602653) (lf 35738221944865) (lf 1612345848116068390) (lf 3244369)) (node (lf 7046766631) (lf 129207314800843) (lf 139104396091565) (lf 3375485)) (node (lf 1450033) (lf 6107586579) (lf 2039991) (lf 123157785346106)))) (node (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (lf 1080969475564863656) (lf 14564368533) (lf 136905641238713)) (node (lf 954862087250813074) (lf 101717107875993) (lf 139103053766869) (lf 3457327)) (node (lf 6509830173) (lf 56630151028807) (lf 132506789404873) (lf 3440993)) (node (lf 58827831861259) (lf 15906611405) (lf 132506990739632) (lf 1917034))) (node (node (node (lf 9597722763) (lf 138553498501216) (lf 9597722763) (lf 9597722763)) (lf 133603213631667) (lf 66526963769429) (lf 16980476124)) (node (lf 1946378259) (lf 1414163272303001642) (lf 53332555735073) (lf 3391803)) (node (lf 1482921) (lf 5436416071) (lf 1630362445917274154) (lf 3457387)) (node (lf 3288703019) (lf 114363102478478) (lf 134706483585203) (lf 136349643374616))) (node (node (lf 43433863536651) (lf 16443187381) (lf 50033349713947) (lf 3227907)) (node (lf 120407060603019) (lf 68723570860077) (lf 63229100089443) (lf 3293509)) (node (lf 127005338443943) (lf 50033081294923) (lf 68727060930637) (lf 3506547)) (node (lf 1360113478899417102) (lf 132506252353743) (lf 139104664576213) (lf 105565330604086))) (node (node (lf 10134659219) (lf 35737953558553) (lf 53332555817037) (lf 3473695)) (node (lf 720662262378037388) (lf 11806492703664571285536) (lf 128108608413863) (lf 3359063)) (node (lf 11879653543) (lf 981897982156300426) (lf 1135037413930401964) (lf 3383707)) (node (lf 62125695688745) (lf 133605361361107) (lf 136355684073654) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21763c782010f29 0xc6242fc3cd0755 0xd241df486186a2 0x1dfc33c48638786) (w 0x1a72432c6cd0cf3 0x142c41e48678ede 0x1dfc3664869906a 0x21b6068811090d7)) (q (w 0x21be4188801024a 0x1b52438c04700dd 0x1dbc33e46d58ce2 0x19bc36948738e62) (w 0x1db243ac6810602 0x21e636888778ede 0x1d3a43dc3010c16 0x1fda43ec76d0ede))) (q (q (w 0x1dbc38f487f81a2 0x494264476d8eda 0x220e28586089103 0x221641480d10ff1) (w 0x190a443c6790e35 0x1dac339c6730efa 0x222e3bf876a9113 0x1df2446c77f0e35)) (q (w 0x223e321871b0efe 0x1dfc35e48918992 0x1cce33687328d7b 0x2224441489389f2) (w 0x222e44586ac912b 0x14d244bc37708e1 0xe4c430489986a6 0x1d3244ec3c11137)))) (q (q (q (w 0x22863be889f8efe 0x1d12341c6710d05 0x159c34488a38ed2 0x159c45186dc914b) (w 0x6bc0fa45678622 0x229e0a781dc9147 0x1832454c2010601 0x1e1c32148899112)) (q (w 0x22b6340866f1157 0x22be34f87530cfd 0xf02458c2d70fa5 0x5fc0b748b38636) (w 0x44a45ac1f103ea 0x22741e148b781a2 0x22e60cd81de913b 0x164a45dc1250f35))) (q (q (w 0x90400448bd8c0e 0x23061408266917f 0xd2419c83d90631 0x7c4024854c8673) (w 0x231645781129187 0x2052463c1cb0c75 0x232640388090936 0x226a465c56b0b39)) (q (w 0x11d426a84d70826 0x1da436e48cd88ee 0x23462b58548919f 0x1c72469c2a10285) (w 0x136238ec7790ef6 0x1c8c39048d587be 0x1bc246cc6d311af 0x113431046f18ea6))))) (q (q (q (q (w 0x237610a830c91b7 0x1bca46fc3e309b1 0x238635086f38e46 0x22335c66b0d61) (w 0x1c2a471c0d901ba 0x239638d870b8efe 0x1afa473c66f0d85 0x23a633d86bf8ef6)) (q (w 0x1fda473c8e70e25 0x20fa475c7f10cae 0x195c40348ed8c96 0x1c2c3bb48ef904e) (w 0xc4433486e08e17 0xf6c18c48f18d1e 0x136425684a911e7 0x126447948f589aa))) (q (q (w 0x1e0e3c1864291ef 0xc6425683d709ad 0x23e647a844b088a 0x23ee25684a90631) (w 0x23f631f81cd0615 0x11da47fc2a711a5 0x1a7a480c4a306e2 0x1c07549038cda)) (q (w 0xf5c18c40eb81da 0x1ab63bf86ac81db 0x19bc35949058d9a 0x2426340826b120f) (w 0x19f4381c76f0e05 0x1bfa486c42b1217 0x19ac33e46ff8efe 0x244604380ac921f)))) (q (q (q (w 0x190c34f87530f09 0x1a8a489c1e10d3f 0x82418546a38ce2 0x245e2518318922b) (w 0x24663f284370fd9 0x1de248dc6ff0e35 0x19bc340491d8ef6 0x2024140883c8d03)) (q (w 0x1dd4343491f8fca 0x131a35cc13b0d72 0x50a337c66f0e42 0x198c35349218412) (w 0xc42331c68b046a 0xa9c0a149238db2 0x4ec334868e924b 0x1a3e10689208cd3))) (q (q (w 0x7ba490c1ad0011 0x6bc2a64927835e 0x24ae10883069253 0x1bb2452c8a50275) (w 0x23ea376c71b0efe 0x1dec386492d87c6 0x204a498c701125f 0x20f2499c64d0caa)) (q (w 0x20f249ac6490c8a 0x204a49bc64d0ca6 0x20f249cc8090c9e 0x24e649c86570ca2) (w 0xc2a358c8670d61 0x12403748678426 0xc6249dc3c10776 0x24f626b83bb072a)))))) (q (q (q (q (q (w 0x24f249fc90d0229 0x5940fa493d87ae 0x21141fa88289283 0xb6416b87d89287) (w 0xbfc435877c928b 0x251e175886b8c86 0x25263fc82d70f9d 0x252e40383f51021)) (q (w 0x82c2d081cb03dd 0x142c27b494d87be 0x21d643a8114929f 0x282148c6b90521) (w 0x3ee040842301f6 0x209a4a8c4df106d 0x7c24a9c7cd018a 0x4524aac06b035a))) (q (q (w 0x25660f08957915e 0x14ca19cc3390b45 0x256e2d0859f06a6 0x25760ad820d03e5) (w 0x257e3fc80c30f9d 0x4523c3c7230f0d 0x193c4294961915a 0xb2249bc9371072)) (q (w 0xd5c2d14963846e 0x19b43a8496586a2 0x20fc24488268cdb 0x1dfc39c47518f9a) (w 0x259e19983c08eff 0x25a6170819b0585 0x25ae09e81410561 0xb24166808d0489)))) (q (q (q (w 0x1d6e3b7875a92db 0xe4c1c146c18d82 0x1ce24b7c3c10786 0xe742bf4739913e) (w 0x63444fc5a30b3e 0x25ce29985a292e3 0x256c2bf8313073a 0x14f24b8c97112eb)) (q (w 0xe541c049778e72 0xb2a4bcc47508f2 0x61410b497b847a 0x5ae0c0816a92fb) (w 0x25fe3f1814f1051 0x26063ac877b0d5d 0x14fa4c1c76b0c1d 0xf141e047398e72))) (q (q (w 0x261e12b82ca930b 0x50a4c4c1c90285 0x7d40d2898b830a 0x1dcc32c498d83e6) (w 0x4ec0008685131f 0x6760ca819d1323 0x9a24c9c77b0eb1 0x66c0f149819302)) (q (w 0x1d643bd872e932b 0x1d6603580088e5f 0x265e42682811019 0x196632d86590001) (w 0xc1a32dc3490675 0xf024ccc1b90392 0x172c2d9499b8042 0x9ac445860e933b))))) (q (q (q (q (w 0xf0c32d83be933f 0x26860e481ba8cb7 0x7ca4d1c77b0d35 0x1efa4d2c1f51342) (w 0xc1a4d3c27f0502 0x66c3ed49a9842a 0xf7418c47db9002 0x19c633886c49357)) (q (w 0x13e2362c5cb0c61 0x1342a849ad829e 0xddc1e149af8096 0x16841a983e49363) (w 0x1242a843e58b3e 0xa0418049b3808e 0x26de2b5854a936b 0x7ca4dcc5c90c71))) (q (q (w 0x6bc0f849bb8046 0x26fe2e4863c937b 0x5b24e0c56b0c71 0x17cc27449c382fe) (w 0x17f427449c58bea 0x127c48b49c78bf6 0x17ba4e4c471122f 0x154c4dc49cb883a)) (q (w 0x38c23a49b98b5e 0x1cfe3a9873e939b 0x1d4e0e581cd03e1 0x7d24e7c17f03e1) (w 0x8b416049d18096 0x27560cd853e93a7 0x1abc4ebc77b0e75 0x27662e4863a8d5f)))) (q (q (q (w 0xc1a4edc4170809 0xf741e049dd8532 0x278612d824493bf 0x15024f1c5990af9) (w 0x19c415f49e589be 0x27a628f859c93cf 0x18fa39dc9a30e75 0x1dcc37349a38842)) (q (w 0x27ae2e588248dcf 0x136447bc49711ed 0xf7c26949ed89aa 0x27c60fb859093df) (w 0x1e824f9c2010f41 0x155431949f590ba 0x27e6142881293ef 0x1cc24fdc5550b21))) (q (q (w 0x126418c47318ede 0x27f617087c68edf 0x87a4ffc41b0631 0x6242994a018282) (w 0x772501c59d0b42 0x112418c4a058d62 0x28261a58318940f 0x1dba505c3290339)) (q (w 0x10f4306476f892e 0x87409e821a941b 0x202c26f880c8437 0x26e64dc853a843b) (w 0x14fa507c1b103e9 0xf6c0764a118e7e 0x28561ef83ba9427 0x4fc0a082190615))))))) (q (q (q (q (q (q (w 0x44c786d8942f 0x8ac4c846d98622 0x614158498f8446 0xc6250cc30b0612) (w 0xe6c26a4a1b87c6 0xc5c2298a1d89b2 0x23c409d4a1f8626 0x135c1a884d491e3)) (q (w 0x288e20e86389443 0x9b2512c1890431 0x195c40a4a05940a 0x1c8c3aa4a278c92) (w 0x11400d80089453 0x28b61bb83ba9457 0x4ea517c49b0c79 0xa5434746638cc6))) (q (q (w 0x28ce3bd867a9463 0x131251ac5cb1111 0x24bc3c0488f911e 0x28e63218461146f) (w 0x1b6251dc6490902 0xe0251ec35f06ca 0x28fe23a8471009a 0x2906134890f0229)) (q (w 0x290e32582eb05f9 0x291612d85bf0bdd 0x15fa523c3e709a5 0xaf42da4a49873e) (w 0x155429d4a4b8a82 0x293e28e85a2949b 0x246e215891b0991 0x1c32528c1290611)))) (q (q (q (w 0x233c37b470d9466 0x1b621e9c3d30622 0xc6237bc3f707da 0x281a467c44b088a) (w 0xf8450d4a078886 0xd8c06284649437 0x16740e68a489467 0x96c1644a538b46)) (q (w 0x295e44384c894ab 0x119252cc0c30221 0x273c0fa4a5b8902 0xf0400d893a939f) (w 0x13402283be94bb 0x29862b8854894bf 0x28a43904a6386e6 0x14341e8858c8e43))) (q (q (w 0x9a448387068a1b 0x243e4878268920f 0x50a514c56f0285 0x242c08a4a658552) (w 0x295c0884a678852 0x2436486811094d3 0x1c1a535c3cb0991 0x1e1e21586430f0e)) (q (w 0x6d2536c7810c85 0x12044474a6f8396 0x1de43bd878094e3 0x18b43bdc6430ef3) (w 0x1b8637083108f03 0x23e2539c2990285 0x72c2a84a75825e 0x22342604a778b02))))) (q (q (q (q (w 0x1c8c383477d8efa 0x223633887888e0f 0x1ad253cc643058a 0x9a43c486b58dae) (w 0x29ee14286d78c86 0x29f61df801d0775 0x1de632187790c5d 0xc2253fc3df14f9)) (q (w 0x1ad41364a81825e 0xeec53e833a9507 0xe7c1ce84d2950b 0x22864508642950f) (w 0x176436f87190ec9 0x142c2794a898622 0x1c7c38184289517 0x2a3612b81428e3f))) (q (q (w 0xf0236ec6dd0621 0x177431c4a8f8036 0x2a4e06882c49523 0x284c54ac3731509) (w 0x12642384a978632 0x3442324a9986ea 0x2a7601b836e9537 0x159a36fc6df0621)) (q (w 0x1db43044567838a 0x175e3b285d6953f 0x13cc27c81770a35 0x1df63be864282ef) (w 0x1c4a550c3ed1479 0x39423c47138e46 0x223644686428e47 0xdfa551c31707cd)))) (q (q (q (w 0x2a962a58549009e 0x50a446c88d0581 0x28dc2314aa78426 0x106c26c4a378c86) (w 0x125c44b4aa989ae 0x2ab6284859e9557 0x217a557c3250755 0x14742ce4ab1864a)) (q (w 0x291e20a8a469567 0x220a4fac2f113e9 0x195c44048838c9a 0x24f6189893c9103) (w 0x24a3c64b128d 0x199c00046658cca 0x197632e80008ccf 0x232fc65f0001))) (q (q (w 0x1a1409d40018cc2 0x1a16343813a8cc3 0x4ea343c6890275 0x1a3409d46898d16) (w 0xc4636d83108277 0x190a345c7890c85 0x1dcc39346438f0a 0x1a463b986908d1b)) (q (w 0x197234bc7730d2d 0x1dd4342465d8eea 0xc463ba83108d0b 0x1a1a32fc7690cbd) (w 0x1da436e46878ed2 0x1b763a587288db7 0x237cc74b0df1 0x1d2c34440018e96)))))) (q (q (q (q (q (w 0x1b9638c86e48d13 0x1b7a332c7190cc9 0x1b2c35546df8e32 0x199e36586668d57) (w 0x278a365c4171489 0x19245384719873a 0x10ec21986de8e4f 0x1d2e381842c8e53)) (q (w 0xd8c55747698f06 0x73409e89728ee7 0xbcc30547758afe 0x24743b5858f0c5e) (w 0x190c53686730cda 0x1e2616b82fc8f0b 0x23c24b9c39f0b41 0x144c47849e3868a))) (q (q (w 0x12c0dc4a458a22 0x2abe04782ca94e3 0x164255ac6730d99 0x8540a14ab79142) (w 0x2aee33286a89573 0x2a1255ec2131571 0x3140884abf86e2 0x2b0e2ba8a029583)) (q (w 0xe0a562c5770285 0x2b1e1e083bb0092 0x16742d181cd0afd 0x2b2e17486689593) (w 0x2b36193831d0db1 0x1642567c92f14d9 0x199c3964ad18cda 0x6e256ac4e315a7)))) (q (q (q (w 0x2ad41804ad7808e 0xc0443c860e95b3 0x16842ce81f70a12 0x1bf633386fc90f3) (w 0xc2c15382a1154d 0x9dc1834adb8612 0x2ade2aa8ab695bb 0x11c256fc5750c7d)) (q (w 0x22b40884ae18726 0x2b960fb830a95c7 0xc22385c70b08c5 0xa8c5324ae784ee) (w 0x2ba655a82fc94cb 0xb84063870b0c61 0xc19d83c08e17 0x2bb61c18aeb8092))) (q (q (w 0x16ac3184aef950a 0x27c62a989f095e3 0x1602579c4170c79 0x29dc2a44af58396) (w 0xc9c18e8a3c94ef 0x2be62b58aa495ef 0x1d1e2b286df0e8d 0x1cfc3824afb838e)) (q (w 0xc9426f84270a76 0x22ca57ec3f506c6 0x22459c42b00b2 0x29f40044aff814a) (w 0x2da580c46f14be 0x1a94103402d805a 0x122438542078d0a 0x15842af88f08d4b))))) (q (q (q (q (w 0x2c0e450858c8e17 0x11d2582c5e30c79 0x178c31c4b07817a 0x2c2e1bb8a769613) (w 0x2c36062848908c5 0x2c3e05e82210595 0xc2418581850431 0x2c4e14d8a509623)) (q (w 0x28e258ac3950a91 0x18c36c4a3986c6 0x2c661e6877c962f 0x12ce25984b50631) (w 0x1d2225ac9250619 0x106c51149258cd2 0x2c6e2aa862c9447 0x16c22b2c7450ac9))) (q (q (w 0xd242ce4b1d89c2 0xd4c2cf4b1f869a 0x94c2ec4b218b42 0xeaa2ecc6090c1e) (w 0x1252591c38d0712 0x138224ac6db0e2e 0xdd42a447178e56 0x2a741d54b258ada)) (q (w 0x4a456d4a9d8762 0x164c1c8856695b7 0x14ea2b3c50b0b1a 0x1cda593c3910712) (w 0x172c58d4b298cd2 0x2cae12d81429637 0xb2a596c69502ad 0x16fc1654b2f88da)))) (q (q (q (w 0x19945964b318c7a 0x1c7e38f84c4965b 0xb2a599c5b70a95 0xd5c4654b3581c2) (w 0x3741664b3786a2 0x101259dc1b31673 0x2a6459ec477011e 0x2cfe18b849906ea)) (q (w 0x21aa5a0ca1b09ad 0xc942134b4385b2 0x18163028630968b 0x29c2557c091155d) (w 0xbea5a3c2cb0392 0x174c385828d040a 0x2d2631986310baa 0x16325a5c5450b8d))) (q (q (w 0x2d3e1e48b4d8abe 0x2d46189851f1591 0x23c5a9c38108ed 0x2d5651f8405000e) (w 0x232c552851f09d1 0x1fc0504b578ad6 0x222203fc0b90176 0x128418c40bb937e)) (q (w 0xe7c57a4b59894a 0x68257ac5490aa2 0x6860df86870d32 0x1a6654e86e71245) (w 0xc22337c66f1155 0x15d431c4b5b8556 0xfac1ae89b896bb 0x11c24dcc47508ee)))))))) (q (q (q (q (q (q (q (w 0xfe42164b5f87d6 0x2d8e2b6854896c3 0xc625b2c5270631 0x2182223c44f088e) (w 0x1672227c41b0736 0x2cf423848618ada 0x2d9e1568142967b 0x29825b4c2d905f9)) (q (w 0x15cc31f4a6186ea 0x2db62f2863c96d7 0x1baa5b7c0e30011 0x2a7402e80630cce) (w 0x2a761928b610762 0x2dc63c1875b0b5d 0x50a4bdc97b0011 0x286c4654b738bca))) (q (q (w 0x2dde11e800896eb 0x19825bcc2370285 0xfd45a24b7b85aa 0x218650d886096fb) (w 0x11c25bfc5530c75 0xc625c0c39f072e 0x15dc31d4b838736 0xc642ba8a90970b)) (q (w 0x1982548c3ff122e 0xc5c59e4b878d1a 0x2a125c4cb0b15ea 0x225a5c5c3bb0696) (w 0xdc459e4b8d8826 0xc3e187832a971f 0xdb649186e706d9 0x16bc2da824f0bb5)))) (q (q (q (w 0x2e462f183188dcf 0x225a5c9c5730c75 0xc625cac421082e 0xc5c5c74b97960a) (w 0x245c58483189733 0x2e261bb8b889613 0x18fa5cdcb5908ed 0xefa5cec3190ae2)) (q (w 0xdec2a88b9f808e 0x2e3620d8b8c9743 0x2c025b1c37316c5 0xddc44b8477011e) (w 0x1db63b684c49603 0x12da188c3110dc5 0x8143344ba3862a 0x52c27a4ba58406))) (q (q (w 0x3940044ba78a26 0xefa5d5c0e31753 0x1b7c2eb4bad86ba 0x2ebe1ca89fe8baf) (w 0x18b412a840f0bad 0x38c23c440f8c66 0xe5c2ce45d78802 0x26ae1ec89aa9763)) (q (w 0xc641ee85271591 0x2a561898a949767 0x15ac59b8a230631 0x1dd61cb8774976b) (w 0x280a5dbcbb11591 0x1c3408b47758eea 0x2eee06884651773 0x2ef632f867500d1))))) (q (q (q (q (w 0x1d925dfc2210b69 0x1c8426447658dbe 0x67e0cf85408e43 0x5a254fca9f0991) (w 0xc5c2be4bc182fe 0x183c2c583009787 0x235c43b86cd0992 0x162e45587830ce6)) (q (w 0x164a5e2c3f50851 0x22fc1654bc78a16 0x299e1fa8a669793 0x2f2e23089310859) (w 0x2f3650384991679 0x2b1a5cec8fb1739 0x2cdc5634bcf8696 0x23ea5e8c3130696))) (q (q (w 0x2f4e26c84d70892 0x18ea5eac5e10c79 0x19c41614bd78bc2 0xc641cf859c8587) (w 0x2f6e2bb8a6497b3 0x281a5eec0910809 0x126c4f74bdf87ae 0x18e430e859c97c3)) (q (w 0x73431d461d8aea 0x4fc0a0821897c7 0x17542e9870a97cb 0xe661cc805497cf) (w 0x153a5f4c0c708c5 0x1a5c0d1454f8b7a 0x6b416645bd8cc2 0x2fb614787ec97d7)))) (q (q (q (w 0x1c2a5f7c1af05a1 0x199a5f8c5150a2e 0xbf25f9c0c9019a 0x18c25fac28905ca) (w 0x2fde17282fd04a6 0x2fe60fc81fd0cc1 0x2fee06580cf0cc9 0x2ff625784ab0631)) (q (w 0xa1c17e4bff89a6 0x7f409d4c0185a6 0x12a431f4c0383f2 0x301e07082cc980b) (w 0x7a600d81e91781 0xb325e0c21103dd 0x166c0f94c09835e 0x1ac1e14c0b89fa))) (q (q (w 0x303e01181f4981b 0x304623b808f08e1 0x21862218861140d 0x304e20d841308e9) (w 0x305627385c70bfd 0x118260bca2108a5 0xb22472c4c511ca 0xe5c1bf4c198476)) (q (w 0x115260dc5510a96 0x1762228c451062a 0x2cc423a44558eca 0xc223b2c4a701c2) (w 0x9041654b318542 0xf041ca8a08983b 0x14140b74a09877e 0x30860e6863e983f)))))) (q (q (q (q (q (w 0xb22611c18302dd 0x44a612c2cd011a 0x105c2f74c27818a 0x1bc1df45b98b72) (w 0x30ae48b84749853 0xeea616c06d0011 0x1cbc2d74c2f87ba 0x30c634386e88e5f)) (q (w 0x30ce09e820b12b5 0x11e423b84151705 0x30d60e581429707 0x264261bc55d0c5d) (w 0x2b4c2724c398382 0x1544537854895a7 0x30ee39d853e94df 0xf0c1df83491705))) (q (q (w 0x5440a48990987b 0x1b0636085b282a3 0x198261fc22d0b65 0x264c2d946978d2e) (w 0x310e35181dc9883 0xc1a622c22d04cd 0x61c05b4c478426 0x25164a287929893)) (q (w 0x1c8c202841508ed 0x31360e6857c9897 0x20d2627c4150809 0xcbc4ef4c51829e) (w 0xc641ff8c2a93bf 0x2b241a683c098a7 0x2bcc6154c5587ba 0xafa24fc315093e)))) (q (q (q (w 0x284a16ec22305ba 0x30ae26a84d90956 0x14f262bc57b0c7d 0xcb447d4c5989be) (w 0x31765ef84d698b7 0xcea62fc4df1055 0xd2c19d4c61869a 0x319626f85b098c7)) (q (w 0x1542633c5270b39 0x1e5a634c54b072e 0xc941d84c6b80ce 0x1a7e34f81e298db) (w 0x201a637c06712c1 0x31443f24c718e4e 0x1fcc06187c898a3 0x1ff406187d298e7))) (q (q (w 0x31de24984c498eb 0x1e5263cc56f0a95 0x3e425c4c7b9176 0xeba63ec4d309b2) (w 0x8044024c7f879a 0x279e4f3868a9903 0x19c4024c8385b2 0x7c451581ee990b)) (q (w 0x321e0d281429457 0x28aa644c9210599 0x694645c2cd184a 0x18ec21085ee991b) (w 0xfd42e586a4991f 0x1db63b6860c8d4b 0xb22648c09108f1 0x32560d58c9384de))))) (q (q (q (q (w 0x306a64bc3251015 0x6040f74c99938e 0x32760a18c9b830a 0x323e2b98c8f16d5) (w 0x17ba201c4150805 0x69c4d249a39346 0x15dc6194c9f83ea 0x328e1d080549943)) (q (w 0x17b2652c2570591 0x120c3ec45ed9346 0x15bc4ad49a38902 0x32a60d2878e994f) (w 0x168a655c2950285 0x15ac2cf4cad9436 0x32c64c38142995f 0x20ca655c2991955))) (q (q (w 0x268e4d187cb0926 0x1e8a4f5c9eb1041 0x2622659c7a70b96 0x177431d4cb5830a) (w 0x32e626f87e6996f 0x6bc65dc39f0af9 0x329465ec63d0c76 0x6bc60d4cbf84be)) (q (w 0x33060d785509837 0x12e2661c5f91829 0x1d42662c313062a 0xaa418647519346) (w 0x18ec65d863c998f 0x1352664c25f1977 0x333623d8ccb885e 0x100a65fccbf0611)))) (q (q (q (w 0x50a201c5c708d6 0x333e107846b8416 0xe6c47d8917096d 0x3232668c4210966) (w 0x69c63c4cd3839a 0x9441c689e299ab 0x18b42c681c302f2 0x278e323858f0c5e)) (q (w 0x131a66bc3c509b1 0x11c0dd4cd9879a 0x4f464d8cdb83e6 0x163a66ec1850302) (w 0x33861008cdf8a16 0x2d4618a8a1b16a1 0x1692671c56b0c7d 0x334431f4ce58a4e))) (q (q (w 0x14742cf4cd18c76 0x339e02680e68a3b 0xc1a674c5e50c75 0x286c2694ceb8552) (w 0x33be2b5863a99db 0x1192678c6a30e11 0x38423a4cf386c6 0x1cbe39784f299eb)) (q (w 0x2c0e32385551605 0x14f267bc3570a69 0xdf40044cf98336 0x238647081e099f7) (w 0xefa291c5230631 0x30440044cfd86ee 0x20fc327885a99ff 0x23b44044935926a))))))) (q (q (q (q (q (q (w 0x224c32148ed944e 0xfd45e5489389be 0x200421e87ac944f 0x1fb421e87aa9797) (w 0x10dc21e87b49a03 0x1efc21c883c9a07 0xa641864d059a06 0xc545514d07841a)) (q (w 0x34261b1884e9547 0x1ee2685c74d0b19 0xc1a686c8370872 0x34460a18d0f8412) (w 0x1362023c04703dd 0x230a689c31906aa 0x11c0f948c38362 0x18fc0208ca2808f))) (q (q (w 0x237a651c1030212 0x31aa68ac313119e 0x60c0f94d1787be 0xc4c62a4d198312) (w 0xc4c1c1886298ab 0x3476294889e9a37 0x2b1a68fc11b0221 0xd5c1898a53094e)) (q (w 0x348e24e88cc9a43 0x199a614ca7d1851 0x152692c6e100b6 0x10608181090082) (w 0x1c62693c5e90631 0x10c1cc4719839a 0xe660948b308087 0x2d6a60fc023183d)))) (q (q (q (w 0x191c4fd4d298252 0x34ae1ee8c6693f7 0x27da362c6450d89 0xd445e849f78c8e) (w 0x2fd63228bf497a3 0x323a66cc65319b1 0x19346704c8f8282 0x24f618b893c99c3)) (q (w 0x32fa504c41b1411 0x4f46534cbf8282 0x347609e8d1c994f 0x28d244ac64d1129) (w 0xc4c55f4a358c8a 0x2c663298b18957f 0x2a7a5fbc64b17ed 0x110c5e64a9f8c9e))) (q (q (w 0x1e163228784979b 0x1d243cc65110f1 0x2aa039c0730006 0x143203ac0a9000a) (w 0x191c5a740a98ca6 0x14363268b1a8157 0x2d5a58dc44f1411 0x192c5a14b4f8626)) (q (w 0x2d5e3258c829687 0x21aa2b3c64d0acd 0x72c2be4c8385ae 0x140c2e084e89a5b) (w 0x34be4b583068a07 0x34c6026846d0705 0x34ce41f811f0fb1 0x39e001800501cd))))) (q (q (q (q (w 0x30f269ac4df09e9 0x13fc6114d3786ee 0xa5418344ff8046 0x34ee0e581ba9a73) (w 0x14ca69ec547009e 0x11c69d4d3f8bee 0x34e40a14d3b83de 0x13de19284f69a83)) (q (w 0x350e02c814503e5 0x2122619c5fd1865 0x256a6a2c825064a 0xcea6a3c16502b6) (w 0x13c32d4d499a36 0x35360f8878e9a97 0x216a6a7c04b1455 0x13626a8c8490a16))) (q (q (w 0x27fe50f84d713fe 0x1e726a9c4830f31 0xc5c5234d558a16 0xf145804a47862a) (w 0x152402781b49aaf 0x1a4c0aa41b58a96 0x2ca6594851882ab 0x1b124cdc06d1335)) (q (w 0xddc4314d5985c2 0x152c63485809ab7 0x211428588569abb 0xc1bd865a908b) (w 0x35865e288269abf 0xd8c2334d639076 0x359e1b185409acb 0xc2a6b4c1af1915)))) (q (q (q (w 0xf7c0994d6b8422 0x35be06c80089adb 0xb2a6b8c3b50a91 0x29c41654d73810e) (w 0x9d26bac14112c6 0x35de002808702da 0x15ac6bcc49b0c7d 0x35f610a89dc9af7)) (q (w 0x2e162bb85ed1709 0xb226bfc27103dd 0x258c0a14d818322 0x21542e588509b07) (w 0x258c0f283069b0b 0x1b1e34486c69b0f 0x26ee03689bb0785 0x3626154820d060d))) (q (q (w 0x3094166804d01d1 0x36362688b8a9b17 0xb2a6c7c50b0c15 0x199a648c0e31922) (w 0x11da060c0c1017e 0x2e943704d9181c2 0x33260a08cc89b27 0x11426cac5ed0c75)) (q (w 0x10f45e24451899a 0x97c696863a9b2f 0x63429a82b10626 0x36545e185ee9b33) (w 0x366e12f8bc39976 0x9d26cec46d1b15 0x7346ca4d9f8032 0x7342a54da19786)))))) (q (q (q (q (q (w 0xd7423c4da39aba 0x19143bd86c49b4b 0x36a60718a2a9b4f 0x1c2c5f8843b0c11) (w 0x4bc1864dab8c8a 0x10f44cf4dad854e 0x8b4134499f850a 0x32766528c9c9b5f)) (q (w 0x36c645586f30765 0x2f41f586c10589 0x1f82360c47708e2 0x16826d9c81b029e) (w 0x53c3ce4db599a2 0x1f2a6dcc7911b6f 0x44c45b8dbb8186 0x66c61d88b89b7b))) (q (q (w 0x255e4ab81de9877 0xb343ff8a670fe9 0x1e7c4ab81910336 0x3e4690878f18d6) (w 0xc641a58133094e 0x111c503863d0836 0x165c31085f3085e 0x18ec2b585750e32)) (q (w 0x7dc49583090232 0x84c4d48b73060e 0x66c3cf49a9860e 0x348626f882896e7) (w 0x36fe40c8363104d 0x26a26ddc0d11b75 0x26a430a863b17b6 0x33e435782669353)))) (q (q (q (w 0x1abe11684df029e 0x1f943d5843914cd 0x22425edca410fc6 0x6ec0f84dc18c9e) (w 0x1f126e1c0030036 0x370c0b74dc5818a 0x371e091879a9b87 0x37262a9835d0a7d)) (q (w 0x211a621cc430d15 0x1b626e5c7ed029e 0xcfc03d8409071a 0xc9403383b29b9b) (w 0x77401a8c389b9f 0x9dc1824c3983c2 0x374e0618d1e9ba3 0xbf26eac20105fd))) (q (q (w 0x9b26ebc27f0242 0xe842c04dd98456 0x5d4129813a9bb7 0x23b42f289389bbb) (w 0x377e033881891db 0x358a6f0c06712b1 0xfd461f4de38e0e 0xc941b18840987f)) (q (w 0x203a6f2c3b1075e 0x210242ec9f310ba 0x78445c87e9029e 0x195432888529bcf) (w 0x37ae2aa8cf89bd3 0x2b626f6c4af119d 0xa945b34def8502 0x37c620e845296cf))))) (q (q (q (q (w 0x1b7a6f9c15d03e5 0xb945654df58916 0x2d361e78b4c9597 0x1b820d1c0350345) (w 0x15426fbc48f0916 0x68c0f04df986fa 0x110453541a383ba 0x37d62478df494d7)) (q (w 0x2ca26fdc72b09c5 0x340ac4b2982fa 0x18ba0acc1dd03be 0xb2a301c58f0c06) (w 0x18a42c74dfd81b2 0x16467e46298c16 0x198434881589bff 0x1a4602c8bac82b3))) (q (q (w 0x30425d6c73f0a79 0x11043854e0186ee 0xf1453e4e03887e 0x1b40b181f29c0b) (w 0x38261bb8a7c9c0f 0x19623a3c1c50e8d 0xddc53f4e0b819a 0x159634385649c1b)) (q (w 0x2eca161c2c30d15 0x4945744687957e 0x15b41b9854c9767 0x384602c81f29c1f) (w 0x384e24e812d1199 0x2afa70ac25d0081 0x233c4f64e1787ae 0x12645c74e19825e)))) (q (q (q (w 0x9740814b8f862e 0xf5c4674e1b8612 0x387e12b892a9c3b 0x364a710c521195d) (w 0x1c345194d93879e 0x308e00d8c229c47 0x134a712c39d119d 0x102c2ed4e279426)) (q (w 0x176e2938cac8817 0x38a65a0844309a9 0x18f2715cd051111 0xa845404e2d8bba) (w 0x6346578cdc8543 0x32be3268d8e9503 0x13d427c83430a35 0x25941cf83188a37))) (q (q (w 0x8ac53c4e2f8b42 0x51c4c84e318192 0x33416f826d029a 0xb747188a79057e) (w 0x38c634586710d6a 0x1984705c0c91c15 0x1cb46ee8b1c9c67 0xa8c184472d8cca)) (q (w 0x279e0cd89e6963b 0x136271aca0711bd 0x12bc5098e37940e 0x12bc5034e398956) (w 0x26aa71dc4d709b2 0x102c2da4e3d8bc6 0x1d9c270840b8b62 0x38fe33086690d1a))))))))) (q (q (q (q (q (q (q (q (w 0x3906030805b0cc9 0x1462721c19303b9 0x71c2c8858f068e 0x15ac2d045198386) (w 0x38be20d8e2e9c8b 0x23e2e3808f0805 0x135c26a8e250c7d 0xf7c2d144038936)) (q (w 0x391e47d84d49c4b 0x30f2724c06317e5 0x392e2a889b30096 0x1532726c19b02b1) (w 0x2d92727c1c9039a 0x15e62d085a30af2 0xeaa5b2c19b057d 0x1b841b7831f0796))) (q (q (w 0x83c540436f8dd6 0x2a0612f863a8dd7 0x137c2da4e518286 0x16845908cd09ca7) (w 0x249649285689cab 0xef272bc38b0ad1 0x1d242b443bd86ba 0x275c2a04e598716)) (q (w 0x397626f8e5b94da 0x397e33487370a35 0xe44730c1c50ac9 0x39961008b429cc7) (w 0xc62733ce411805 0xd8c4ea452b8a56 0x1a46348853e93ab 0x39a63ea85cb0fb1)))) (q (q (q (w 0x1f0a638cc711029 0xfd44ce4e6b8502 0x8d655d82349cdb 0x2aee42d84811061) (w 0x35a59cc1ad1671 0x78a06bc65f0cee 0x7ca33bc115115e 0x6bc3c748af80da)) (q (w 0x39c60f9878e9cdf 0x7dc02c814503b2 0x8d603c82349ce7 0x1e6273ac58f0f41) (w 0x7bc3c74e778902 0x39ee48781109cf3 0x934176c6c705d9 0x39f619289ac8d8f))) (q (q (w 0x35a73fc2790cc1 0x246a740c05d00c6 0x246e18e84350796 0x452741c06d03e9) (w 0x10dc3d24e8580b2 0x1e9a744c4c51d0f 0x3a26744878d0926 0x3a2e3cb83cd0f41)) (q (w 0x2fea746c68f0f1d 0x8ec3d14bfb80c2 0x2486490878e9d1f 0x1eaa748c6471071) (w 0x1eba3d5c9a717da 0x4524d3c9a713f2 0x80443549f980ce 0x2286450859297db))))) (q (q (q (q (w 0x3a4e3cd86570f29 0x3492489c14f1225 0xfec203838700c2 0x1a0c2318465184e) (w 0x1a2c447892f068a 0x3142418a6d0cde 0xfee14087a4868b 0x3496429856b1099)) (q (w 0x3a563d0856b0f3d 0x2b8c383845b0851 0x309222dc8ab111e 0x3a5e12280070372) (w 0x1e4274cce8b1121 0x19fa74dc7a50502 0x39dc3d34ad195a2 0x1f4c17588549cef))) (q (q (w 0x3a7e7118c269d3b 0x1236248848d0dc1 0x1e6a248c0d115c5 0x23846364ea18cae) (w 0x75c45b48e1829e 0x22ac5a182c30d02 0x2fe2751c0d105b2 0x32c36c4ea59c16)) (q (w 0x3aa63408c269d4f 0x18b4318838f15f5 0x2416482826a95f7 0xc02755c3410655) (w 0x24160928657120a 0x3ab6001800501d1 0x3ba757cacb1bed 0x1fba077c003000a)))) (q (q (q (w 0x3443c94eb18e4e 0x3ad606887dc9d67 0x40275bc57d0c7d 0x2ca04cc4a10132) (w 0x1f6c4264097812e 0x19441008dee8167 0x1f6e11e8dfc8943 0x2fb26fec64b1d45)) (q (w 0x8b44464bed8caa 0x13de0a784f69d47 0x207a75cc23b0595 0x1f5a75dc81d0aaa) (w 0xa044114e6b9cd6 0x9e43344ebd8fc2 0x3b06253863e9d7f 0x3b0e11683f50b69))) (q (q (w 0x1992762c5f30f45 0xa4a069c0d301aa 0x88413640d58d72 0xfbc36c46b98592) (w 0x3b1e08f87c687df 0x28ca549c19b1525 0xda42334a338906 0x28cc3e24ec9819e)) (q (w 0x53c69a4a338ff6 0x3b3655c8bc29d97 0x44a767cb850285 0x3b4e08f8ed18186) (w 0x213c42589a91099 0x1f440338ed29dab 0x36f2769c7fb103a 0x205c3e58067023e)))))) (q (q (q (q (q (w 0x363c4264ed78fea 0x200276cc8411096 0x363e3fc87fd1b1e 0x1e325b9cb730f25) (w 0x193c3d24edb823e 0x1f5c06189689dbb 0x3b5a76fc80110b6 0x192442a4ed7984e)) (q (w 0x66c4254ee18ca6 0x22dc4014ee38ffa 0x12d655c84b49dcb 0x1fca55cc8ff14a1) (w 0x3b5c3e24ee780ce 0x30c3c64ed79b7a 0x3bae6398ae29dd3 0x1e82776cee90f25))) (q (q (w 0x137c67c4eef8b22 0x3bce43381429de3 0x3bd609281230f5d 0x1e2a22dc43908b5) (w 0x30c5714ef78246 0x3bee19288429df3 0x3bf641880d11001 0x25826a9cd530f19)) (q (w 0x31cc0884eff98d6 0x3c0e24987d69e03 0x3c1642a84930fa5 0x216a783c4390f81) (w 0x35b42d04f039e06 0x20940338c269adb 0xa6446e4c278fb2 0x3aee75d882491bb)))) (q (q (q (w 0x1e0c4b087031165 0x3c261bb8a6e9167 0x3bfc785c3c51165 0xc46188832a9dff) (w 0xcae0918eff1121 0x30f277fcf0b1121 0x3baa785c0bd00b2 0x10e41954eeb98de)) (q (w 0x21dc20884548657 0x142c44a83d1071a 0x11566e0888f0f06 0x6d25c2c1411709) (w 0x2e142748f0d8ad6 0x242c4364f0f8bfa 0x26cc6af4f11978a 0x29be1bb8a6f1abf))) (q (q (w 0x2bd2789ce050011 0x171623b84790b8a 0x33d4165849f17b9 0x224224fc0e1094e) (w 0x3b944194bdd879a 0x200c068883299eb 0x3c5643687989dcb 0x1e6278bc0d10f31)) (q (w 0x3c6e0888f199d66 0x1f3a76fcedf1099 0x213a734ce691106 0x44a78ec8030336) (w 0x8dc6ba4f1f98d6 0x1e8465988829aeb 0x19cc3b587a50f3a 0x3c8e0d985509e43))))) (q (q (q (q (w 0x1e924c1c6731305 0x26a47674f259352 0x2f8e5f18cba9d9f 0x91a793c50b1305) (w 0x189c6854f2984b6 0x142c44a8b190ce6 0x148444f4d0b879a 0x3cb609e82151e57)) (q (w 0x862797c32b0f15 0x31ac76b4f31839a 0x1f1406287f49daf 0x3cd6011816c9e67) (w 0x3cde339871b1d11 0x1c6c5288edb1d11 0x3a262fb8f2f0ce6 0x337a79cc50b1141))) (q (q (w 0x1e9c3cf87a10aaa 0x16a62d488589e77 0x3a2479ec29b0f15 0x2c4c3c54e898656) (w 0x17ec5c24b138656 0x3a6621b8e989e7f 0x29647a0c86d0f95 0x3d162fb87a49e87)) (q (w 0x3c3c74c84371dfd 0x3d143008e8903a6 0x137c4dc4e998bf6 0x44c05e895f1373) (w 0x3b4c6358ed70f46 0x1f544dc87d09da7 0x1f5605e895f0186 0x1e8c1ae819b13c9)))) (q (q (q (w 0x1641df879f0f3a 0x36f43ea81129daf 0x11ec76987931dae 0x10dc4478891078a) (w 0x29b434089d71326 0x3d142fe8e991156 0x3b6c2fd8b131d12 0x10dc7904b139626)) (q (w 0x3b4e46281de9d33 0x2cf274cc6011d31 0xdd618b837515ea 0x152276bc1290609) (w 0x338c074856b08da 0x50c6bb804b1aea 0x311c5bc82c90596 0x3d162fb8d949dff))) (q (q (w 0x13a477f8be51e62 0xc1c0e985fb0bfa 0x2c4c7448f2f14a2 0x362c1bb8f1e9e8f) (w 0x3c7e1668551017a 0x1c6c7a4c4370991 0x362c1bb86791d16 0xc2408c85511e3e)) (q (w 0x3d2646b8f489e3f 0x3a2c63581df0d42 0x16447a487549e97 0x1d541e28c288eab) (w 0x151c0d98f4b0f42 0x154c3d28f1f0322 0x13a42fb8d951b42 0x4fc10a85fb0bfa))))))) (q (q (q (q (q (q (w 0x74c7978a511e8e 0xc2408c830703ee 0xcac79e8b131d12 0x8542748efe8657) (w 0x1ea23aac3070bfa 0x172c44a4b138872 0x34c61ca8d309853 0x21720e7c1cf1bb5)) (q (w 0x26a45c2485d83a6 0x2260448d729bb7 0x2d32454c6551151 0x193466f4b4d8c8e) (w 0x35ce254863c99bf 0x35da523c413148d 0xc542ed4d77811a 0x2ece32b8bb28bb7))) (q (q (w 0xb3209cc1390a31 0x19545a445199b3a 0x29ae3278a6a9693 0x361a6b9c5df1ae5) (w 0x19446f74d87852a 0x2ade3238ab69b3b 0xd121bacb2506e9 0x32540a14345823e)) (q (w 0x219c6558308992b 0x206c4f588829bdf 0xc5c5a94e89903e 0x10564bc8405082a) (w 0x28325a9ccf30f3d 0x36163dd88531b0a 0x1e944148cdf1059 0x354e6a9888e9dff)))) (q (q (q (w 0x349e31e8adf1a4d 0x51413a4f1f922e 0x3cf65f28d389e5f 0xc227a3c1c90371) (w 0x23740a14f49852a 0x3d240a14f4b90ce 0x3d3e2aa88369e9b 0x3c827a8c32b0f35)) (q (w 0x10f43c54f538bfa 0x3d4e3d28f531eab 0x8cc3548e4112c1 0x1e0c3ad85b10496) (w 0x3d5c277842a9eaf 0x2fc06185fd0f3a 0x2224304878d0222 0x32cc3b586830e06))) (q (q (w 0x98c339868b0f06 0x4bc3d28f550f46 0x2fe08c8f51025a 0x2fa277cf550f49) (w 0x10f43e040bf8bf6 0xa6414a8c949eaf 0x3b344ee47558eaa 0x36541668c350396)) (q (w 0x325605e8ae293bb 0x4640e98d7513ba 0x3bb408849dd817e 0x2774766c8ab0d02) (w 0x277608c8f51025a 0xc1c0fb8cdf0f49 0x2f41668c350532 0x1a043a687a10222))))) (q (q (q (q (w 0x3cf445586730f3a 0x2a8a776c55303a6 0x272c2f784d3172a 0x36527acc49b145e) (w 0x1d540e98f3d1dda 0x277408c81d30bfa 0x3b347a8812d017e 0x17ec08c8f51025a)) (q (w 0x2e3c626863e817f 0x17dc05f47558936 0x287c1f389fe817f 0x313624b8a1a93bb) (w 0x35464c18a351aa1 0x2cf2776c29b0611 0x136279ec4d71136 0x3bb47a94f51919e))) (q (q (w 0x46c3c64eed817e 0x37bc7764f538f16 0x11145a04eed817e 0x17dc7764f5b89aa) (w 0x2f1419288289ddb 0x2fc1844f5d8856 0x15cc61a8d829ebf 0x39327b0cd951b42)) (q (w 0x173448185170a16 0x38ac3218983106e 0x50c68281bd191e 0x20f441d88390fee) (w 0x13544e5863c8a2f 0x12a42f78be29c57 0x145c7158143191e 0xcac13b829b03ee)))) (q (q (q (w 0xa641858f6104c6 0x3bb405f8f491ebe 0x17dc05f8f491e96 0x13645e789fe817f) (w 0x145e2aa8cde8657 0xcaa5e7cd551305 0x17ec05f432b943e 0x393621e87b8817f)) (q (w 0x3bb63e780c71051 0x1e3a7a5c49b09ad 0x21f44414f5f841a 0x2fc7af487d99be) (w 0x249e0ad89269ec3 0x3d8614c8f61060d 0x3d8e2aa85cb10f9 0x145a790cd051e41))) (q (q (w 0x20e441b88350e9a 0x7dc74c8673107e 0x3c8228bc7a5060e 0x145e2fe85170536) (w 0x20d26c1c1af1b05 0x20fc41d88391852 0x1fda614cd051d32 0x1a943e64f21886e)) (q (w 0x20fc41d88270fee 0x1a966148a511d32 0x3cdc44881291a05 0x2e243cd81191d16) (w 0x360c3d284e90d4a 0x20ea352c3070412 0x9dc74c883f146a 0x3d84352829b1a0a)))))) (q (q (q (q (q (w 0x1e9405f878f0a2e 0x21c13a45178bfa 0xb2c0f281ad01d2 0x15542d446a58592) (w 0x10a429f85411106 0x1d3c37f877f10ee 0x16a628585930e9a 0x21242aa873913f5)) (q (w 0xf0c1e2835d0b52 0x3a222d4c0211336 0x43c215853f0752 0x1a0c37f877f10ee) (w 0x337c3ab874d0e9e 0x1ce42aa87a68e73 0x1e7c3d085a90f3a 0x15544bb8cde8b53))) (q (q (w 0x1edc3de87c109be 0x10f43dd4739887a 0x9d42d480a68e9f 0x7940f380bd01c6) (w 0x1a9416482cb0322 0x1a3a2d4c1f716f2 0x7dc39c819112c6 0xc0c2d48e4d0e9e)) (q (w 0x21122d4c1190412 0x1eda39cc9831aa2 0x172c3e04757887a 0x142c305843d0f7a) (w 0x1ce66c287390eae 0x1dac2d4830704ee 0x1e3c0968f610ce6 0x1e9405f8517025e)))) (q (q (q (w 0x1fe421e8f628b53 0x1eb440187ff0ffa 0x2964734477f8ff6 0x337c2aa8f5692ef) (w 0x25de4bb8e4d0eae 0x25dc614cc750221 0x22ac3a6876b0d02 0x1ce23bfc77f0ce6)) (q (w 0xc1c13b86730ed6 0x1f5a39cc77f03ee 0x25de400877f9df2 0x4b408c85a90e72) (w 0x35a22d4c517025e 0x1ce63c78d830412 0x1fd41928b890fe5 0x1dac37f8bc50856))) (q (q (w 0x1fe421e85cb1106 0x1eb440187ff0ffa 0x225237fc4e91002 0x340e3d0879d1966) (w 0x1ea43de8d590f81 0xf14269847b087a 0x19cc3a687770b26 0x1d5c3a7842f0a16)) (q (w 0x35fa3a7c6ff1a06 0x34e41838a73034e 0x2fc3c7874f03ee 0x16a439c86ff0efe) (w 0x4b47b08119017e 0x145e2fe8517025e 0x16a621e8a590f51 0x1e3a37fcc7515c5))))) (q (q (q (q (w 0x72c61947399256 0x34e40a1827103de 0x1e3c1088d7d1256 0x1e6a28bc517017e) (w 0x2fc3c7474f9db6 0x1e3c51883088eaf 0x145c1858517017e 0x145e6b5878e817f)) (q (w 0x2f3a05fc5fb017d 0x29643e7477f9a0a 0x1f5a518c7f90f7b 0x20fa539c80114b2) (w 0x79c1df4bcf886e 0x278e38589e29867 0xb84681c0c30581 0x356626f879e9aa3))) (q (q (w 0x329e1818ca70285 0x212c40f8afd1059 0x21f643e87a49aff 0x1e7443e8d7f10a1) (w 0x18fc2a987191336 0x3414099849f01f2 0x2f8c2e481f7014e 0x258c0d68aff010e)) (q (w 0xc0c6c38275010e 0x8245bc8da10596 0x21f605f8757041a 0x126c5aa8b810c7d) (w 0x21f409686a50eaa 0x17a413a808713b6 0x2f8c5bc82cb1b0e 0xc0c104820d1b42)))) (q (q (q (w 0x324a352c0bf0eae 0x34e414c8d95186a 0x1a9605f86a5060e 0x323c6c1820d124d) (w 0xc2c7a48da08eab 0x2fc3ab87550d4a 0x8446508d408d4b 0x17ec35247559afa)) (q (w 0x1a9605f87570eaa 0x337a43ec8fb0c7d 0x7ba493c1f716fe 0x2bfe0ad896399b6) (w 0x22441e288b31d15 0x2dfe682879b1167 0x2dfa5c0c8b31071 0x2afc75b4b7f8232))) (q (q (w 0x354c1e28e8b08f6 0x22ac46b8891098a 0x1d5c05f8d0f0f36 0x1fdc52c87cc9927) (w 0x2dfc0948c931d0e 0x1a9445586810232 0x220c2e48be296ff 0x30a4183878310ee)) (q (w 0x1a0408c812d1462 0x16a45e54c939156 0x4bc5398c930b53 0x46405f8b7f025a) (w 0x2dfe35288ab0d02 0x30a45398f271461 0x1e943bf87a09853 0x29cc2d48c288eff)))))))) (q (q (q (q (q (q (q (w 0x9dc14d877f025a 0x1a94455868116fe 0x172449345a98232 0x22cc41a883d112a) (w 0x190c3368d050232 0xc1c68281191702 0x16a46478cab017e 0x3044789477f817e)) (q (w 0x3a2c23d83771abe 0x13a4448888f1aa6 0x172449383069167 0x20f441a8895124f) (w 0x19b4094829b1166 0x1dfc05f85a90c86 0x37fc745429b8232 0x22446a98113078a))) (q (q (w 0x1a0414d883918ea 0x16a43bf81291156 0x1e6a14dc6a50232 0x10dc41c45a99d0e) (w 0x16a414d477f90a6 0x220c13b89268537 0x19b46148a731462 0x1e0c321868110ee)) (q (w 0x1bfc09681191156 0x2fc352812d0232 0x3d544bb46ff8536 0x4b409786ff0232) (w 0x200214dc6a50536 0x17ec14d46a59e42 0x1bfe106830c8537 0x1d5c48a8d070285)))) (q (q (q (w 0x269214dc29b1e92 0x1d543ab48b3828a 0x38aa05fc0bf0536 0x1c6431f429b8962) (w 0x1d5625884d70616 0x31b205fc5fd017d 0x2f144224757879a 0x249e06f8b9a908b)) (q (w 0x1c7a4bbc28f0f15 0x11e423b83eb08f6 0x1c8639085928e3f 0x19a443581c719bd) (w 0xa2420886e1174a 0x1d347938895051a 0x6c46fc44118ce6 0xf3c1e8841094e7))) (q (q (w 0x1e7421b8dc1111e 0xb42208c0bf0f2a 0x3b1a5bfc1af047a 0x4944024b81824a) (w 0x30a625384749737 0x31ea649c1251015 0x35944024cab8976 0x32aa66dc80d100e)) (q (w 0x1e842088cab817e 0x129c3eb44118f4a 0x2e7e0278b9e9a0f 0x22687c3f51ca5) (w 0x2f1442c4b7f96fe 0x2b0e56183189a83 0x280a6a9cb851e19 0x2b1c1dd8313072e))))) (q (q (q (q (w 0x1c1c5e287a29abf 0x2b0a6bfc4371156 0x2832561c31707b2 0x17ec6bf4d83851e) (w 0x83c0ad81ee9aff 0x35fe6bf87989b0b 0x20324bdcbeb12f5 0x276c31e49b99372)) (q (w 0x37e612d863c9b0f 0x11ec23a83eb0851 0x1c1c6bf888f1bff 0x20426bfc4371156) (w 0x37fa4dcc80b1372 0x37fe455888f0e0e 0x38ae1a5834f016d 0xeea64bcc971009))) (q (q (w 0x32546bf4e4d9356 0x35fe02c8112992b 0x394e02680450cb5 0x202c3f88ef11021) (w 0xed41bf4e69901a 0x32566558c949d13 0x9dc7974cab8f4a 0xfbe1fc83ee9d33)) (q (w 0x281a75bc35d13c9 0x61410f4ec786e2 0x1d5609687549de3 0x3be624e812d09ad) (w 0x3c4e0b1806d1349 0x312a790c0e1020d 0x2cf2072c00701ca 0x2eda625c317072e)))) (q (q (q (w 0x2e2c1bb877506ae 0x3cde0d782169e5f 0x31cc4b488e90219 0x11da086c7c90fe6) (w 0x33fc7aac37914be 0x3d5e140879499ff 0x284a7b0c3330011 0x79c0374d739ae6)) (q (w 0x15425d0cba10aa2 0x49c3c54f639b16 0x3d9e3b784d29ecb 0x3da618b83ff147d) (w 0x1e327b5c43d0f61 0xb2c6a94127824e 0xd6c0c3802a9edb 0x155429f402b8b46))) (q (q (w 0x6240e48f369edf 0x3cde2d0854b0b3a 0x25b27b8c1ad1169 0xe4c1c04f738be6) (w 0x3da63b78f689eeb 0x2d405c825d0141 0x3dde1ce85488143 0x1e2a777c66d1ddd)) (q (w 0x19143d34127824e 0x269e4d387de9ef3 0x213c4128cf31065 0x3df614287b89ef7) (w 0x1e327bfcd3b0b41 0x3442314f81823a 0x3e16436870d1f07 0x371e77b8dc70f69)))))) (q (q (q (q (q (w 0x20325cdcb9b1031 0x201a77bc837024a 0x4843da4f87824a 0x2b942c84f899012) (w 0x1f2a7c5c5550e9a 0x46c3d74f8d823a 0x2b944fd4f8f8f8e 0x3e4e10a8cc69f23)) (q (w 0x223c5d9891d0c09 0x53c34f460594da 0x2ece7c388268d3f 0x1e6a4b9c39b12e5) (w 0x393c4b94f878c92 0x52c1354973872a 0x4b471d4e4f8506 0x3d3e7a788389f2b))) (q (q (w 0x50a663c20d198d 0xf344164f979b12 0xa9c37f4f99902e 0x24547cdc1430dff) (w 0x3e7e0948f9d8732 0x208a526c3631499 0x201a7d0c8050ca2 0x203a7d1c8310ca2)) (q (w 0x1f32499c9331bd2 0x2e065c08809023a 0x2c826f4c9090221 0xc4c5d14fa58ad6) (w 0x3e9e10082fa9747 0x3ea63298657101d 0x19c43cf819b0589 0x19344254fab8e2a)))) (q (q (q (w 0x19344164fad909a 0x193c4114faf9062 0x19343d24fb19032 0x3445dc4fb38f42) (w 0x19344214bb99f06 0x22c44074f83908e 0x3ed62fb87e29163 0x1f644278e23184d)) (q (w 0x49c7c74c27904a 0x1f6408e8814824f 0x3e3e0628d1e9c47 0x3ede3ca864b0f4d) (w 0x1f427dccb0d0f91 0x11847dc8363161a 0x3ef632387a09f77 0x3caa643c23b190d))) (q (q (w 0x2ce45e44f2b827a 0xb3464382ca9793 0x3efe1078df2990f 0x3f0640c86491049) (w 0x2ce659c8d6f1791 0xac25e4cf4f107d 0xa9c76b41298252 0x3b5e0fb8c8a9adf)) (q (w 0x3d3e421814f0fd5 0x3a467708e91107d 0x1e92770c90913f1 0xc027e1c7950ca2) (w 0x49441e4ed79dae 0x21040a78ee09f8b 0x32ec5f18d2e9f8f 0x285e50b8a189f93))))) (q (q (q (q (w 0x280a7e5c91511fd 0x208a7e6c56b19a2 0x3aa445549eb93d6 0x21444d488589d53) (w 0x2bb27e7c6530c92 0xf7c2d08a85072e 0xe5c30986389fa3 0x2e5c1eb8a8509a6)) (q (w 0x2144323885911f6 0x185c1ca89ee9fa7 0x2a145758bb70706 0x20ec7e989a907be) (w 0x18745034fcf9f9e 0x21641ef88fb13de 0x1954325883b10a2 0x3f3e7e788110cae))) (q (q (w 0xf7c50386171761 0x3f4e5598a849763 0x2e2a7eac7070855 0x10a2763c3df1d8e) (w 0x8443c74907920e 0x242e485842c9faf 0xd6a7ecc3250859 0x1fe27edc01d0026)) (q (w 0x20727eec7cf05c2 0x3a7c3e2410d821a 0x3a7e3fa87f30ff6 0x19fc6d986f1075d) (w 0x38a27efc1150cee 0x179c55e4fe18ede 0x36047ee4fe399da 0x2474481863503be)))) (q (q (q (w 0x212408a867b0cfe 0x70401e81509b03 0x18d45b081df1b9e 0x1c0c48186f10fde) (w 0x19f433f814f123a 0xc9408a89590cf6 0x18d66d98958807b 0xf66358d81007a)) (q (w 0xddc67e8a7f1741 0x92412d8553007a 0x133c2f8859d14a6 0x17247f1847b092e) (w 0x26a476285a70c42 0x4b408c85f5138a 0x24ac3c7830703ee 0x3d9a01ec5f70612))) (q (q (w 0xc1c01e85270b36 0x4360868824807b 0x281a24bc4491fc1 0x1344266859d1896) (w 0x169c01e8617092e 0x25a4420403d9d8a 0x35143e7895f0ff2 0x1c0c378842d18da)) (q (w 0x19ec33e867f0d7e 0x28fc08683eb022a 0x26a468b8a650ade 0x167c09681190bea) (w 0x133c1f083c51c4a 0x43630c83030b46 0x7c424bc01b02dd 0x30945d445f19782))))))) (q (q (q (q (q (q (w 0x5ac0868025059a 0xcd42f8878f00e6 0x167c712802f186a 0x17dc18180750bb6) (w 0xa8c15582a90bea 0x1dba039c03d0c32 0x186c0398e2911be 0x18642cf403d807a)) (q (w 0x24aa039c1cb060e 0x7c4039810d94ca 0x34742fa816f0036 0xa8c495416b9352) (w 0x5ac0f780730286 0x118a039c9a91a3a 0x7c20b5c67b125e 0x167c2edc1ef1846))) (q (q (w 0x1cc086856f034e 0xfd47dc40738bea 0x20a2086c825102e 0x13dc3f1456f98da) (w 0xfd47dd44f79052 0x274c7da45f1984e 0x2964170867b0d7e 0x36ec4d487cb1066)) (q (w 0xf408c812d1d8a 0x4444368dc48c37 0xc9458687ce92d3 0x2c361fa810d1a8a) (w 0x285423d835d08c1 0x10bc18d8b0d13de 0x24bc3818bc5085a 0x17d44b4867b0cfa)))) (q (q (q (w 0x3b1401e89a907ea 0x1fd25d0c119025a 0x186e5d0803d0c36 0x1bc40f183b11b65) (w 0x3f1c3f44ba19206 0x19dc7ef8db306c6 0x1cc42f884f69753 0x45433d867d125e)) (q (w 0x1c0c5e2897e89ef 0x17c608a89590cfa 0x2e846368b0d1051 0x19fc6d9892f0de2) (w 0x2c3608a86770cf6 0x166c269847b09ed 0x17c421786210a12 0x196c2a88c6b0c6a))) (q (q (w 0x96c0748ead008a 0x25b461282cd1b16 0x26a409681190592 0x3b142d385f7007a) (w 0x13de30d830703ee 0x27bc23d8a270f31 0xefc18d835d1762 0x1646358d170782)) (q (w 0x7dc27b819112ae 0x3b1401e8119060e 0x13de3c785f5138a 0x31ac58683c50b41) (w 0x64461a851d1ada 0xc0c4b68ec50232 0x1e3c27b82a90546 0x17dc01e89a9025a))))) (q (q (q (q (w 0x4bc76285a70c36 0x13dc108807289ef 0xa8c4b640738bee 0x299418344f7860e) (w 0x17c67de87a68a3b 0x13dc28ec1a50a39 0xc0446c84c889ef 0x131c1c885908c37)) (q (w 0x18d61e7871b0e9a 0x131a46cc0670761 0x41a586c3c708fe 0x1ec36c4ba1810a) (w 0x5d40ee4bc18812 0x309e34181149847 0x562376c6ed098d 0xb4c17d41599846))) (q (q (w 0x664332813b04f2 0x77c0a3814d0326 0x35b636a86a303c2 0x1df632784370ef9) (w 0x2d26c0c8ad022d 0x2d2205ac4d501f6 0x1a2c33986d50eee 0x353a07dc64b05b2)) (q (w 0x66c53c4d4f800e 0x37161c98e889b17 0x373e1a8834b1459 0x1532744c65308b5) (w 0x58c4514fb58a32 0x3eee5e288069f73 0x20523acce830eb1 0x114c5434fbd8b96)))) (q (q (q (w 0x1b6619486d89f8f 0x28da7eec5cb1419 0x3e9443e4fdf87ea 0x8b473d487d8ad6) (w 0x3f8e1e283aa9fc3 0x1e3a7f2c3f508cd 0x1c342334fe7841e 0xc6c02c893e8e1b)) (q (w 0x85a7f4ca15077e 0xe541bf4feb83ea 0x33c6678842c86ff 0x5bc00a8c1f06b5) (w 0x1bd434181129fdb 0x3fbe15281308deb 0x3ea441c86551011 0x3fce31d8fb69fe3))) (q (q (w 0x3fd640086510fe1 0x2e7c1c18c330371 0x12b44798c338392 0x3942479cfb70952) (w 0x26ac2f18621030a 0x39460e4859b0b32 0xc4c2ba83951fa5 0x23cc7f88e511866)) (q (w 0x18445ae48f39f6e 0x30cc7f885750b3a 0x3eda7e9cfb709a6 0x2e443104e519ca2) (w 0xf5c0f38d19030a 0x3fc410d821f07b6 0x7244798fd31ca2 0x2e5a479cfc31f6e)))))) (q (q (q (q (q (w 0xf6c1eb83190952 0x39467db8ff107af 0x3edc2f185771fe5 0xc0358d4a9fa7) (w 0x118a7fbc1b70376 0x19ec165892f017a 0x31ec5ed81150442 0x23bc1fa81f300b2)) (q (w 0x2b5c0018d4a97b7 0x2d9c5ed4ad78372 0xe0c4dd865b03d6 0x188413b8ad712aa) (w 0x16542fb85f31f9e 0x11ec7e98ff71fe6 0x17d42f183d907ba 0x3edc47983df1356))) (q (q (w 0x202a5edcfc31ca2 0x19026a5c8350cae 0x31646864fd38aee 0x17cc7e74c59978a) (w 0x19f44eb870318b2 0x31ec02c81150cf6 0x18844dd82ad0cb6 0x50c2a985950706)) (q (w 0x2b5c5b68ff312aa 0x2f6c6a58fd31fee 0x23bc4d585e30bea 0x39441ef83dd07b2) (w 0x23cc0c88fc31f6e 0x149c1c18a8487b3 0x16842d18b9f0aea 0x19544084955949e)))) (q (q (q (w 0xab409849bb90a2 0x188466488c70286 0x134c25884d91f86 0x2322156cfb71fe2) (w 0xfd44164bdb87ea 0x3edc3118bdb0caa 0x1c1c2164bdb9f52 0x210c26f85af0ebe)) (q (w 0x16145d6475f9096 0x137c2d7872f0eba 0x1d7c32a880d1016 0x26ec15685c917b6) (w 0xc6c53e8c610be6 0x6445cf8ac70706 0x25547f884d3095a 0x3edc7e188f307b2))) (q (q (w 0x161662d8ac6855b 0x3fc426984ad055a 0x3edc47983d912aa 0x3e143f842ad9f86) (w 0x11ec7db86231192 0x20b47c287fc87b3 0x3ea40d783d90caa 0x2b021ecc11908f6)) (q (w 0x53c0ee86a10d02 0x1f1c46487df0b5f 0x12c47d486231016 0x1cbe08c8fb71fe2) (w 0x1f4c42185af0fd5 0x21743978655105a 0x26ec5ed83d90f1e 0x4642fa85f70be6))))) (q (q (q (q (w 0x3edc26984d90962 0x3fc415681911f86 0x3edc7e18ff107ae 0xf666778fb687af) (w 0x26ac18c8ab31529 0x34ac1ec85e30b5f 0x16ba1eccfb70ad6 0xf647e145af9a56)) (q (w 0x2032156c2ad07ae 0x1f7a1ebc8370cae 0x1f921ecc8111fc2 0xf6432b883b1fc2) (w 0x1cbe652896c87b3 0x1d763ca83df1d41 0x1d7e29481850b45 0x168c2ba852715dd))) (q (q (w 0x232672285a1149e 0x23242cb861f0c75 0x31ec06883d88c3f 0x17dc12b82c911d6) (w 0x16742f985770286 0x3edc15688ef0c3e 0x3f0c3ae875f04ee 0x85c7f78cce8c3f)) (q (w 0x12c447d8d2b0aee 0x1d7c30f89ef11aa 0x3edc7e1875d1192 0x137c32b883a8c3f) (w 0x352c29e8e6911e7 0x255647583d70336 0x53c3f286570fbd 0x25543a086a303ba)))) (q (q (q (w 0x352c107878f0336 0x134c475814307ae 0x17d42f2863712da 0x15ac2cb86210bee) (w 0x17cc0fb85530aee 0x18fc7db49559f6e 0x2bac4db8383072a 0x34ac5598a8509d2)) (q (w 0x232430f85f312aa 0xab47e18fb70eba 0x187e11687fc855b 0xab43aec6550f41) (w 0x1c3456042ad8f2a 0xf6c5cb49bb818a 0x3fc424d84d31c2e 0x3f0c15685f51f6e))) (q (q (w 0x14a43af8620949f 0xf0418d842c952b 0x2bbe63d81149567 0x2f6e7db8b051f85) (w 0x23b462cc2a50c41 0x50c3af8c4891db 0x14ea476c5a311da 0x1cfc4c989b911e6)) (q (w 0xee455987050e02 0x1404588ed0056 0x11d41f58405010a 0xd744d585f51a96) (w 0x154c293837707ae 0xdc418c8d2b0aee 0x2f845ed85f3167a 0x293c7db8fc3055a)))))))))) (q (q (q (q (q (q (q (w 0x255413b83d8810b 0x273447589a118f6 0x195c4084705817a 0x3f6c4ef483b9076) (w 0x11bc382800911db 0x34ac29385a3010a 0xdc41bc83770632 0x17dc5ed8b3d1356)) (q (w 0x293c5f08fc30be6 0x142042cfb7055a 0xde452f8b9f00d6 0x19ac6d787c280a3) (w 0x4541ec867d0186 0x324463d805911d6 0x17cc41d85f710c6 0x144004862104ee))) (q (q (w 0x128c02b85a3042e 0x15dc31b8a95094e 0x3f0c29388ed1a56 0x2f84042891707ba) (w 0xf665278fb7055a 0x11b41dc89871349 0xa94015805107b2 0x18840a18fed042e)) (q (w 0x168c4768057152a 0x149c2bb86370ad6 0x128c2538d2b07ba 0x17d45278085122e) (w 0x3edc7e182ad0bee 0x24cc2248ff080a3 0xd4409884d680af 0x1442258fb70936)))) (q (q (q (w 0x2134328880c810b 0x30ec7908ff4855b 0x1bc09f8005013e 0x1640fb878f042e) (w 0x36c5d08474813f 0x27c036800901b7 0x126c2258085055a 0xc5444e89650892)) (q (w 0xd741a58a2d0aa6 0x16742bb804306f2 0x15c7db835106ae 0x1a0c577408580a2) (w 0x352c26f853b0e82 0x1642a9883b0bea 0x227451683d706ba 0x21449c834b062a))) (q (q (w 0xd5c02b83510b3a 0x21449c85f300a2 0xd2c02b8e4d17a2 0x15e0288fb7062a) (w 0x18f2042ca2b0f1d 0xdc418c8917083a 0x27e7db805700a2 0x2cf21b8c1f50f1d)) (q (w 0x3fc424d84430be6 0x27c7db80511266 0x104c548840487af 0x14448b89c91822) (w 0xf5c04f8fb700ae 0x126c53f8cfe87b3 0xf5c1ec893907be 0x24fa04fcfb7013e))))) (q (q (q (q (w 0x46402c8051085e 0x15c7db88fb09ae 0x285418d893907be 0xf5e49c83df077e) (w 0x15c1eb85f51509 0x1074227863c87af 0x3edc02883d71356 0x2e2c0768ff087af)) (q (w 0x1447f880570886 0x24cc2fa83d71266 0x110c7f840ed87ae 0xdcc5da83191266) (w 0x3b402b80511f6e 0xdcc5618aec86e7 0x3edc49c893307be 0xf5e076809f00ae))) (q (q (w 0x3b41eb8bb100a1 0xf663ca86550f42 0x288a237c7031789 0x11bc39e853b0aa6) (w 0x226c2f9883b09be 0xf5c1ae842f1f6e 0x3b46a5809f11de 0x195c1b9883700a2)) (q (w 0xe0a237c3d90f2a 0xdcc2378aeb0c3a 0xf5c1ec8ff1175e 0x27c02b80511f6e) (w 0x17d449c409f81da 0x18f47db4373813e 0x1441ebc41d0836 0x24cc56f8fb687b3)))) (q (q (q (w 0x14422988cf175e 0xf641b980ed00ae 0x2b1a028c09f0bea 0x1c4c6794057869a) (w 0x6e402780e4813f 0x1944503884681cb 0x2d02076ce931016 0xf5c74984cb09a2)) (q (w 0x171c4e38cc286e7 0x11be6ce87a487b3 0x2d52265c7ab134d 0x11ec23044d18936) (w 0x1c042a9892f0c7e 0xd8c5be8afd07ea 0x3edc07684d11f46 0x1447d08e93085e))) (q (q (w 0x12b456f40ed855a 0x1fb432887de855b 0x2f1438486b504d6 0x3e8c2fe81450996) (w 0xd5c1a584d10a0e 0x3b418c88cf09d6 0x1447db82ad176a 0x3a4c3d183d7085e)) (q (w 0xf5e7498a0701db 0xf5c25683730c39 0x3b674980ed1f6e 0x3f0a1b9c22d120d) (w 0x3b607685a71d8a 0x3b41ebc75d0f29 0x1876451878e81db 0x1672380c8df1c8d)))))) (q (q (q (q (q (w 0x184450d8ced0c6e 0x333c3c747058bc6 0x1d062fa879c8e7b 0x134c31b89e911f5) (w 0x23ec2678b4e8ebb 0x1bd41d747ab8936 0x12c4560878c8deb 0x118438a86831f6e)) (q (w 0xd8c7e18ec507ea 0x20ee3cc811908f6 0xc943b9874b0ddd 0xf143cc83f50e82) (w 0x3b14076883b09a6 0x2e444e046ef9f86 0x134c1f083e30f3e 0x1d043d5879e8e83))) (q (q (w 0x3b40288fb70dde 0xf5c7e18ec50b4e 0xf5c0768fb70e02 0x2c1450d46ef9d26) (w 0x168a3a0c49b09a6 0x1d04749474b8a4e 0xf5c0768fb70dde 0x3940db40ed9f86)) (q (w 0x6de2bb863e81cb 0x18821ebc3f508c5 0x1443cb46ef9fde 0x22e43cf405181da) (w 0x1fe448987dc81db 0x1644b047419bce 0x22766dd87929077 0x1ffe3ff8a270fe9)))) (q (q (q (w 0x232430885970c75 0x23ae1dc8fea8c23 0x3e22477c05112c1 0x23ce08c8ef511ea) (w 0x23bc02c88eb077d 0x4fc60f857711e6 0x30cc2fb82a5158e 0x2324465859d0aea)) (q (w 0x23ae2f286110c42 0xb44483c8ad1e35 0xe0c0038a5f048a 0xb462f985f7077e) (w 0xb42499c3f50859 0x30cc02888f31076 0x232c2ce85751192 0x1d0241dc8eb0c22))) (q (q (w 0x50c107878f12da 0x17dc02c86431206 0x30cc2bb85f303ee 0xb423a0c5751192) (w 0x1d7c0c380b90232 0xc0038143015a 0x1443a083bf0706 0x15d461985770bee)) (q (w 0x1674475883b1192 0xb462fa86111196 0x2c12308cd2b1611 0x1d7e18c8741922e) (w 0x2a540a1483b957e 0x275c3ea8ae29193 0x1e0c53687930eb6 0x31ec56b80db12da))))) (q (q (q (q (w 0x240a1820f00aa 0x2f842f980511eaa 0x15dc2fb856b157e 0x18dc46440db8b46) (w 0x24a06dc57701b6 0x23ba234c4691a62 0x11a623483bf00b2 0x101452f837908f1)) (q (w 0x1d447984690012 0x95c12e82a50c7a 0x23b406d85e50c42 0x15ac41d83150a4e) (w 0x17dc1688abf0c22 0x1e6a06dc5f50be6 0xa961ef83c50cde 0xa92168c9690fe9))) (q (q (w 0xa961ef8c7b00a2 0x36a168cf4305a1 0x38f431e42a5854a 0x36e06d82a508f6) (w 0x2a92152c56b19a1 0x32321c9c5490726 0x25cc31f44698416 0x36c3cb46118aee)) (q (w 0x20ee23d84c68fab 0xdfa464c22104d1 0x624297404d809a 0x23b675e880491d7) (w 0x22f2479c43d0851 0x22f63218ad90cda 0x1e8a49cc20115b1 0x24fe0288a3707ea)))) (q (q (q (w 0x3a9a4aacc4114d9 0x121c24284671d92 0x28e4193831d125e 0xfd41b1876914da) (w 0x25ce033811692d3 0x119c08b83a90859 0x6bc1088c8a9343 0x26e61bb8478934f)) (q (w 0x3d6a4e6ca110c85 0x1312508cd1517fa 0x37cc3c74a158902 0x28e629085a29457) (w 0x293e0d282091915 0x1de252fc01d066d 0x7ba3bcc5550c8e 0x91224bc1f1092e))) (q (q (w 0x72c6ca4a918122 0x32dc3974a958e5e 0x9aa559c1c9039a 0x198a561c68b0d6a) (w 0x6bc76b4663849a 0x18f42f18a1295d7 0x179465d4aef89a6 0x4fc5004afd8282)) (q (w 0x168c1db85069403 0x1d640fa4b0583e6 0x2df652a863a8eb3 0x23ec254851f1959) (w 0x141c1a48a5e9723 0x14840af8a3903e6 0x28460958a109473 0x22aa28dc2650a35))))))) (q (w 0x142443d4a5f8de6 0x21ee2d0859d03ee 0x2e7e28381e90781 0x29c25d0c5e90c75) (w 0x2a0465289870ad6 0x27361b189cc975f 0x29c61658a710591 0x5d8c35d075d))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(21,596757224603021240072737587334),(22,534850550051423518200377278598),(30,1121528813467689153),(32,8117486221324924985492),(33,13624508557),(35,96768768655499),(38,995415378242396315),(40,1572993),(43,70730757612093237240627401),(57,1121528813467476129),(58,12215058583),(63,534854176828936409132123234440),(66,792727003308638254),(68,12550594707),(71,9003105606939358675099),(75,55617266144289887205113992),(76,66196547657538609962229900),(79,15827788350986566361114),(80,534854175943384603354314457224),(84,13577312604388663763017),(85,13577366650333038239821),(89,9150639005139001606187),(90,557138306314228841378277933192),(93,9335043363591919697976),(95,136352395354240),(96,224852074258438),(105,1824007880823758854),(106,36270136028414079079350296),(107,27202970889757340920266758),(109,9335174030109896728768),(114,8929278094396429271211),(115,102265051635847),(117,119859250954395),(118,11142887295272188502030),(119,119859250946183),(125,37783396483980339681173563),(134,104581381537576552160452686),(147,105563586494497),(148,614076596982460083579682824349),(156,911232676960712175905661231149),(157,222104838832168),(168,31131758528153741401669642),(170,14462490573459618586630),(172,6125540257300004097690147737665578),(181,1292583676697788442),(187,891425031574052344718489616454),(206,32340684347767820887670790),(207,13355924648406880313355),(208,32038452901873012317683722),(209,747805852612901954708832616486),(218,8707921672960638042284),(219,139104395952301),(231,138554573168781),(244,100067437764751),(259,4132304886632685076520),(269,131954281685166),(270,8634112159971199967296),(282,34456525915544701768908806),(328,36269877760486248263516184),(333,76473708765680672200458397),(336,123708011618457),(338,1139543212648177864),(342,139104395993293),(353,576493741612023834),(360,1288149352678916128),(366,11585118260682304167978),(374,37478951172067865624117276),(391,12027736546106740891654),(392,30830707804499984368852998),(405,614088989948012804407853056152),(412,72846340956976084891861126),(418,4722884450159214059549),(438,32039633624114613744893962),(439,67797402372312750923445173886997069834),(440,93469629595694),(441,4243147498804342095927),(442,9298249013467222335693),(447,995415378242396298),(457,8707921672962785812686),(460,106115020071065),(478,936862535235256395),(489,3542153209056389070920),(491,1558308699163549722),(492,9150684072475383972018),(498,8892393616199191724208),(503,4243124977508542398470),(509,136343804387383),(513,1139534415481012377),(517,921139219441970303187357696050),(519,63140926257734053179022696360545189960),(520,9150666050926625685601),(522,73148646149313139567640714),(547,136903761952921),(551,14832836817),(552,1117014218186694808),(554,2596455474971368998528150712025120),(557,576514084724539417),(564,132503701938349),(565,1085466478122492072),(567,1116928445407166496),(582,1837521980522823709),(584,70374851567648),(586,37480131907821365445066780),(587,8486322025807343861928),(591,1139543761330069661),(592,4464621008333423632416),(601,139103053611165),(602,8892199937223676919961),(613,1116998272919207993),(616,626470808524578760987007107276),(631,16644243545),(635,75264561364439886183399599),(639,128106460790951),(641,15235178663),(646,114852565094406983399596124),(651,132504104468526),(652,995407130629849244),(653,59822521210098784730594229708680224808),(654,9187347846251589001387),(657,1121524415823773900),(661,1085495617529675945),(679,74055672631994578025996458),(690,33853944816841031007174696),(691,61147003124512628533347499552801423432),(695,100953792421929644641083406),(700,9187564032779745624237),(706,5132029055486026288220689879654604),(709,316949224232501751111798423584),(724,16644833369),(727,9187564045975697391823),(732,136355885244596),(734,32038674276311596202786826),(738,623995230898868868974619549850),(747,1094495119531794579),(748,7627107077052457967525339046019156),(749,8597218666330316988586),(758,1117027414004564148),(760,16913399937),(769,63145794043468081231188187460934246448),(770,316950433453469273119349243936),(776,1139543212648145069),(781,316941969755170285812619542560),(782,1058448727910498350),(783,8855274888140710928435),(788,62481180045575623294736281731837919280),(794,124524082295749764014538784),(801,3473536),(812,213856219643910),(813,1035941727305842822),(814,216055242899462),(815,218254266155014),(816,213308745809960),(817,34456636623030742931537938),(818,222652312666118),(819,224851335921670),(820,224853617901608),(821,3449143),(822,3481969),(823,576514084792041504),(824,3547451),(825,3383424),(827,211692274780995598),(828,3383583),(832,3514655),(833,3547423),(834,216057524879400),(835,5111783787106199810167835981381839),(836,220455571390504),(837,3539072),(838,3187043),(839,106114953126063),(840,109415461452963107158966287),(843,164380478373928),(844,6774587278111916776881606179225670),(847,4722830383870988599310),(849,3547439),(850,1117015865373171770),(853,3350835),(854,3383607),(855,284758853980834193189330411567),(856,2548015),(858,3547447),(860,1396218700231008294),(862,3383611),(863,3416379),(864,544759813427198308464242081834),(866,14020088512500852293692),(867,37478951172067315868303388),(869,136355885244595),(874,3547457),(875,70372502724658),(876,31132939250394243316989962),(877,218258695880776),(878,3285347),(879,222656742391880),(880,224306009833544),(882,3318087),(883,921139219441970303187357958226),(885,9335137971074227364009),(886,12359895043470191624224),(887,616567892599378002565429207196),(888,3481935),(889,3514703),(890,2951834876848168452110),(891,3357681261970483920902),(892,3285329),(894,186368428949510),(895,869290946692645017),(896,1139543211977146528),(897,3449175),(898,9335174032310597853400),(899,3514711),(901,37783101318056363772248104),(902,1292583126337929242),(905,3514715),(907,222108463186019),(908,130307833077937),(910,3121505),(911,66196141802131443843530784),(912,316946806048821128527683649568),(913,986403780672577675),(915,563003285842886688),(916,222659225526348),(918,4549855657513092737182362124116101405744381958),(919,1089973926577488042),(920,3449191),(921,3481959),(924,132504104665134),(925,2973999),(926,132503232192558),(927,3481963),(928,1139547609620979912),(931,33853944816845430664527921),(933,1121528812326690992),(935,15033663521),(936,1135030266030686301),(937,130303873360014),(938,1139539363686260893),(939,12322934004627232382990),(940,932341341542989970),(941,3449203),(942,76473598080715931871019216),(943,1139547609620906184),(946,1139544311085883549),(948,8590606406),(950,316949224343182217754622492704),(951,123709890977992),(953,12322906983029065515087),(954,623996742093032377856596467912),(956,563013732679901244),(957,3121280),(958,66526963794000),(959,1117024664016519257),(960,576529479565672540),(961,3440768),(962,37783396497502685851615297),(963,8590655558),(964,96718788228419618752167965),(981,626470808782878217314353397921),(990,10552573523844911292448),(1002,9335174030109896605774),(1005,102816619405459),(1023,73148055704821315626647610),(1053,12987503193784427610144),(1058,846825949201276236759005093976),(1070,131954280636463),(1071,12322934001327489499206),(1072,9187564045425740357849),(1073,113813011112078),(1074,2629919),(1075,132504104575136),(1076,9150621011627119288416),(1077,576496490458251296),(1078,157236270161952),(1079,86447346669393527331102785),(1080,95668988403846),(1081,2941215),(1082,4722659247634971361294),(1083,3449209),(1084,596758433233301074223644999712),(1085,4888645085047460803103957625274400),(1086,1139543212648308912),(1087,1008908577555570715),(1088,1585320401054597185),(1089,13872496542763753201752),(1090,1035947773545725979),(1091,2892063),(1092,576527280542253112),(1093,3088695),(1094,576493741612089370),(1095,576514084792107040),(1096,576514084523606048),(1097,4722884455657577693222),(1098,544999334170386520),(1099,1058466873409683663),(1100,1117024664621293736),(1101,119311240405195),(1102,119859250954267),(1103,9298244509318241452204),(1104,576522881690370096),(1105,1058448728514674830),(1106,37480722275684918531293224),(1107,11142297321521979711530),(1108,11806425149669892284448),(1109,3506304),(1110,2351232),(1111,932341891634348167),(1112,8855301932278463569979),(1113,8633913992243559088167),(1114,8486322025257252274310),(1115,1288079525166710798),(1116,11142315338119512449038),(1117,15032918049),(1118,316949224232465717916732882976),(1119,1094477525801844870),(1120,11437526296992653131814),(1121,1062978716488294539),(1122,166578159304718),(1123,139104596893867),(1124,170436315250743),(1125,1139543212648366288),(1126,1013430877135569050),(1127,123709622419609),(1128,1139543212648317130),(1129,869296444452176025),(1130,1085491219751624864),(1131,3514721),(1132,1504246261309030447),(1133,9187577554574884929689),(1134,1085473625350676640),(1135,1085491219751575712),(1136,31132791689943105130586126),(1137,102814874558598),(1138,316941969902793790644325793824),(1139,2842939),(1140,2580767),(1141,1117024664621465777),(1142,9150512907648506642489),(1143,12885164046),(1144,3099395317540793450536),(1145,188024609194009),(1146,1139534415280070816),(1147,1013431426891784399),(1148,1139534414675706009),(1149,139103322218696),(1150,1139531664957218976),(1151,106115288629401),(1152,1139531116141191322),(1153,3481903),(1154,3578961115065449054246),(1155,119859250724896),(1156,157783677132838),(1157,19260915782),(1158,48383209504794),(1159,157783677132850),(1160,100065961238662),(1161,4722830383871055749134),(1162,106114617548960),(1163,139103053766856),(1164,1117015865104736310),(1165,576514083919568928),(1166,3416445),(1167,9150593972441799458873),(1168,842267148361449518),(1169,213310893555784),(1170,37480832969660159670714408),(1171,986399382491603083),(1172,1062978718233223343),(1173,132504104665263),(1174,1139543211977187537),(1175,3416411),(1176,2842967),(1177,188024206614598),(1178,138555109933185),(1179,136355549806721),(1180,4722875425365424463904),(1181,936862535235518598),(1182,1013423729370775712),(1183,1089976669114687514),(1184,1040432130981970062),(1185,1089997568291422291),(1186,1135009371148263485),(1187,562985690770702365),(1188,8486340029205837258813),(1189,1089990969476669504),(1190,8892344067255361183910),(1191,13208413754460270542886),(1192,8634085096041432768608),(1193,1008926173768187931),(1194,576524531696025650),(1195,216198623455870990),(1196,216198623187435534),(1197,9150670557827942449320),(1198,869295345141883022),(1199,1035930179346415643),(1200,8590196750),(1201,8633913992795529773222),(1202,132505715417264),(1203,1040445877024571527),(1204,4722929496052166516815),(1205,1116994424628682904),(1206,1089973926376145066),(1207,8634058125027579117706),(1208,623996742093032377855052742828),(1209,157235464757274),(1210,623996742093032377854448730280),(1211,83571004416057),(1212,8634062630277010899082),(1213,842273747377537158),(1214,864792845160399020),(1215,8486484158686758821927),(1216,203963165499442),(1217,576527279736946744),(1218,113812742193233),(1219,102816753819802),(1220,98967926169768),(1221,101716906614956),(1222,6899915548466227757198),(1223,17833685210871661313736710),(1224,1918659564040838266886),(1225,3416435),(1226,11142315338119445266446),(1227,9150639008432972570679),(1228,8633945522390900760714),(1229,936862533691826311),(1230,13651153631026661179442),(1231,4722911475602852986905),(1232,104584702257691367655989274),(1233,1135026963334570077),(1234,8633913992245169733770),(1235,1085496715766096047),(1236,139104932995265),(1237,132505379938511),(1238,13208332681418425950255),(1239,129207784136843),(1240,1058466322848465038),(1241,129207784038539),(1242,96718788480624496352821280),(1243,1139543212648317098),(1244,1058466323049865370),(1245,409872651033772061),(1246,1058448728581857422),(1247,16980344949),(1248,1139544862318485724),(1249,1035925232752582790),(1250,2040035),(1251,1859767),(1252,1139531116342493384),(1253,1117027414004408500),(1254,4722852930459380867114),(1255,96218677321870),(1256,788221204657979531),(1257,11585073225236054728730),(1258,109411771653779054783848495),(1259,3416427),(1260,16980476021),(1261,134706416476306),(1262,74962256266685568695664792),(1263,1085481323139809415),(1264,1103514961828012178),(1265,4237642504136466491769222900821201007961079848),(1266,13355960682153647882282),(1267,4722848401019082522671),(1268,1085497268072218825),(1269,9298276038911934242894),(1270,1013430327178813600),(1271,1085491220020134095),(1272,13577871088677286715472),(1273,131945757810735),(1274,131953072807985),(1275,14020088508102268911676),(1276,157235464757280),(1277,13577366650333239574576),(1278,7084252354570109820987),(1279,9150598484838728335512),(1280,131954281717937),(1281,9150670557827942711496),(1282,2029367054480852729894),(1283,136904298930380),(1284,995414828620832910),(1285,264950300866598327018450124818),(1286,13872528070710124806169),(1287,1058442130840731787),(1288,132506251927705),(1289,123709286916303),(1290,106390195055573522862243872),(1291,74962256122557184735445144),(1292,9150454355355659141272),(1293,132506252378321),(1294,123709555318944),(1295,1117016416404635800),(1296,123709823721632),(1297,139104060383445),(1298,1080992015553249452),(1299,517964540789997638),(1300,1085497818096238760),(1301,792726452680319022),(1302,1058466322915647686),(1303,139104597319899),(1304,10552573540341209940000),(1305,856725236208822016331158773818),(1306,563016481593032760),(1307,576511335945879578),(1308,72846304045470238884880553),(1309,563003285842837578),(1310,27506161805062804009533446),(1311,8634067138824709456076),(1312,252231819058216974),(1313,11806479192865420607517),(1314,36573880323514957748928556),(1315,1080987619922960590),(1316,1135037413930541228),(1317,7505387856700126030729720984199195),(1318,109412398870107956041179215),(1319,106115422871725),(1320,106115221397657),(1321,9298244509318241820880),(1322,134702725243050),(1323,10589007612393806233632),(1324,157234122457117),(1325,12765709902292852490266),(1326,936862535235518631),(1327,2744448),(1328,1139539913509396685),(1329,1139539913509298381),(1330,136902151184556),(1331,517963990832513038),(1332,4722803380417380745242),(1333,12987052816778052313120),(1334,3408000),(1335,71032878422567296609763502),(1336,1053945129088696492),(1337,1058470171944280203),(1338,1139534414675976345),(1339,9298240006267967471818),(1340,576493191252230170),(1341,576527276448301081),(1342,114363102478471),(1343,1085491219147604103),(1344,139104060121269),(1345,238047958810662),(1346,1035942277397692616),(1347,130307229155533),(1348,37481017459623294560436276),(1349,13208413754460270772294),(1350,101716839465128),(1351,936862535235461255),(1352,1089987120515678387),(1353,11585037213481465954351),(1354,626472622208284932630570762413),(1355,8671005666267071373512),(1356,1058469622188753101),(1357,1558296054712582203),(1358,6937411063155642406598052764311628),(1359,36574286156395326617550880),(1360,27506124911574656590430214),(1361,131955691233486),(1362,8707921672962785788108),(1363,1085473625149415592),(1364,123709354016928),(1365,8670983144970466771151),(1366,132506990280809),(1367,14161502355),(1368,12322934004627232383050),(1369,76473745411448850015985837),(1370,2629760),(1371,563012083009585200),(1372,106114416091289),(1373,9298276025712023183453),(1374,132504104632497),(1375,1035948324778795213),(1376,157236269940765),(1377,70372502724646),(1378,1139543212782157992),(1379,8634058125577939419334),(1380,9298244509318241714380),(1381,1842040971433844776),(1382,3099408830539973672970),(1383,2842752),(1384,10589007621191241433136),(1385,4206335084793312657414),(1386,4206317070394803175430),(1387,8634112168221497196715),(1388,576496490189815840),(1389,132504104444057),(1390,12953452601),(1391,139104395952333),(1392,990912328639324365),(1393,8590196762),(1394,12953321521),(1395,12953321529),(1396,576496490458316832),(1397,792352656434416219274722344992),(1398,579425459663903088503338655944),(1399,9335174021314072215759),(1400,940873120095320660024565923891),(1401,139102986608851),(1402,9298240006267967611082),(1403,3357685767219580559378),(1404,76473450479738995181469900),(1405,63140926257732844179407098236942032968),(1406,1139547611030438069),(1407,70729023460506727251017897),(1408,1058466873409667279),(1409,563012083009781840),(1410,596757225156504630374375481510),(1411,120960977616923),(1412,9335174027361318961352),(1413,76171182131347190535807180),(1414,106390194929469433955590176),(1415,12549775387),(1416,1080970025119350944),(1417,702645111263797276),(1418,1062978719844114637),(1419,25390357139784014084825098),(1420,508960090381549647),(1421,121510599188622),(1422,136902151151776),(1423,132506990485703),(1424,132506990485680),(1425,1504253408134668358),(1426,1085496717980950733),(1427,1630361895557636173),(1428,36271648864101102483046444),(1429,134702188298408),(1430,30829305680793252013359110),(1431,995415927796752562),(1432,106115020095641),(1433,1103515515208163498),(1434,120409074057373),(1435,1139543212648243401),(1436,1094477525533565062),(1437,129205166907531),(1438,1089992070801293514),(1439,1090000317541212365),(1440,1085491220020101280),(1441,562985691509030944),(1442,1540287703315791951),(1443,8633918497494803005611),(1444,7708107968796173888456230609363004),(1445,73753441181594520896553131),(1446,13577366650333038387277),(1447,626470808782878213465190285513),(1448,9298244509318174744777),(1449,12766200791903456845850),(1450,73148646153823889913397452),(1451,562985691509047338),(1452,121510733349021),(1453,136902150979737),(1454,1139544862318362829),(1455,120960977551443),(1456,188024206442515),(1457,1085496717980852429),(1458,11585037196439035723823),(1459,136901614207129),(1460,96718788498638895130804256),(1461,139103993299117),(1462,139104932823221),(1463,986391133134340230),(1464,576524531696156754),(1465,128655343083563),(1466,9335137998015416770772),(1467,842273747645841542),(1468,842273747646120104),(1469,14314966168713455632424),(1470,1139540460647653546),(1471,71031291808897980798419078),(1472,123158188490785),(1473,986403230916870298),(1474,1139547061408899245),(1475,195166803951656),(1476,76171255940846431783051471),(1477,1035947225267167434),(1478,1058466323519676623),(1479,1089994819580321997),(1480,9335137995815923720368),(1481,139104597401773),(1482,1103511116020621519),(1483,1139547609688015048),(1484,1089992070801252557),(1485,1008919579114192929),(1486,1139539913442230472),(1487,574474002033364376239985836209),(1488,139104060350645),(1489,1008927827197239452),(1490,1842034374364004401),(1491,13208413748962376736809),(1492,318542514921504234165622730274342879625230),(1493,120409073868934),(1494,1914089222441812010),(1495,76473450263543670596026540),(1496,1504313881341321230),(1497,1008926176184057889),(1498,1139543212648243404),(1499,9298244509318241714379),(1500,414381199000559630),(1501,414381198463688718),(1502,2877899250978160459782),(1503,1666430276136091730),(1504,28110587807869520008265734),(1505,76473708765688922161709228),(1506,188024206614616),(1507,111225898316026437949849648),(1508,9298240005718076661856),(1509,1116994972370542650),(1510,9187568543526937108682),(1511,1135030259722166361),(1512,9335137988668561154249),(1513,1139547610023592096),(1514,139104530170037),(1515,139104530301109),(1516,8892375600151817486536),(1518,4722875442959758254112),(1519,1121520016837714127),(1520,9335137992516986142927),(1521,1139544862251368625),(1522,131953543487662),(1523,37783396502006285545832488),(1524,12765561280206010277917),(1525,102816082509963),(1526,508942496047685664),(1527,1058448728716075162),(1528,37783396483989687744757812),(1529,224854087524358),(1530,11806479223652350337056),(1531,114859759342597481028821024),(1532,1747432393037717551),(1533,1824007880018452495),(1534,123709890822301),(1535,1013428677374443677),(1536,96718788228419618550841369),(1537,1819489987075645487),(1538,139104060448981),(1539,120409073991837),(1540,129205167055002),(1541,8892380109248801398926),(1542,932356186829086859),(1543,896312544523829383),(1545,120411087610010),(1546,74962403881183749829214386),(1547,74961702841851407391522968),(1548,133603213615274),(1549,71032730812578761746538634),(1550,133603213394067),(1552,139102986313901),(1553,11142090152090762821673),(1554,12550750355),(1555,29058400270),(1556,1139531116342124698),(1557,1013428677307007133),(1558,932341339932188810),(1559,1085481323207401670),(1560,181972664418344),(1562,130304208887976),(1563,114852675792886373519163437),(1564,6125438744705404038538038238920710),(1566,986402131404865678),(1567,13651113095329869160503),(1569,576487143736950822),(1570,11437499272096421175334),(1571,132504104665261),(1573,1090001416717295821),(1574,1085491220087267537),(1575,133055739748498),(1576,8486511180284925698087),(1577,9335146996416699236506),(1578,9298244509316563935374),(1579,139102986543277),(1580,9187577554574280925337),(1582,9187491979584358441120),(1583,8634058074443668545626),(1584,128108541304966),(1585,126458401448070),(1586,13651113095330943262770),(1587,1121528814205796553),(1588,129207784546474),(1589,13824811023),(1590,1504258905759932430),(1591,70374046162976),(1592,76170370280882236046180384),(1593,927843788289327131),(1594,1080966175620202523),(1595,106390195055573522660458525),(1596,1085496717980573866),(1597,15033958433),(1598,623989789920938291659305222299),(1599,12322934001327489499150),(1600,7600923311624432263215),(1601,4722659249284238802973),(1602,927847080649941007),(1603,1094477525533655194),(1604,842269347921674374),(1605,102816149790890),(1606,102816149790893),(1607,1139547061408850093),(1608,120410080764051),(1609,1035933474257379361),(1610,1116993321492750433),(1611,1035941176878358592),(1612,8670951612624236003466),(1613,101716571013289),(1614,842274846889312426),(1615,6862977020473640075402),(1616,9335169526511208620205),(1617,9335043387783793320084),(1618,102816753819818),(1619,5030634339837428092361235093586081),(1620,102815948431406),(1621,136351723815009),(1622,1085495068646342832),(1623,13872496542763753201720),(1624,842274846687953050),(1625,138554706436213),(1626,101716906614955),(1627,139104933011692),(1628,8486321992267675230262),(1629,1139544862251368620),(1630,76473561182699992212930731),(1631,76473413397078220452782240),(1632,1058470170803527855),(1634,1135028616763613340),(1635,1121502421832769696),(1637,123709823385689),(1638,123705796304985),(1641,130304678682797),(1642,1085496717980590253),(1643,123709554950225),(1644,12987016787981905813536),(1645,856725237389638869256136818714),(1646,1053944579802652841),(1647,13577348635934797389872),(1648,111225640025577860217970735),(1649,139104396075228),(1650,9187564045973885362352),(1651,914332989407846546),(1652,139104932954293),(1653,136902151110825),(1654,1085491220020134100),(1655,139104597450987),(1656,20334657606),(1657,12765628834750780792858),(1658,86447494243346117275418638),(1659,1117024664621359272),(1660,13355929156955920621615),(1661,1058466322579603590),(1662,1058466322915647630),(1664,1116992773347287094),(1665,1414163272303001629),(1666,136354475475033),(1667,9335169515515353694236),(1668,9298212923638247186507),(1669,316950433453541336762848837711),(1670,1053965468308422745),(1671,13651108587333000847410),(1672,869295895233290408),(1673,8302007727250734317705),(1674,1085491218744606873),(1675,1085491219280551951),(1676,128104850071694),(1677,8634058125027780444298),(1678,9298280541963685331113),(1679,157232109142041),(1680,8486484121854260568154),(1681,1013430323420307610),(1682,9335169524304802873450),(1683,1139543211641471157),(1684,136902150955161),(1686,1080994218401956011),(1687,9150454355355390812312),(1689,1135030261869674529),(1690,13208386729564038815782),(1691,1058466322848104590),(1692,106115154485424),(1693,8744810635517526139046),(1694,130305752514731),(1695,1049465170437791912),(1696,12618707986572659875928),(1697,96768767614991),(1698,1135033563760001095),(1699,74962293209700666021634215),(1700,579425459663898580501503492230),(1702,96768432914478),(1703,96768768565387),(1704,1414199006430904349),(1705,626472622208528154501192302766),(1706,126451958292585),(1707,1058466873409658961),(1708,128650578813027),(1709,1058466322848489614),(1710,9298240006267967209642),(1711,614091105900292572028834799814),(1712,12618581872588350029912),(1713,12618662940687089795160),(1714,12765628834200420999194),(1715,13355924648408021327914),(1716,129205167063215),(1717,132504104591520),(1718,8782600290678451883182326737420302),(1719,869291496448434329),(1720,8707921672962181816463),(1721,1139544311488717007),(1722,1053945129424298158),(1723,69520023853914703256576147),(1724,139104060448987),(1725,1139543212648308955),(1726,132504104657065),(1727,157239759601690),(1728,8590147598),(1729,13872528070710124879897),(1730,1085468127255675049),(1731,1139543761397375122),(1732,136902151102633),(1733,4722848400468722704410),(1734,8486515703133456908449),(1735,7626800101776549144912080545464376),(1736,990912328102273181),(1737,279803768429039432424491483185),(1738,1139547061408858292),(1739,1540297600732454937),(1740,5132063720527541468419681311613080),(1741,626472622319213125292392915116),(1742,544971292731113504),(1743,6789226075724599910535),(1744,76473708765688922161709233),(1745,9298240006267967250602),(1746,120410617364555),(1747,563016481593065532),(1748,8080516174183870578843),(1749,7626495532557135621407211329585192),(1750,1013416030842986649),(1751,1396179110363332663),(1752,576504187979350030),(1753,8486430115490425069607),(1754,1139543212715212976),(1755,126447528566823),(1756,126456051392551),(1757,119857236893723),(1758,10552519480646496944142),(1759,8265123242997524987979),(1760,544988887132012576),(1761,4746653355894328173782950527434919),(1762,981899631356141706),(1763,15033630753),(1764,1630433370859986986),(1765,9150620988537844391975),(1766,28110587830386968389304326),(1767,1058466323519627465),(1768,106114684551225),(1769,157234122432537),(1770,96718788444595699669393440),(1771,11806492703664571342873),(1772,1396148323769171987),(1773,1139543762806513837),(1774,1819518574713471015),(1775,1008919572671488015),(1776,355810761995763744),(1777,15828396409512551776344),(1778,100953940049925979601756174),(1780,252231818252910618),(1781,109412398870107956040917039),(1782,1013431426757140633),(1783,132504104657056),(1784,1117027412326547608),(1785,792729753027199111),(1786,1824026575072108616),(1787,1837537373954220104),(1788,139102986346675),(1789,222109000056931),(1790,4612095881731566329888),(1791,8080367529002653122592),(1792,1058466873409659027),(1793,309521583996843517607345029160),(1794,113813010571345),(1795,932345739992227975),(1796,1058466322915647623),(1797,213858971246598),(1798,8892389113150192607367),(1799,1085496716705767594),(1800,96768768655375),(1801,1013430325634900122),(1802,66498447183652126515789981),(1803,1035951624051876045),(1804,8302021235300837630105),(1805,8117436686676826235034),(1806,1013429227197423769),(1807,1085473625216540847),(1808,9335137998015349260457),(1809,1135012669683630113),(1810,1085495068646301872),(1811,1013430876934668495),(1812,1121528813467697312),(1813,7416487435122425118868),(1814,139104933011676),(1815,1085489020795486384),(1816,38690238179429178918953002),(1817,2176950012070290743302),(1818,9187564039926302974112),(1819,1121520016233693344),(1820,9187491980133442781341),(1821,1121520016233332893),(1823,61479310120983581885907971940762877992),(1824,222654258888719),(1825,11142099159290017587238),(1826,1139543212648169648),(1828,1842015682263474191),(1829,8670987648569691422859),(1830,1085484072322023622),(1831,1396182411850997801),(1833,1035941724151701638),(1834,139104396083376),(1835,13429788193594314154028),(1836,15053101672080754696236),(1837,576519582752784426),(1838,4722884455657577725994),(1839,7261399777570449922909246547361830),(1840,33853944816841031007215656),(1841,33853944816850376856051752),(1842,4612194960923368480800),(1843,2398310943704054120463),(1845,9150404801458388541468),(1846,13651153631026661253170),(1847,129205167022126),(1848,96768164479022),(1849,3288653839),(1850,13577884572536791695408),(1851,138553095626845),(1852,96768433111086),(1853,252231819058216986),(1854,13208332681419029930031),(1855,14314966166514163875880),(1856,27203745788116975902408719),(1857,932341341542989959),(1858,19194306592),(1859,16643792985),(1860,508960090313981977),(1861,131955220553809),(1862,106114953125934),(1863,102816485367922),(1864,138554573062273),(1866,139104126632042),(1867,599233708074473546525510582444),(1868,824256598410469415),(1869,136351656190009),(1870,9298239962829606625341),(1871,4746623651378161906564458566909966),(1873,4722884429816101527578),(1874,19647221518752543628550150),(1876,576510782230208526),(1877,12027736552154121953286),(1878,119857237680263),(1879,37782510950181813489213480),(1880,76169041687463665823301664),(1881,12482994203),(1882,837769592356388891),(1883,13356357003319171670058),(1884,133603213615258),(1885,9298240005716868702286),(1887,15089729417609965043752),(1888,139104060399773),(1889,13651108582384392953911),(1890,2039922),(1891,75264524637605818181296335),(1893,108203104088588605979025455),(1894,102265051414560),(1895,9335142504910961410216),(1896,1288061931168702478),(1897,1771099123350495248398),(1898,8633945489401927565418),(1900,7626800101776696917023053826572344),(1901,10469777441),(1902,16644055137),(1903,777502516148493539412450148399),(1904,2914837795464966094880),(1905,8855491099955487432747),(1906,1135026965348057115),(1907,927843781712404495),(1908,10469466139),(1909,7600896313669523464224),(1910,8486484144393913065499),(1911,15680813396939680383024),(1912,1080969476101775532),(1913,1085473625149341856),(1914,105563317608481),(1915,1053965470992777249),(1916,1013430326641827997),(1917,1080990361922953287),(1918,1117012566838542363),(1919,911198831170329092483483123760),(1920,10552465453950152851488),(1921,9298275991627162722397),(1922,9298239962829606887517),(1923,1134990677303369817),(1924,71032730817082911062605962),(1925,986402131403825167),(1926,76473450479738993033724076),(1927,626472622208528154498507923630),(1928,517963990832734240),(1929,70729798237272470224715911),(1930,157244792987680),(1931,14630215707),(1932,14631256091),(1933,157244794028064),(1934,9298212957725321977899),(1935,1139543211574362293),(1937,1058470170803527819),(1938,139104395731064),(1939,4722911480553876947000),(1940,1103514962096447634),(1941,9298244509318174343337),(1942,9298244509318174482601),(1943,623996742093014357411377053903),(1944,1080994214576505000),(1945,981886983817609243),(1946,1035937327380496551),(1947,72846488553454369890631867),(1948,4722911480553876881456),(1949,911200040096166672034016583728),(1950,73148314112430563477061792),(1951,1139547061341315245),(1952,10552519480646496944156),(1954,1139543762470887604),(1955,1053939631262097546),(1956,106115154485408),(1957,1139534415481405600),(1958,869295344940548256),(1959,8855473083357954695207),(1960,1013424279059169433),(1961,10470228001),(1963,105561236906039),(1964,626472622208523650901498093748),(1965,1085491220019675289),(1966,12618608894186114187343),(1967,106114751733806),(1968,1040445326731919498),(1969,8670987648018593169564),(1970,83567246057501),(1971,1013430327178821832),(1972,73450877631245545411035336),(1973,927825094242934862),(1974,5132063721132262641673766807388314),(1975,13356005721448724906026),(1976,69520134529876093897367686),(1977,1121499123767738538),(1978,1053957225595887754),(1979,1058470171273437386),(1980,16912490617),(1981,856730678146176996341057290266),(1982,8633760840166997958711),(1983,72846414644858892733243558),(1984,10469515297),(1985,1117024664419311718),(1986,414381199000559648),(1987,15033442429),(1988,1008911879848591393),(1989,1020120928945484385440978788432),(1990,981870486714064929),(1991,157236269916185),(1992,111228296568403003400085584),(1993,1121528811319795872),(1994,1121520016233603229),(1995,1121502422168363180),(1996,8855419053355559501905),(1997,7121253956603625078937),(1998,869290946088640665),(1999,106114617417881),(2002,1139543212648112304),(2003,96718788444595699669467183),(2005,12803094261906182365210),(2006,1117024664687747178),(2007,1117024663614005338),(2008,1117015866715676750),(2009,16644964481),(2010,8707921670211926048924),(2012,8670811988390866698375),(2013,12618554836696934580288),(2014,9298023770806375309376),(2015,1085463728806281351),(2016,1135030265225158734),(2018,1117015860943790113),(2019,74962145586224425309110424),(2020,626472622282310626644432699544),(2021,869296444653437081),(2022,9335169526511544615112),(2024,596757829582516451991310893232),(2026,28790423622),(2027,132504104607790),(2028,188023401234511),(2029,8560262142083443318919),(2030,113643749973274493660364825),(2031,576523980396781594),(2033,1504317179809054790),(2034,1558308699096301594),(2035,132503030800430),(2036,72846082603477112577523744),(2043,8634112168222302503083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6e0f88d4f00e1 0x3db24a5c94b19b5 0x304649d84e91d5a 0x15a3bdc77b0c65) (w 0xe5457640578626 0xe541dd4a85950a 0x10c421a86e095db 0x1dce52f8772983f)) (q (w 0x30ce1858cb50611 0x30ee2fc84eb0a0d 0x124e32484930cdd 0x133c47d84cd06b5) (w 0x312671784d69883 0x1dea62dc3250f0d 0x172c3c0477b85b2 0x24a62b58928996b))) (q (q (w 0x19621b4c3690ded 0x1b2c1654cc38652 0x1b2e24d863d08ea 0x33262388ce708e9) (w 0x153e2b9854f1725 0x201a5c9c05114d9 0xa043f84ccf9f1a 0x2a6c3e24cd19002)) (q (w 0x3443fe47c58f96 0x3bd44044cdb905a 0x1d963b2849e99cf 0x1a2a67fc5bb0595) (w 0x15dc4ad4a839506 0x125c3c74d2b827a 0x29e61168a789a63 0x141a6a5c20103b9)))) (q (q (q (w 0xa143d243318662 0x23a46a84d4f8f16 0x33fc5f783d891d3 0xb226a8c0e30802) (w 0x1704273863b0a8a 0x1f522dbc5f90b6e 0x101c1fe4bb5976a 0x16ba6f3c42b085a)) (q (w 0xbc4477456d8ada 0x1b5c7058e7e8b5f 0xbc4028898f15c6 0xdec0d8855091df) (w 0x17403188ee9c7b 0x16bc16a827d1c8f 0x19cc36682ff0602 0x215a2d7c2f100a2))) (q (q (w 0x270242bc6451d8a 0xf744d58917172a 0x392e1bb8e4a9383 0x1c0718aaf12f1) (w 0x9e01380b6955f 0x232e72281891195 0x3946258812b09ad 0x228a588c4cf1621)) (q (w 0x39a60d781f102fe 0x30ca73fc9c50a95 0x3712749c30904ae 0x112c5ce4dc58092) (w 0x242c08a4445888a 0x2e76745879a9217 0x8dc6c2846b03dd 0x2074687881a88d7))))) (q (q (q (q (w 0x1eda745c8171042 0x3e22750c8350246 0x254441a4ea79dea 0x27ee10089fa92a3) (w 0x24ca75ecbc50f31 0x2f7c5e94933864a 0x12b462b4ec991ea 0x3b5e632882a98af)) (q (w 0x31943e8482f905e 0x3bd602888aa98cb 0x20be2d983f5105d 0x3ed2790cf5d102d) (w 0x3a7417f4f438366 0x320440f4e9d901e 0x3d560d7854a9903 0x10123b6c64f0ed9))) (q (q (w 0xd8c37a4f6d8832 0x22b445b4f89906e 0x3ec44d48fc0916f 0x2ca61a38b289f1b) (w 0x7c2658c1811961 0xc6c513451d8a3a 0x3e86011896e944f 0x394a7d1c5f7017d)) (q (w 0x25047294fa98006 0x3e428c49418096 0x394e16482cd1bf2 0x2f8a57fcaff0285) (w 0x23a452c4fb18bba 0x4b47a4829a91d3 0x3d267d98fa28537 0x3e1c3d34fb58bee)))) (q (q (q (w 0x3ede32287a49f0f 0x3b443c64fc18f4e 0x5b479a8a8e9f87 0x1e4c6dd890c82db) (w 0x1f141708832951f 0x1afc49782c108ca 0x2a3a170cdbd0cf6 0x464097812d09de)) (q (w 0x1dd41bb8a971552 0xefc1e0831b065e 0x12e23bac93507be 0xc5462a812d06ee) (w 0xcec46a89ef0626 0xf041df877518c6 0x27ba25cc93507be 0x74631833b198a))) (q (q (w 0xb866dd82e08eeb 0xc0c13a82210f26 0x11ec66285330b46 0x350441947c58232) (w 0x1afc38182c10c4a 0x36f4170867b0cfa 0x329a170c7931b76 0xb841108275052a)) (q (w 0x643e289ef085e 0xeec6af893b06ba 0x1641ef816d0eea 0xb8649a812d0232) (w 0x3ada312c85710b1 0xeec424884f1e3a 0x294c76f834d0c8a 0x275c537893507be)))))) (q (q (q (q (q (w 0x1dbc08a867b0d7e 0x4b41708f2f13de 0x1641ef878f0232 0x3d32170c9350c4a) (w 0x235426b8e2f0426 0x24d41ef84b905c2 0x17dc2fe89c71f46 0x3e8a170cfb50bf6)) (q (w 0x35f417044b9926a 0x193c3cd42e19f6a 0x2fc3bac7a50c4b 0x3c3a42bc9a90f8b) (w 0xb8242cc9a90bf6 0x168242bcfb510ae 0xa6414a83df158a 0x2aa45e8845294df))) (q (q (w 0x29bc18188f51e96 0x29be1ef8a751352 0x3d2c26b8bd111f5 0x18f247ac3df11ea) (w 0x27bc4d48a8f9be2 0x3322554ca7511f6 0x24ec31e800513b6 0xf7c2668bd10696)) (q (w 0x1ecc21e8fe897a3 0x36f262ac3df1062 0x1c542314ca78d06 0x1c561fa8ca701a2) (w 0x1c5638a8bcb14cd 0x1640248c550f46 0x3447d5846494cf 0xefc1ae87ff0f32)))) (q (q (q (w 0x9d4110800914ce 0x29e1ef878f014e 0x29c003806f1a35 0xcb419785a31386) (w 0x11ec563831b069a 0xc4c5e889ef17c2 0x29bc47a81191552 0x215c1ef829b14ea)) (q (w 0xb842fd89a910b2 0x2532053c7971f6a 0xa5414c814304e2 0x9c479f893484e3) (w 0xa7414c80bf0286 0x29c3cb892b052a 0x11b425b40a79f6a 0x15ac2a480f90842))) (q (q (w 0x26646718b6319de 0x50c02582951256 0x13a45bc82c90596 0x12e42fe8ddb1afa) (w 0x2fc7da80a71f1a 0x35dc07442718bee 0x35f47a18b790596 0x311c6bd8ce30ad6)) (q (w 0x17dc7db80be8537 0x9c4096829b0f4e 0x9c67da85fd014e 0x9c46be8b7914e1) (w 0x24ac7da80a7188e 0x3b3c7da40a79f6a 0x29e0538299052a 0x29c138cfc1017d))))) (q (q (q (q (w 0x17ec7da8def0bee 0x20446878806814f 0x2e6214cc80d1016 0x105c5aa429b8946) (w 0x25b214ecadf147e 0x14ac65642e18282 0xc644b28cec8973 0x34b4170857c8a57)) (q (w 0x1d0618a87408fff 0x168a408c4370989 0xa7c13a45298a52 0x3cf242bc0a502c2) (w 0x3b8a20ec4d5083a 0x3e043ca48598402 0x1f564d487d4929b 0x31e2039c07300a1))) (q (q (w 0x3e3402841ab8356 0x26663248c7692cb 0x2da2251c4a315bd 0x19546ea49c38c96) (w 0xf601e80508cab 0x15a50ac6491429 0x193c64a405786a6 0xe7e1cf8c4a94cf)) (q (w 0x18d2537c6451fb9 0x334c7aa46358ca6 0x2b7e2fb8f729553 0x1c821baca6106e9) (w 0x5045d747218ca6 0x2da64d48bb496c7 0x24ea4a0c0451281 0x48c22d493b8006)))) (q (q (q (w 0x2e663268f3888b7 0x3a7251cc20f1471 0x194c6854baf80a2 0x162e32b858a976b) (w 0x18a2323c6471f15 0x195c30246298c9a 0x195e3278f3a8c0b 0x2ea43dc65110f5)) (q (w 0x14417f40bb8ca2 0x180453342ff85e2 0x299e3268f268ca3 0x1dea322c6451969) (w 0x9046a8464b8c96 0x250600189408ef7 0x2f725e5cfad1db1 0x48c7444bd18ca6))) (q (q (w 0x2a560a08a9497bb 0x171a1a2c64f0689 0x1b46f945c799fe 0x267e285899e97c3) (w 0xb2c31e85b7011d 0x1db621b876c9897 0xb8c019800d0469 0x454088826b04d2)) (q (w 0x1b5434186b505fa 0x31de0fb8e1098ab 0x135216fc2df186d 0xa7431e4c37825a) (w 0xa7605383a30936 0x3de263cc35d1fc5 0x1e943e280bf0936 0x3d2414e827119c6))))))) (q (q (q (q (q (q (w 0xa762fd87c504e2 0x1e8a64ac12d0f19 0x1eac6714ca78bf6 0x1f1405383a31f66) (w 0x32d665385a704e2 0x20aa2b7cde50add 0x240c74f87151172 0x1c563c781150cfe)) (q (w 0x11ec269842f1eb9 0x1bc42b783c50e2a 0x45433e867f0e06 0x34e449581f71aea) (w 0x17f46be8143052a 0xa7405383a31bb6 0x1f14096812f0232 0x32d465385a704e2))) (q (q (w 0x2fc3d2864d0f42 0x7cc0b28d2a852b 0x8444ae8d390286 0x19c3c780bf1f66) (w 0x29c138829500b2 0x29c46e8f4c814f 0x2fc7d980a710ce 0x1f5c32687d2814f)) (q (w 0x1ff43268800817f 0x29e2fb80a682cb 0x1e3a138c6530f35 0x124c589415b82b6) (w 0x1e6a14ac8911e0e 0x20bc4a1429d9122 0x1eca38ac9551326 0x131c21c8f070902)))) (q (q (q (w 0x26cc73447c58992 0x23766fc8142905f 0x2a92417c82f1835 0x368c0f845818b02) (w 0x1eb4147880083e3 0x257614288889287 0x26ce40b80d10fe5 0x125a65ac0d11ac9)) (q (w 0x3ccc0894cc5834e 0x22b40894cd39b7a 0x33fe6848832915b 0x206441b8bc91399) (w 0x8d2684ce91104e 0x4145c04d0b8496 0x3f144094d2b8232 0x334666887dc9a73))) (q (q (w 0x1fac407828110a5 0x18fc4f883069a83 0x209c7c4881893e3 0x20c41b18d249aa3) (w 0x22ac4b2864f0dea 0x25962c181130d02 0x214a09ac13500fd 0x3596411883d17a2)) (q (w 0x44a6bac2811385 0x12044124a5794ae 0x35f6033881e9aef 0x11e26bbcd77102d) (w 0x1d3a627c477189e 0x15426decdc70732 0x249a61ac549186a 0xc6c7ea492786f2))))) (q (q (q (q (w 0x239c1624dd58d66 0x239e1fa822d08ce 0x1fa6f2cefb103d 0x113c5ec4def8052) (w 0xf344024bd98836 0x83c2944df3901e 0x1a661c486988a53 0x131426483cb1bed)) (q (w 0xafc01c81a09c23 0x38469141a18582 0x3a267638f669c5f 0x50a748c8f91ea5) (w 0x245437f8e9d8542 0x12c47a9894d0dff 0x233c6f788fa9d6f 0x12a4258813f054e))) (q (q (w 0x23843cb4def895a 0x3b3e3c888e18f3a 0x2b94635894d014e 0x25343c788cf19ae) (w 0x12b42588f531d22 0x166c2984ae59d6e 0x26d44264cd786a6 0x204a4dac80d0fd2)) (q (w 0x144407880b178e 0x12b42548522978f 0x27645b845239842 0x3e143c949d987ea) (w 0x276402880a705c2 0x4641fa81c9039a 0x276426f879c93b3 0x335c610847b09b2)))) (q (q (q (w 0x73465b813d0a46 0x308424d87990f3e 0x276665b87a28a47 0x39fc2918cd7839a) (w 0x1e42291c1cd0392 0x2fa4387875b187e 0x30fa387c79907ea 0x1f2c3e1822d1302)) (q (w 0x73430a863a9303 0x1724387878c97d3 0x11ec0538be90c42 0x126c66b85230962) (w 0x9fc4c0470f9842 0x26063e387a90f86 0x1e5416b8f6510d5 0xabc31085c91302))) (q (q (w 0xabe028849b0962 0xbea4c0cd1300fd 0x7dc4c08277156a 0x12b425484b10282) (w 0x46443549819842 0x1e540fb82d71302 0x308429182af00a2 0xabe0fb8141027a)) (q (w 0x1f0c1fa822d12a9 0x126c25882af0f96 0x73431d85c91842 0x335c38785f700a2) (w 0x32dc0e482e0855f 0xabc2fb8793039a 0x148e5678cf2855f 0x1c3e19284df1515)))))) (q (q (q (q (q (w 0x252a0b5c16b0221 0xb0a4a5c051159e 0x3ecc48349818336 0x19ac56e8dae920f) (w 0xf1426d4ab58cfa 0x264c4df8c3e959f 0x2fa6053879095bb 0x201a610c4e116e1)) (q (w 0x15ba61fc7b304fe 0x3ad43f1456f94be 0x335e68c878e94bf 0xb32689cd690f1d) (w 0x4747544d199d5a 0x20b440787d300ce 0x360c3d94e9180a2 0x360e02888071062))) (q (q (w 0x1e544fa8eef0c85 0x154c05380511b52 0x72c1668577039a 0x272c26983c50c7e) (w 0x3ad60a0863d0bee 0x20b44258d0f1085 0x8042c8485190a2 0x1d6c33688511d6f)) (q (w 0x1e3c3ca87830c86 0x29c0288c8d0bfa 0xb2411081cd0aa6 0x18fc2bb8b6b0396) (w 0x17dc4e584d3078a 0x214675a81410c7a 0xb345b5cfa901d1 0x126c2fe81cb184a)))) (q (q (q (w 0x5047a288510962 0x3ad62fb8c8e991b 0x3a276cc1411e89 0x3bfa76fc2cd184a) (w 0x3a4414c8201127e 0x190c3c789930cda 0x1442fb87531726 0x2f4164822108f6)) (q (w 0x72c76f82cd008a 0x126c75a8ed90aa6 0x1d4e05388510962 0x20c4415870f1051) (w 0x205c7ef8820927f 0x72c16680bd0ea6 0x11ec05380511db2 0x1d4e64688510936))) (q (q (w 0xfd47ef8b0f12a9 0x1d4e2fe87529043 0x12a447d8a1b19c9 0x2e142bb8a07055e) (w 0x17ec62b88510ea6 0x33dc44c84d88ea7 0x3236090878a90a3 0x1232672c25f0c79)) (q (w 0x33de2638881086a 0xb2c166823b1865 0x2fe472186609d23 0x1b5a5fcc27904fa) (w 0x2a5a587cae3161e 0x110e22184490bea 0xe1e1c3838f0a75 0x5f60be817509e9))))) (q (q (q (q (w 0x2a5e08c84d718f5 0x1d2a2b6c3170ad9 0x1fe23a5c3191356 0x1fa2721c7fb09be) (w 0x39ec3f24cb99972 0x3b660cd88a69d6b 0x2e365c68dcf0631 0x85a6e7c1e70f1d)) (q (w 0x1e3a76fce451196 0x22fc5f74ee380da 0x15ac58a8af89ddf 0x15ac6b88ede962b) (w 0xbdc6aa86289ae3 0x1dac3bb8b490bf2 0x2d2633986cd0e9a 0x4846aaca110f15))) (q (q (w 0xcf45a44efb8f2a 0x1e9474d87a717fa 0x11ec77d87a100a2 0x1e544a68c7b0962) (w 0x3c3e240877c9693 0x1e5278ecd4703e5 0x2d6444b4f27814e 0x34dc1ff80e7112f)) (q (w 0x1b47dc4f2f862a 0x3847c08ad89e67 0x14413b898d130e 0x26360f981f7014e) (w 0x20d430dc28f0c35 0x20da79ac7b7108e 0x397442687b90c36 0xd7445d8d051e6a)))) (q (q (q (w 0x266c1e183c507be 0x87c13a80a50042 0x29c028813f046e 0x7dc74181a50322) (w 0x3ccc2fe806d03e6 0x9d230dc1630bee 0x313c1e182c70042 0x58c741806d0bf6)) (q (w 0x39742aa88489337 0x1446d0879f0a7e 0x17f42fb8191014e 0x83c3d086430e7e) (w 0x29c028861b0286 0x1b40f98e83034a 0x1e8c0b185fb1e66 0x58c4c6899b06ba))) (q (q (w 0xdaa30dc5fb00da 0x26361c581c71862 0x137c0ac82e70f9d 0xdc0ba898d0a7a) (w 0x1a2c35181df1886 0xb9e12886430e7e 0xfe40ce817d0f39 0x14e416482210b6a)) (q (w 0x190c39982e70322 0x2b641288a6d1326 0xb9e7c087a310d6 0x67416483f9177d) (w 0x137c72e817d0322 0x29b44c986430e66 0x9443d1879d0a73 0x3e04173886b15b2)))))))) (q (q (q (q (q (q (q (w 0x1e8a173c45701c2 0x6e40de81590a72 0x21ac12882cd0322 0x1a8c3c7826315b2) (w 0x56605380510d16 0x127423a8f6d0205 0x56408c8c7b129a 0x98c1738c4f06ba)) (q (w 0x1e3c2fe800b00a2 0x17ec0538f270c36 0x3e0457141598746 0xb9e62780bd01c2) (w 0x7542a98aad09e9 0xb9c1ae8e5d0a76 0x27cc3d1879d09be 0x1cfc399815903ee))) (q (q (w 0x186c3c785fd0c86 0x17ec05380511e4e 0x14457141598f3e 0x313c0708f81017a) (w 0x3c9c053815906ee 0x56600280030bf6 0x3cdc0a185471949 0xf7461783830356)) (q (w 0xb9e0018313065e 0x34fa1eec1f715b1 0x13a40ac80a705ce 0xb9e2fe818d0bf6) (w 0x63417385f70a5d 0x154c73a42e78bfa 0x1d340ef81910a96 0x1a2c33980590d46)))) (q (q (q (w 0x1e3c4fa83c1158e 0x2f84189832f06a6 0x17dc297852d11d6 0x17ec27480a700a2) (w 0x10dc214452d8a12 0x1e643d2879b07ea 0x14445587070f46 0x6247e88539814e)) (q (w 0x17dc2fd8d1b0a66 0xc79385fd0a5a 0xf7c29c461b82b2 0x17ec30d801d1abe) (w 0x3c9c2fe852d0bee 0x39b43d3401d82b2 0x1e8c29cc7990f4a 0x23ae53689930c37))) (q (q (w 0x6400d82750442 0x1441ef8edf0782 0x14b40d585f7014e 0x13a4793815905ce) (w 0x7479985fb0bfa 0x3b7c4ef82a49337 0x358a556c0a71ae2 0x14cc42b8d050f8a)) (q (w 0x29c02883c506a6 0x29746cf453382b2 0x23ac11085330782 0x22ac38388d7155a) (w 0x6ac2fb80a700a2 0x13a40ac82e70a5a 0x7479985fb0bfa 0x6ae4cd8f271176))))) (q (q (q (q (w 0x9d41108fcd11d5 0x6ac19780230042 0x14429685f7003a 0x17f40ac8f27014e) (w 0x31ea00ec2e70bf6 0x142c31441ab814e 0xb9e3d2879d0f4e 0x14b671c8bdf09a9)) (q (w 0x284a299c1191c76 0x2a5c26a8ca3083e 0x14cc1738ae50ea6 0x6ac17d87a1129a) (w 0x1b543a6876b0232 0x2174345867315b2 0x17f479380a700a2 0x69477842e784ee))) (q (q (w 0x1b40b18e8303e6 0xb9e05382e70f1e 0x23aa299c71514d9 0x3684314c0a700a2) (w 0x8409f82750442 0x17dc0d2896f043e 0x58c7418f3303e6 0x17ec00180a700da)) (q (w 0x1e7a10fc2e702b2 0x264c3cc879d1a1e 0x17f4053805114da 0x1c562fd87a302b2) (w 0xc00c802112dd 0x9d400d8fa08f8b 0xc38a82210f8a 0x1e8238ac2e702b2)))) (q (q (q (w 0x6442a585531d6e 0x5840b68c43078a 0x17ec2748275028a 0x19cc3a689f50f1e) (w 0x3f920b0c0a700a2 0x1544166835d017a 0xf0c00b818e82db 0x365430d47c5986a)) (q (w 0x77c02c87c50a8e 0x264c34586a30322 0x5b43d1461b94da 0x186c2a585531dfe) (w 0x27d43c782e7003a 0x1d3445587130436 0x17dc05380510ce6 0x1c5413982370442))) (q (q (w 0x17ec2fe84e9043e 0x1e620b6cf2702b2 0x1e8445084ef108a 0x29401083c1078a) (w 0x17dc0b681610032 0x27d445587070e2a 0x29c02882e7043e 0x17ec2fe81591e4e)) (q (w 0x22ac4488de282c3 0x6ac2fb8d0502db 0x841e083c507be 0x29c0288019014a) (w 0x86e0b085fb02b2 0xf7c0d583c50539 0x16a4053805102c2 0x87e2fb816107be)))))) (q (q (q (q (q (w 0x9d411085fb0c51 0xe0c2fb817f1196 0x7341cb897d042e 0x87c53e85a30b3a) (w 0x56400180a70436 0x2eda10dc161003a 0x6ac53f83df11ea 0x2de413a41ab8232)) (q (w 0x29c0288ad904ee 0x7dc74181a51e4e 0x840b181f3041e 0x1b40ac800312de) (w 0x58410d8f330356 0x116c3cd401d803a 0x20c20acc7990f16 0x73c2a44161978a))) (q (q (w 0x1c1c21440438086 0x86e77281108357 0x25a10fcdfd1051 0x17ec1234097852e) (w 0xc789424784ea 0xb9e1008720853b 0x14432786491da9 0xc0358f708707)) (q (w 0x16a6053894c872f 0x17ee18d80591215 0x174c444840d0c59 0x1b3417d8acb0dc2) (w 0x163c28a86730eee 0x18ba30dc6730e9a 0x278a314c2fb0b0e 0x181e144828d0c0e)))) (q (q (q (w 0x357238ac28104d1 0x24c423147219552 0x135c70e84d488c7 0x229c7208dfa8f8b) (w 0x138a422c19b1172 0x4ec3468e410d3e 0x21140fd81ff0cc2 0xdca346c19b1bd6)) (q (w 0x270c3d3437387ea 0x1cac2e78c20908b 0xd941b18665147a 0x7c460c84e88b9f) (w 0x6bc4de82110d1e 0x20dc291881883e3 0x1924240866e8a47 0x16247018a9e90af))) (q (q (w 0xf446fb48a18b0e 0x38ca45cc88f1b82 0x6bc39048bb9802 0x23ae21b89988e43) (w 0x243e68f8285121d 0x30ca498c3c51c11 0xe6425a497d963a 0x1dbc7ad44b590ce)) (q (w 0x38d43b749999a2a 0x3c224cdce290932 0x1cfc34849bd9c96 0x3642348c64312c2) (w 0x312446a49e3894e 0x28f60658ae293eb 0x297619284370855 0xd7423d86ed075d))))) (q (q (q (q (w 0x11c2376c47908ea 0x19e41ae871b1076 0x1bb405e81130dea 0x1bd65c28ede8ddb) (w 0x32fa11ac2b90469 0x6bc660896d1ca6 0xe3c452483b814e 0x2b8c15c8268871f)) (q (w 0x2c12452c68b0d6a 0x29f6290815f041e 0x29fe00f80191145 0x124a54bc28504d5) (w 0x4bc3e24a9f879a 0x282650484d89553 0xb82152cfa50549 0x2682556c1a50ea6))) (q (q (w 0x13c4b743f787ee 0x4f424b49a18786 0x2ba2582c57d1a5a 0x2e94565877904a6) (w 0x2b2e0078bbc84a7 0x13fe0f984ff0781 0x168a152c2a51c89 0xcb461744ff89fe)) (q (w 0x2ba415c86d697bf 0x3006178805115c6 0x176a610c12f1ea1 0xd7452545db8b2e) (w 0x129c1f584771497 0xfcc2da4c2f9852 0x1d1432c86db0452 0x161c2b489250e86)))) (q (q (q (w 0xdc00781c502f6 0x34d40f18c430686 0x190c399868b0d46 0x396c1c58a6d1326) (w 0x10842f5403789be 0x8a61ef89ef0eba 0x3ce07a80f30d89 0x1de207ac9a50f1d)) (q (w 0x12c426a43438b96 0x182c17c85928717 0x15a626f8a4c87e7 0x15ac59b8a2308a5) (w 0x1b162a989d48bd7 0x18ea36dc5f90f45 0x33cc388873f0d8a 0x11f423f89228d8b))) (q (q (w 0x1d0e0cd8e308e23 0x8b4111822b0d19 0x190c3a186a30e7e 0x944330468d8d16) (w 0x2f0c53e8a388e8b 0x1d762758a950562 0x3542492cd9b1975 0x26ac09980e112ca)) (q (w 0x167c2d18cad078a 0x97c2ef82b1031a 0xc2c08c80a71896 0x1641838a4f14ca) (w 0x35a464582c7017a 0x24dc50687a492cb 0x3f1a4c9c67d10ee 0xda2506c57d0626))))))) (q (q (q (q (q (q (w 0x3e0c232815306c2 0x34046f48b0f1f5e 0xc6c19e842b085a 0x35e423d8c4111f6) (w 0x17e45e58a0d0c7e 0x322c6cc82771326 0xac40c585df0b92 0x35a44b28cbb04be)) (q (w 0x24bc1838a4f14ca 0x19f438188770cf6 0x2f41858119021e 0x3602087c0a700b2) (w 0x43c3dd87bf0c9a 0x293c53280bd12ca 0x1e42087c059060e 0xc2c08c82211482))) (q (q (w 0xb2c053830704ee 0x312a087c059021e 0x60416381430bc2 0x43c0f9418b9962) (w 0xc1c5278c8b0316 0x43e1838a4f11fe 0x50c60c85e11979 0x43c108820d0412)) (q (w 0x6bc2818758821f 0x1142818a0e8317 0x1160d782c91812 0x4421b0c42f14ad) (w 0x24dc1b0883915a2 0x4cc5ce85f5016e 0x1640098d190936 0x2453f81671146)))) (q (q (q (w 0x20ec274818b008a 0x3e41648c2504b2 0x154c60481af017a 0x43c31d863d1976) (w 0x32fc181811903ee 0x116108820d0286 0x4640c5cfb315c5 0x2f42f28211197e)) (q (w 0x50c022825b0596 0x2e4431e4045841a 0x97c31e80f90266 0x23fc185875d130e) (w 0x13dc39781af124a 0x43c0228307014e 0x29c02284f70bfe 0x6941704045821e))) (q (q (w 0x116053810f008a 0x1f92087c2710f41 0x231a1b0c7eb0ca6 0x5040e58d950c2a) (w 0x29c17081c9060e 0x7242ee8d2e85c3 0x62a1b4c0a7118e 0x17cc7e4418b8bba)) (q (w 0xb3405e80a70316 0x28620c5c2e106d2 0x29c184830b1566 0x3cc469744f78282) (w 0x4f4053863f1c5a 0x13dc08c818a8a07 0x62c28c854e8317 0xb2427b850301f2))))) (q (q (q (q (w 0xb840228369059a 0x233c1aa80b48317 0x3ab40568c2111f6 0x30cc258849b184a) (w 0x29c0978e9111fa 0x2d662b82e10282 0x62c4d4896b188d 0x9a205ac0a7016a)) (q (w 0x10dc3c8860d1116 0x8842e487a50f36 0x73416489370c76 0x219c61982770556) (w 0x2d40a083090616 0x39ec3c8418b814e 0x11ec3b6879a8a9f 0xb240e5c1cb0c7e))) (q (q (w 0x46405a854f0442 0x177605382770316 0x177405e81cb0599 0x9dc0c58119016a) (w 0xb3405e854e8397 0x172462588c70442 0x46405382e10396 0xaac3d282770316)) (q (w 0x1e94408879a8397 0x44449b86790e36 0x18fc65b80bd08f6 0x311c0e481cd059a) (w 0x62c08c81cb060e 0x1ed20c5c0b505c2 0x72e44787e514f6 0x24dc0e5888f1079)))) (q (q (q (w 0x140c65b847b1a0a 0x29c1838c47039a 0x13dc08c80b5008a 0x62c1b482c90442) (w 0x17cc15840b585c2 0x62c05a813d0282 0x208205ac0a705c2 0x4cc2538799021e)) (q (w 0x1e620c5c47b0f46 0x62c24d8c41144e 0x1e8c4d4854906ba 0x18dc2e489c508f6) (w 0x50c67581870312 0x29c4b68c33016a 0x9120c3c5e50be6 0x61c53881b9000e))) (q (q (w 0x11405385e512da 0x5b20c3c5f3016a 0x2c6c648810f173a 0x464037842f099a) (w 0x151c0d980050c42 0x33ac0c281891866 0x17cc0a1896d048a 0x32ec31d80a7008a)) (q (w 0x62e4d480b5030e 0x4fc12b8f31060d 0x61c31d80450316 0x20404e418b9352) (w 0xa8c130409d8846 0x188426681328367 0x50c67581850312 0x25f407c809d0366)))))) (q (q (q (q (q (w 0x61c0c582cb0592 0x194c413409d816a 0x2f743d040f9905a 0x3b4a0c2c7990f16) (w 0x1e6c3098aef18d6 0x4640c8863d030a 0x2db44b680bd1866 0x2cf44d480a70f1e)) (q (w 0x1141658a710a8e 0x25b431e85e30c7e 0x33ac0fb85f3014e 0x2d404e8b6d0286) (w 0x389c6358956830b 0x41c099878f140e 0x20c0dc857100aa 0x6144f082c7000e))) (q (q (w 0x33ac0c8811903ee 0x178c0a1896d1866 0x27431e863f16da 0x2d402280a70be6) (w 0x1cbc5f283068107 0x285a04ec0a712da 0x267c3ce4185814e 0x1e2c3d28fb31b72)) (q (w 0x1e3c3c880a70f42 0x61e0538083008a 0x19f40c8866b0d71 0x62e0a781150cee) (w 0x353c1e08dd504d5 0x1642778d1718d6 0x2fa43ce814f0316 0x1e3c08c81870106)))) (q (q (q (w 0x2d8c50c418b808a 0x29c0c3818b0612 0x17fa0c5c083008a 0x286412f82571896) (w 0x6ce04180a70612 0x6e62f0823b1895 0x1e6a0e5c5bb0bfd 0x6e42ff423b8316)) (q (w 0x9dc18382150286 0x130a130c0b5014e 0x16ec1e2863d08f6 0xa940c68a710b46) (w 0x6e40a18215060e 0x2d402280a70bfe 0x98413586b311ae 0x61c3c78119029e))) (q (q (w 0x1140c580831a0a 0x1e443ce81b30476 0x96c65d4187814e 0x13220c5ca711786) (w 0xc6c61d41b38c9e 0x9a435987070856 0x8ee7108a710442 0x12da130c5471ca5)) (q (w 0x2e841ca825b165e 0x986130863f0c76 0x1e2c76e845b0f31 0x20c099849f0f36) (w 0x60411d42e18372 0x854290830704ee 0x2d402282e10286 0x20c682818717d2))))) (q (q (q (q (w 0x33bc11487aa8303 0x17e404185eb19c6 0x1612114c1870302 0x10f4418423b8936) (w 0x10ac21683f50f66 0x310400a802a85c3 0xc6c61d84cf11f6 0x31ac613870905c2)) (q (w 0x133c31d85970476 0x237412d84510936 0x46409f8b63060e 0x17e415687a30f1e) (w 0x29c40418181030e 0x3a5c02280b50452 0x29c2fc822914e2 0xae0c380b5008a))) (q (q (w 0x1e343d280c5121d 0x1b2c0c0c7990f16 0x8842fc809d058e 0x4b401581870106) (w 0x3af2114c04517d2 0x11ec0b5436989de 0x1e8c04183688847 0x19f438181870bf2)) (q (w 0x8a416580bd0222 0x151c59e43698232 0x28bc6bc8f590bd2 0xb242fc83690936) (w 0x2d4022822914e2 0x61e01581870106 0x20c015893702b1 0x61c0998765030e)))) (q (q (q (w 0x1145b181848057 0xc2404180a71432 0x23140f0402b8056 0x15ac13085488107) (w 0x277c63580828267 0x8640b48ead1e3e 0x5140f4817f0286 0x7dc053878f1572)) (q (w 0x23fc1848119060e 0x2f40158045016a 0x3ab41988f1e8107 0x38ac5ec802c82b3) (w 0x165c28381591222 0xb1c6fc825916fa 0x6e42ff813314e2 0x29c4d482150286))) (q (q (w 0x20c09783071572 0x11405a88ff0612 0xfa41df41338056 0x15c42a38871066e) (w 0x17fc0c5896d0a0e 0x5a60c88ed282b3 0x30942a88cfb1ec5 0xfa41e08c6b02d2)) (q (w 0x1e3c4d7857100de 0x72c65d417f817a 0x17e419d817f14e2 0x31ac0b4415982b2) (w 0x151c71583c302d3 0x1bc0048c250102 0x564189857d135e 0x20648880bd0f1e))))))))) (q (q (q (q (q (q (q (q (w 0x3d1c2a3865b02d1 0x17d456f804b10e2 0x2f40fb878f0102 0x12e10c818917ca) (w 0x11c4040c6370c41 0x3d1c20284470a8e 0x17cc56f8741073e 0x11410c818917ca)) (q (w 0x2d401588ff060e 0x245c6c389c882b3 0x1405385ff0662 0x16e431b847082ff) (w 0xb1c2a3817f1896 0x56410c818917ca 0x12c00180051d5a 0xc1c08c812f0106))) (q (q (w 0xc2409980a71572 0xac02280b511fe 0x16ec28c863c82ff 0x5fc164896d0aa2) (w 0x4cc5f28ab9014e 0x2d447f8307008a 0x16ec0c5417f8056 0x5640bf8a711976)) (q (w 0x12c00180051d5a 0x4641838ab9014e 0x23fc1848083025e 0x4cc0158045016a) (w 0x2342dd89e08097 0xe545d183188107 0x20c538854908da 0x12c31f863b0842)))) (q (q (q (w 0xc240978ab9014e 0xac02280b511fe 0x98472681688097 0x36542108a5517ca) (w 0x1e3c55c863f0c76 0x4bc08c830703ee 0x11405a88ff0612 0x151404e41338056)) (q (w 0x13a428081330ad6 0x12c2db84eb138a 0x2812025c0bd008a 0xd143cc409d9b72) (w 0x2a440c587a51372 0x2742fc85f50f46 0x1e443c6895718d6 0xb340c8878f014e))) (q (q (w 0x2f943cd82cb0442 0x106c016409d83ee 0xc25b8ba3015a 0x33bc2ba8f4701ca) (w 0x96c11c82590c76 0x85455e88dd0372 0x12c16682cb013a 0xc1c1848119025e)) (q (w 0x2d40158ab911fe 0x1e82015c0a7008a 0x193c32987a51352 0x5e40f0402d8f36) (w 0x19f4335814704d6 0xe0a025c67f1206 0x286c71d409d8ca6 0x34448740b58956))))) (q (q (q (q (w 0x29c3f4812d0fa2 0x4ce04e883700a2 0x4cc380842f06e5 0x8b4142809d106e) (w 0x27602880a70fd2 0x4ce028802b16e5 0x14418482a31f81 0x17c4779805082b3)) (q (w 0x1440ac8fc10552 0x2af42f841698266 0x5a4186813302b2 0xc24028413380a2) (w 0x5a6015805082b3 0x19343f6417f8be2 0x61602880a70fd6 0x1e7c0cd817f0f25))) (q (q (w 0x20d4324884882ff 0x1e940978624830f 0x19f433582691a9e 0x26a411080bd0222) (w 0x46402882c9059a 0x5fc5b98f870317 0x3f020dcc1910266 0x62c0dc81cb80e6)) (q (w 0x5fc099819116e6 0x5fe5f480508267 0x26a47c341338266 0x1f9432487ee8317) (w 0x9b20dcc051014e 0x53c453869d0cd6 0x17d40c381b903d3 0x61e0fb8221126a)))) (q (q (q (w 0x61c3128f2500a1 0xb402841878266 0x1641e08c6a805b 0x29c0c087908373) (w 0x144096812f1352 0xc220c0c221145e 0x2cac0c38181151a 0x60602882150426)) (q (w 0x8a602882571579 0x60411481cb0611 0x17c40c0c051030e 0x3ec45f28242830f) (w 0x74c7d98051014e 0x14401581870302 0x26a43ba4181830e 0x29c0158242830f))) (q (q (w 0x3eca114c25700a2 0x29040bf42438be6 0xac40c68e2518d6 0x8a42d382431d8a) (w 0x9dc12b802d025e 0x29c18583070232 0xb60c0822100a2 0x3e1c7e080730be1)) (q (w 0xb402881810616 0x6060628de8805b 0x27d2114c49b08e9 0x72c185424387be) (w 0xefa12bcf8700a2 0x2c74028425b87be 0x72c10982150286 0x72e02882571f0e)))))) (q (q (q (q (q (w 0xfac67842579f82 0x1e743c88c15114e 0xd3431b833903ee 0x8ec18d8b1f065e) (w 0xb409980a7158e 0x23ec254849b1352 0x1e5c12b84ad00a2 0x255a11dc257125a)) (q (w 0x18f46f8834b0372 0x27bc712811903ee 0x4cc47a8a7507be 0x1e5c12b80511352) (w 0xd5c54742618476 0x9843cb8a7513de 0x14412b89a90476 0x311c09488668477))) (q (q (w 0x26a40538141027a 0x1440c382568253 0x29c211dc23b030f 0xc6c28342619bb6) (w 0x78c39d853c865f 0xac219bc14f09be 0x29c1858307025e 0x1444d4833980a2)) (q (w 0x1445eb8aa717ae 0x31ac7a98956868b 0x50c5ea84b11842 0x15dc02881f70e32) (w 0xe8c0c383450aea 0xda612b81330476 0x19dc74f8bb912fd 0x2e44185811900ce)))) (q (q (q (w 0x12c401583d907d6 0x17845ea8a2f08f6 0x26a40168133014e 0x61c11d83a300a2) (w 0x15dc1b4814304ae 0xd1612b8187068a 0xc1a1b4cac504ad 0x95c028863d04be)) (q (w 0x349404e87b886e7 0x26a42c180d10d8a 0x27611d805104ae 0x20a43d982850d5d) (w 0x2743f1882b1062 0x14412b89a9014e 0x3b9c19b409d8aa6 0x29c43fd87dd0ff2))) (q (q (w 0x286c5c88c21013a 0x11ec24d84a90c6e 0x74c02880a706e6 0x8ec1d1802d0266) (w 0x95c2ba85770aa6 0xd143d18369030e 0x1e7c4ea8798813b 0x31ac0ef869b13ae)) (q (w 0x154c11d83a30266 0x134204ec09d03ee 0x1e4a19bca2f0bd2 0x29c40a18337013a) (w 0xb40e985770aea 0x61c11d83a304ae 0x1a04669409d868a 0x7dc63581df0d42))))) (q (q (q (q (w 0x2a0418483070232 0x18ec3aa849b0bde 0x26a4099863f180a 0x9840c3823b0746) (w 0x1440e9802d04ae 0x27e204ec345013a 0x4640f186a10d02 0x14410a830a84c3)) (q (w 0x30ec5d4897e866f 0xd7418d84171392 0x133c1d783b10c7a 0x168c65683c507c6) (w 0x9840a283a3014e 0x19fc37882770266 0x19c183818d13f2 0xcdc08c8051042a))) (q (q (w 0x8ec0c38257013a 0x61e7b487a2813b 0x1fda11dcb470591 0x3eca12bc7fd0ca6) (w 0x263c15f4261813a 0xd162d68ec4866f 0x1e4c3ce822d03d1 0x8ec3d181f70266)) (q (w 0x2747d885f5005a 0x1a046e9402d83a6 0x30c16286c30f16 0xaac099822d0f1a) (w 0xb4185812d060e 0x17cc3d1879300a2 0x27408780510056 0xaac310402d82fe)))) (q (q (q (w 0x17c401682608267 0x2c4426a402d813a 0xe4c2b98571140e 0x74c0288bd31d92) (w 0xb42fa85f309d2 0x226c5e6409d8be2 0x3d2c76484d51546 0x2742f885f30936)) (q (w 0x2a941518a28813b 0x3e4c46a8a1d02b2 0x17d42748051007a 0x218201ecec50b4e) (w 0xb404e803d0c2e 0x7dc1e288e0807b 0x1854309830709a6 0x31ac03985f10c7a))) (q (q (w 0x2894183409d80a2 0x15cc31b8a650c42 0x12b424d84cd154a 0xb44e281d3013a) (w 0x14403985f50be2 0x624040409d807a 0xabc10c8aef036a 0x74c03980510606)) (q (w 0x2ad41684081805a 0x27422189bd0102 0x74c2f989c50f46 0x5a43c9802d025a) (w 0x46402880730be2 0x89c160403d807a 0xf40bf407385b6 0x3eca040cfc1007b))))))) (q (q (q (q (q (q (w 0x1eea04ec02d054a 0xf404e41598c9a 0x147c58f8c10813b 0x2cac50d8b75169e) (w 0x301424d84b111f6 0x15ac6718cef17ae 0xb40a0803d03a6 0x2740e98be50102)) (q (w 0xf47d9409d8102 0x50c10982a482ff 0x274016805102fe 0x1efa01ec03d1f82) (w 0x7ec4c7409d82b2 0x5fc10a82a482b3 0xb4028803d0102 0xf610a8dac805b))) (q (q (w 0xb40c5802d021d 0x108c56e408180a2 0x21b433d80d107ea 0xb40408774821f) (w 0x29c6e18d3a805b 0x206028802d0f1e 0x151c2dc8471120d 0x337464d863f0c7a)) (q (w 0x46418383390dd6 0x144016878f0616 0xc1c67281690eea 0x13f4040417f80a2) (w 0x16840c681691efe 0x4bc4b582a50b46 0xc2c2678307014e 0x5fc028802d0f1e)))) (q (q (q (w 0x2d2c5eb40818eea 0x3f6c004416984be 0xce4051818d0126 0x6ec03a88fb02d2) (w 0x25ac0f9804703de 0x133c25484cd014e 0x51423d816b07d6 0x88408c80c51bd2)) (q (w 0x59411687a301d6 0x3e3c33e866b04d2 0x2fc0bf849b1f5e 0x2741838277025a) (w 0xb43c7830b025e 0x2040c2877500a2 0x144016878f008a 0x1141088fb2808b))) (q (q (w 0x116028802d0f1e 0x32ec5f1857b1609 0x29c2fa86150c76 0x1144d4802d0f1e) (w 0x362457e8d1100a2 0xb43c780451352 0x2994022404780a2 0x3e5c3c7407580a2)) (q (w 0x2060288045005a 0x4641fa889d02d5 0x17cc3d183090f32 0x4b40158051008a) (w 0x18f423d80510612 0xc2408c810e8127 0x29c1b085f30f46 0x14402289a901f2))))) (q (q (q (q (w 0x1794049802b04ae 0x14402289a90102 0x9c474a407580ea 0x14dc2f28a2f0c76) (w 0x50c03a8047008a 0x1e3c02880451b12 0xe540294045805a 0x230c2a6863f01fa)) (q (w 0x8240d3857303a2 0x1e3c0238045122a 0x26ea016c051005a 0x2ccc31c404587ea) (w 0x1460168fc0808f 0xb40e5802d0be1 0xd0c407402d80a2 0x2bc2028c815101a))) (q (q (w 0x19cc4468a370eee 0x1c2c3014053805a 0xb417d8289051a 0x1e3a03ac6e1174a) (w 0x19c456408197de 0x24546734093805a 0xb47d3409d8232 0xfd42e58b708147)) (q (w 0x157c3c040bf805a 0x119a075c02d090e 0xfda07cc0cf06ca 0x2bdc1d740fd8196) (w 0x8b413c81a0821f 0x76c541416582f2 0x5a60168a79045a 0x13aa0b5c8bf0f45)))) (q (q (q (w 0x17043d1417f8b4e 0x6260168300830b 0x9120c5c02d05f5 0xb4264418d8b4e) (w 0x6d601684c48343 0x18320ddc5df0f45 0xb430741cb805a 0x7a6016860883a3)) (q (w 0x1e8a10cc02d0c15 0x169c202423b87fe 0x95e20087a2848b 0x1e8a130c5c30f45) (w 0xb42c842718b7e 0xb6e016858c855f 0x18ca17dc02d0c59 0xb42c74301805a))) (q (q (w 0xce6016862e8607 0x13021b0c02d098d 0xb43184369805a 0xe0e2d385fe86e7) (w 0x1e8a11fc23f0f45 0xb417e42418482 0xe56016859285fb 0x21d21ecc02d12c1)) (q (w 0x169c4ed43e9805a 0xffe2d384e887ef 0x223a200c5a71395 0xb436b4405805a) (w 0x106e0168a68882f 0x1da2211c02d0f0d 0xb43394451805a 0x127e016888888b7)))))) (q (q (q (q (q (w 0x1e0a260c02d0d15 0xb453644c3805a 0x131e01688aa898b 0x1762264c02d0c85) (w 0xb457144cd805a 0x103e016840e89a3 0x2cf2274c5a716a9 0x175c3d144eb8b4e)) (q (w 0x13f62d38b3e89ef 0x2e22280c5a71799 0xb444845038b4e 0x151662987a28a43) (w 0x1e8a2a6c5a70bd9 0xb4449408f811e 0x15ce60e87a28a9f 0x32ca2bdc02d16e1))) (q (q (w 0xb464145858b4e 0x163e016866e8b1b 0x2f0a2c8c5a71709 0xb46eb45938b4e) (w 0x16b60168db08b2f 0x21aa2dbc02d13cd 0x169c5c745b9805a 0x4e601681388b77)) (q (w 0x310a2dfc02d1cb9 0xb424845c1805a 0x170e01689128923 0x31ba2ebc02d15f5) (w 0xb416145d9805a 0x1776016891a8587 0x3a8a2efc02d1b1d 0xb422a45e1805a)))) (q (q (q (w 0x178e2d38f5888ab 0x1e8a2f4c5a7191d 0x169c6ed45c58b8a 0x17b601689828bd7) (w 0xdd22f7c02d1dd5 0xb420843758b4e 0x17c62d38d528823 0xe7a2f9c02d0e3d)) (q (w 0xb4472439f8b4e 0x17fe0168caa8bf3 0x1a7a301cb390f45 0x321c3d14609805a) (w 0x18360168a368c17 0x2c32307c5a713d5 0xb47ef4615805a 0x3962d380e48c4b))) (q (q (w 0x1cba20ac5a70829 0x169c4b6462d8b4e 0x18c60168ad88c5f 0x2782319c02d1ad9) (w 0xb456146398b4e 0x192601687888c87 0x316a326c02d1179 0xb44b4464f805a)) (q (w 0x19be0168ea88ca7 0x1e8a339c02d1cb5 0xb44e6468b8ef6 0x1a7e0168aea8d37) (w 0x2042357c02d0ee5 0xb46ff46b3805a 0x1b0e2d387fe8d73 0xa62362c02d1b01))))) (q (q (q (q (w 0xb462a42998b4e 0x1b5e2d38e8a8d97 0xa6a14ac02d0529 0x169c20e429b8b4e) (w 0x1bae0168954883b 0xb7a2e3c5c70f45 0x169c62742df805a 0x15be016856e8e17)) (q (w 0x1e8a38cc5a71295 0xb4574471f9d22 0x1cee0168d8a8e5f 0x22da3aec02d12b9) (w 0xb47084769805a 0x1dd60168cf68ee7 0x26d23bdc02d13e1 0xb41ee4781805a))) (q (q (w 0x1e0e75c87a287bb 0x26023c3cc190f45 0xb42914789805a 0x1eae01689388a47) (w 0x14ca37ac5a70de9 0x18a2299c5a7005a 0x3bbc3d14629805a 0x186e016861a8f6b)) (q (w 0x173a3ffc02d1175 0x169c79445cf805a 0x20866b987a29023 0x1e8a41dcb490f45) (w 0xb445c48619e5e 0xb42d3816c90d7 0x1a46016869082db 0x1bb2438c02d1149)))) (q (q (q (w 0xb451e46ed805a 0x22262d38aac90eb 0xda129c02d04a5 0xb41f94037805a) (w 0x1d0e016874287e7 0x2492346c02d0d19 0xb476645a78b4e 0x11e02387a2805b)) (q (w 0x1ff23d1ce9b0f29 0x19ac261488b9162 0x223e26f8d66911b 0x22464058807100a) (w 0x1dda2b9c5731911 0x27c263489388b6 0x9fc397409f8912 0x132426f8bac9137))) (q (q (w 0x22ae40d881d114b 0x1cfc34d8d210a79 0x10dc41848ad8992 0xb6419c48b1904e) (w 0x26e04d8106916f 0x22e63f4869b0fc1 0x22ee3fd854f0ff1 0xc0a45ec50b1a69)) (q (w 0x261245fc2af1652 0x3b2c3ee48c380b2 0x364a462c7fb0ff2 0x3b2c3ef48c787a2) (w 0x23963b1840a91c3 0x238640588e11019 0x1ff43fb8bd10fe5 0x23f6116841691eb)))))))) (q (q (q (q (q (q (q (w 0x45a483c22d0e75 0x104c275490f80c6 0x1c0c261491188e2 0x3e7248dcbc51227) (w 0x247419c49258232 0x14b47ca49358d9e 0x15c4467452d825a 0x30dc3aa8a190c7e)) (q (w 0x18fa2b8c4b1025a 0x10121cece51073a 0x1d5625d8b811d0e 0x1e6c5c08f570ed9) (w 0x84c31d85c90f4a 0x129c23d85771642 0x15dc31f89170936 0xf14633476d9d8a))) (q (q (w 0x15dc63349378b1e 0x245c49b879a9273 0x2e042bb847b0936 0x1db42f584a70936) (w 0x1db42c885770c7e 0x4644338c7a8bd7 0x1364217849e8edb 0x6ec3b687a51436)) (q (w 0x4642bb863b0b92 0x219c3d141bb8b22 0x6ee0dd82630232 0x464714892d17a5) (w 0x6ec4d48c7a893f 0x18fa0ddc1bb093e 0x12ca24fc5770962 0x1e6a3b6c1b71272)))) (q (q (q (w 0x1db41e2847b0b1e 0x6de0db849f0376 0x116c38d86b31011 0x15dc31f847b0962) (w 0xd843cd449f8376 0xf7428485a5078a 0x1c6c24f82810432 0x6ec261845b10ee)) (q (w 0x172431f84b108f6 0x6dc3d285770c76 0x2e8c6da41298252 0x18fc62382b1025e) (w 0x26a42bb813d0282 0x17ac13188670426 0x1d5440441b78252 0x98c3d142138c62))) (q (q (w 0x1d5616b85e0893f 0x1d8c39b851b0815 0x9e413e86890cd2 0x146c1ee8e548a37) (w 0x15dc0de86230b06 0x130c3ad87310376 0x24b60fe8e5e8edb 0x69609e81a5092d)) (q (w 0x184457c83a316d1 0x18046ac876c892f 0x18462f583ff092e 0x20346b381910c5d) (w 0x1f54227859c8edb 0x1e3c47085090eda 0x203431f84df08d2 0x125c30888070fe2))))) (q (q (q (q (w 0xffc2bb814104c6 0x132439f84c30e62 0x16443ce85eb036e 0x1f3c3aa880a889f) (w 0x317c28d44699dda 0xa040638191136e 0xb5c32489d3057e 0x6ec0de86230b06)) (q (w 0x19c436a822d07fe 0x130c3ad87310982 0x4a40db844f08d2 0x31e0db87950bd6) (w 0x16442e4849718c9 0x11a406385770c76 0x113c11684c30eb6 0x17ac0db812907fe))) (q (q (w 0x31c2fa8590818f 0x6f638d8360818f 0x14242d283dd0f29 0x130c43b87a50432) (w 0x108450d85c90376 0x15dc4ec863f0c76 0x98c3d181b7018e 0x15dc06389d9036e)) (q (w 0x27640db849e87bb 0x7dc10980c70aee 0xf7425b839b0b42 0x18ec4ec847b0842) (w 0x4a40db80c70c7e 0x31e2bb85eb0376 0x163c336847b0ef5 0x36f463d41298992)))) (q (q (q (w 0x6ee21b8a66836f 0x371a0b4c1690d89 0x30ea109cf530962 0x1ad413585e9028a) (w 0x1fc26082770556 0x2b941a9834906aa 0x50447d88cf1842 0x12b425482130232)) (q (w 0x253405387910e9e 0x37bc469830880ff 0x1fc4a682130232 0x118c5e2407f8e9e) (w 0x47c413421387ea 0x2aec41e43498f96 0xe6e14082fc86ab 0x62a1eec75b0a71))) (q (q (w 0x204a0c5c4c10daa 0xd8c418405180a2 0x25144fe8814889f 0x189431586ea88c7) (w 0x11a611683f50bc2 0x229224bc89313ed 0xf1416d449f8aaa 0x12de21781e8895b)) (q (w 0x15de14084370b15 0x3d4a2f4c8c70b1d 0x1c322f5c94d1842 0x32343ca461181a2) (w 0x1846308886c8c57 0x19263fe87ab0fe1 0x203a336c49d0f89 0x2f3c42d470d824a)))))) (q (q (q (q (q (w 0xcc0648bbc8eab 0x118c4a287f08edb 0x1e6c73b836088c7 0x224e24887988ef7) (w 0x1645dd48d38f26 0x1e7c34687a6926f 0xde461e49398f26 0x252e0cd8608928b)) (q (w 0x1e3c4aacc6b0d89 0x7442e5875492af 0x2ff45a0495d8432 0xff24b0c3170626) (w 0x1144203807b0dfa 0xcc03183250c9e 0xb2a1fec3d909a2 0x9a237ec2f51192))) (q (q (w 0x43c1d848c9923e 0xe661cc8f9a821f 0xa040c481f70549 0x259639884c28763) (w 0x33b22dec1c10b79 0x25a618a849b166e 0x4524b5c2d71a05 0x1b54341818918ee)) (q (w 0x29cc5b78b7e92db 0x291c122498182c6 0x135c50883e69307 0xe7651088f9073a) (w 0x18dc26949858962 0x17406781128c6f 0x16464681129327 0x26d624e84da933f)))) (q (q (q (w 0x2c2c1bb8f771c11 0x27261e383609377 0x1e3c4518e6902dd 0x27360338db29397) (w 0x33124e9cdf90319 0x2f04214413d827a 0x9ac0198d0a93ab 0x1ad4088811504da)) (q (w 0x258c3c749d98d06 0x278675887e493b7 0x120450a871d05f5 0xf3e1e7840e8e3b) (w 0x120c207c2f70bd1 0x120e101820505da 0x11f623f847d1511 0x196223fc31b0845))) (q (q (w 0x367202fc06500be 0x19642987eb13e6 0x18c403081d913b1 0x4422f4c3d90982) (w 0x7a24ecc11517f6 0x144628884f30682 0x7424f3cb1519c5 0x82c2bc49eb8a16)) (q (w 0x27c64b284f48af3 0x30220d9c4370365 0x3bd24fac111017a 0x134246cc8d90de6) (w 0x1e3a4fcc80f1f02 0xe9c29046038c06 0x54c33249fd8846 0x2816134826d1bba))))) (q (q (q (q (w 0x28b24fccc7513f1 0x17022fdcd370bf6 0x132448189951cce 0x283e24e8aa8941b) (w 0x163a50bc4df1095 0x55c1e383251646 0x19943338695183e 0xf64066806313fa)) (q (w 0x131c37985d909a2 0x287622c8b448d2b 0x131c37987070756 0x288e40f88431bca) (w 0x43e26386f3021d 0x1f12512c14f152d 0x289e0958c2b1bda 0x1b12514c9f50f1d))) (q (q (w 0xc6c49e4a379afa 0x93c1a3847c927b 0x72c0e881b5142a 0x19f433c88770e36) (w 0x6d6088841b1cf6 0x1fac3c78f4f0c85 0x93e1d2811283a3 0x28621a3cec50d15)) (q (w 0x2d4714441b814e 0x11f62c18656816b 0xbfc32bc2bb03bd 0x1c7d4870a85ff) (w 0x2532345cca706f2 0x28f663d8a199df6 0x1e82345c5fd0d15 0x16e43ca4a4197da)))) (q (q (q (w 0x293606182c2948f 0x30f252bc58d0f19 0x196c606850513a2 0x1ae1bc800300d6) (w 0x1e72282c9390f41 0x244c21349399ab2 0xaac3d2879b086e 0x46463d8dc70172)) (q (w 0x318c18d868b015a 0xcec00383eb069e 0x2847a944278006 0x109c23c40a18232) (w 0xc541a780a1136a 0xde41db833b18c6 0xc00380ad0232 0x1e6a050c9450d16))) (q (q (w 0x2d641ad83c50efa 0x1e94297810508f6 0x2b405c82ab054e 0x1c0018c7b0d16) (w 0x371c3a780991c9a 0xde408c8945007e 0x2c452840998142 0xd4449d40ad81fe)) (q (w 0x1d3c49380ad0132 0xfc0358c7b1b8e 0x1ae0508119128a 0x30dc2968419182d) (w 0x127431584730202 0x251401f83790cda 0x308201fc06b0232 0x3d4c55488f70932))))))) (q (q (q (q (q (w 0x1ac01f894d0133 0xfc38586da807f 0x17aa01fc379000e 0x1ae24e88f70932) (w 0x2514050c05907b1 0x19e40de403f807e 0x2b62fd8115078a 0x26401f80df0e9d)) (q (w 0x26601f80df129a 0xfc058c0bd09a1 0x3804004403f8132 0x10c424a4099807e) (w 0x163c4408b23086a 0x116c38d84c90de2 0x4064b28d348173 0x4164f68b1b1199))) (q (q (w 0x105c26385ab0355 0x9a20d5c2850eba 0x6f614081cb0b56 0x19820e5c4911061) (w 0x16e431882e9051a 0xa9e22d86cd17ea 0x1b400189c71835 0x12c403f8cd2869f)) (q (w 0xd46260868311ba 0x18f431584b119a5 0xd4413a825f052e 0xd462608683014e) (w 0x18ac66984af020d 0xd6e053829704ba 0x25321bcc3dd0985 0x25e08c862b012e)))) (q (q (q (w 0xd6c13a822106f1 0x50c1a885810086 0x17dc1ff80ef00b2 0x1a0c0018c99034e) (w 0x58c03685fd0982 0xf62021c34f0032 0x91c14f80ef8c56 0x1640538043027e)) (q (w 0xd3c002801902c6 0x1fcc49987f88087 0x1c1c10d89c30fea 0x130426386cd0d06) (w 0x18ac3ca835188b6 0x4fc1238277053e 0x8845ab435b814e 0xd4413b894304ea))) (q (q (w 0xd445088cd286a3 0x17dc053879519ea 0x50c04b84c10d06 0x69c02189e706b6) (w 0x29c1ff8c990322 0x1640b180050006 0xd3c2fe806d0026 0x1e9a021cca70032)) (q (w 0x326c0c8879316ae 0x7ba04bc0a70566 0xae439742b39b46 0x18ac04b899f0f26) (w 0x13043418143053e 0x1e4a04bc0a704ee 0x25c14b862b108a 0x58c05382b3034e))))) (q (w 0x25e13b845b0d9a 0x25c24d8ce50bc5 0x17f402183ff0bee 0x4ac4cf4097994e) (w 0x11d466480bd0212 0x109800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(14,113812004331655),(19,65289410679054060817121415),(21,16980123835),(22,12483526688),(27,2515303550009019421672902249234470),(30,1085491218207809689),(31,14698537099),(32,8117486221324924985492),(33,71032693919077969138147463),(34,517963989892988957),(35,9335115480016474161266),(37,1292563332779548686),(38,995415378242396315),(40,623996742056138868812214173756),(41,37783175028475312430604314),(43,1053970420540760265),(47,1751943688910684175),(50,74962256072979098611605536),(53,1013431426891767841),(57,11585073224685896048666),(58,4237642536536581450522740695042061408007585844),(63,1139532212229529633),(64,1058448728715903022),(65,134702389682331),(66,792727003308638254),(68,12550594707),(71,9003029042994028437618),(73,43433863675930),(75,39881606796933573884816605594900291649),(76,1058466873409659014),(77,8117526758669172293772),(78,8264929570074625835041),(79,4612167953620597448730),(80,1171488),(81,11806425149670160793647),(83,1581239),(84,13577312604388663763017),(85,13577366650333038239821),(86,4766908537162942745319519094571022),(88,1269792),(89,9150639005139001606187),(90,1121528813467205789),(92,2515258978424211272546597380292636),(93,9335043359741414219832),(95,563016481593114715),(96,224852074258438),(99,139104395567159),(105,1824007880823758854),(106,36270136028414079079350296),(107,27202970889757340920266758),(109,9335174030109896728768),(114,8634062610483520036979),(115,102265051635847),(117,563013732679770189),(118,11142887295272188502030),(119,12886147086),(121,114852565094406978030247963),(122,8633913987295756763182),(124,1558295504352829451),(125,37783396483980339681173563),(126,12766687287315840753683),(128,517972787999858726),(130,8302021235297884520590),(132,389320416757607446977068845479135271772225),(134,104581381537576552160452686),(135,3357685767769604374542),(147,105563586494497),(148,76471679362562207540445216),(153,9187577554574281023641),(154,4543794605395098277303889389887624),(156,111234457600773039487164461),(157,222104838832168),(158,8671005642625155195053),(168,31131758528153741401669642),(170,14462490573459618586630),(172,2292058378761886241077369967296518),(173,100616656707630),(176,12618689958979742621784),(178,52174531574125303540517569615538561070),(180,517946396431999002),(181,842271545871089778),(182,8265123192968470724640),(187,891425031574052344718489616454),(190,1612345298024603689),(191,15705333875),(192,3357559653233391304733),(194,15235178610),(195,70730462468694406227099762),(196,1441187618644951072),(197,35738154893360),(198,819754100241612915),(206,32340684347767820887670790),(207,13355924648406880313355),(208,1585320401054597152),(209,747805852612901954708832616486),(210,8486344547104082747565),(213,544998782736457753),(217,1585333595798110240),(218,2454453841690618017424024256380954),(219,15033868321),(220,114362497228815),(221,544997684231807032),(222,931024605758256128664122433591),(229,1117012562408857632),(231,138554573168781),(232,8855473083362115977272),(244,1693419988130267224),(248,76170997641370311213834382),(259,4132304886632685076520),(265,517964540790112282),(268,1693419988130267192),(269,10552672637127211581472),(270,8634112159971199967296),(271,569518309140589345071086034976),(276,1139534415481421978),(282,34456636596009144026218502),(285,120410819158130),(287,102816619585650),(288,102816350888050),(289,1085491219147391136),(290,116562393710707),(291,56221839838157080735432850),(295,10551902445167423258650),(297,1012672735236750103585097056288),(299,120410684416114),(301,1085491219147604110),(304,14161436786),(312,134704335839346),(328,36269877760486248263516184),(330,9297861658260877738016),(332,916146359718113023418067058738),(333,1139531116141191283),(334,8634008573885799587975),(336,123708011618457),(338,139104396075184),(339,14315236417676849315872),(342,139104395993293),(343,1657386792527724592),(353,32989308600346),(360,1288149352678916128),(365,1657386792527921232),(366,11585118260682304167978),(367,14020088509751536082989),(368,12618689958981890105414),(371,279805884528870633537433624608),(374,37478951172067865624117276),(381,1711436585663037532),(382,1441187618913452064),(383,6491118808599484406086204083363854),(384,1711436585126035516),(385,1657386792527921200),(391,12027736546106740891654),(392,30830707804499984368852998),(405,614088989948012804407853056152),(407,1044962122310926407),(408,8560329705973458714759),(411,6368825186185023938097789209231366),(412,1711436585663037500),(417,4612231017211802509372),(418,136895842115635),(419,986391134476591218),(420,1008926173768138785),(424,1544941101836234796236103527400520197308535408553055567904),(426,9298276029017134923869),(432,1585320401323032608),(436,1585320401323098192),(438,32039633624114613744893962),(439,67797402372312750923445173886997069834),(440,93469629595694),(441,1711436585662906428),(442,1058470171944525939),(447,995415378242396298),(449,136354878374003),(451,1630361895557537869),(453,1139534415279685789),(455,37480722275687667310362664),(457,8707921672962785812686),(458,1657386792259289136),(459,8486434621845811880075),(460,7121231436955415453849),(461,11806461178467179749408),(462,9335065932170209239193),(463,130306826412147),(472,792358098593123057195991621664),(478,936862535235256395),(487,517249969341432040698140380590894528208968),(489,3542153209056389070920),(491,1558308699163549722),(492,262158),(498,8892393616199191724208),(500,292764765326147598),(503,4243124977508542398470),(505,7627097171416228316218063256559649),(507,134704335569011),(509,136343804387383),(510,513466988409511968),(511,15436898419),(512,1117027412326383731),(513,1139534415481012377),(514,53332488683552),(517,921139219441970303187357696050),(519,279803768724200844554167287857),(520,1117024664419754081),(522,70730241049186286936604787),(523,3758546994),(525,1116998822540869784),(526,9039918026994815860851),(529,720966),(545,1121525514932789455),(546,1139539913442271385),(547,136903761952921),(551,9150566911256583331915),(552,671814),(554,307045703955184262902547415072),(557,413),(561,1135012671697158205),(564,4612203982416274448410),(565,72844680538322124993282214),(567,1116928445407166496),(574,911200039874296828144063881264),(575,1630296),(577,20605326087139282451872693515876466737),(582,1837521980522823709),(584,6107389984),(585,563003285104230429),(587,563012083009683516),(591,4612203994514123972650),(592,4464621008333423632416),(593,139104395944141),(598,1657439569421631592),(601,139103053611165),(602,1085473623807074457),(603,1693472765024043112),(604,8892344070006086434985),(608,432),(609,420),(610,416),(611,428),(612,424),(613,1116998272919207993),(614,931043344219167655751412547668),(616,262170),(628,70730278001253119375802483),(629,990912328773484659),(631,16644243545),(635,986399381619105906),(638,1058469622188712051),(639,72845455409661261185933454),(640,9187491979034602586227),(641,76171182131347190535807091),(642,9298240005715526082607),(646,114852565094406983399596124),(648,113652235457531251960594505),(651,132504104468526),(652,995407130629849244),(653,4126125166683064173642484422395012804478689324),(654,9187347846251589001358),(656,53332220182560),(657,70730425516595134570651674),(660,1121528812326477993),(661,8892344074404670046384),(662,1121520016166494365),(665,8634112174264918368306),(668,13651725658005238079538),(674,9335038901779036323954),(678,1117027413601452147),(679,517972787932479526),(690,33853944816841031007174696),(691,61147003124512628533347499552801423432),(692,896306371617738378730550288463),(694,1121528814138679501),(695,8634112174262502154254),(696,76473708689101886483497117),(697,842269347921576050),(699,4464621025926280831008),(700,9187564032779745616045),(701,63779392733266),(706,138546586230899),(709,36574175444400737622622240),(710,292766414593589277),(711,53332488618016),(712,1139547061341233267),(713,76473708756678420748140659),(715,1441187618913443865),(723,76473708756678421083684979),(724,12282200097),(726,43435675926542),(727,2914878330061172637728),(731,481918149437308975),(732,35738154827808),(733,1013430326574817395),(734,32038784983802034270830602),(735,517972787932512298),(736,26391433527334),(737,463901001410535438),(738,623994324019964650324212531314),(739,8338874180054748971122),(743,20771520163811004558456401839370944518),(747,7707625169460437423097580949741640),(748,5301985312),(749,72846525437937515333279914),(750,53331616145440),(751,931005871798895159290219675704),(752,517946946456313882),(753,626472622134714151110561923187),(756,34456784196986082125275168),(757,1013424279059136545),(758,66527433523256),(759,927843788289073184),(760,626472622171607639805522198643),(761,8080583716078418067488),(764,29319845736440270149992480),(767,16644497505),(769,842259450974584878),(770,37783396411922745173442592),(771,517290344743233387603466977292448157933625),(772,463901001343385614),(773,842269348861263986),(774,50583642456090),(775,9298276019114752237646),(776,409872651033993248),(778,12986944727088460570656),(781,2535600816102105108162437013962792),(782,1058448727910498350),(783,8855274888140710928435),(786,63228093358106),(788,7708107968795989421022639869624376),(789,12886147105),(790,842274847359058035),(791,842273197957398643),(792,35737886392352),(793,1072075721242671580855396352014),(794,15200626076826045120544),(795,9335156013512968044752),(796,1103481976277581939),(801,3758546982),(802,563016481593196636),(803,124526480584163924321853520),(804,72542633564303475236790304),(805,563009333223759931),(806,36574175408367542557081632),(807,6912933967),(808,12281913441),(809,563013182521303119),(810,11806425149670160719904),(811,91276150149420264703877134),(812,213856219643910),(813,1035941727305842822),(814,216055242899462),(815,218254266155014),(816,213308745809960),(817,34456636623030742931537938),(818,222652312666118),(819,224851335921670),(820,224853617901608),(821,3449143),(823,50029926785038),(824,3547451),(825,58830449360938),(827,211692274780995598),(828,3383583),(832,3514655),(833,3547423),(834,216057524879400),(835,5111783787106199810167835981381839),(836,220455571390504),(838,4612194984013112729647),(839,106114953126063),(840,7674777839166848057376),(842,29319365976952774460702738),(843,164380478373928),(844,55497418989722276008234279252146061382),(845,486447589735653418),(847,96722736381154319414001696),(849,3547439),(850,1117015865373171770),(853,3350835),(854,3383607),(855,481941791085035599),(856,2548015),(857,1585333595798208544),(858,3547447),(860,986372987299758112),(862,3383611),(863,3416379),(864,544759813427198308464242081834),(865,72544293987523164351414387),(866,213006),(867,37478951172067315868303388),(869,1072090530805336304144766730269),(874,3547457),(875,916146359718113031114648567858),(876,31132939250394243316989962),(877,1892466),(878,3285347),(879,222656742391880),(880,224306009833544),(882,3318087),(883,921139219441970303187357958226),(885,63779392602162),(886,66196436693305054948753422),(887,616567892599378002565429207196),(888,3481935),(889,3514703),(890,626472622171607629910320201843),(891,3357681261970483920902),(892,3285329),(894,93698650796007409249083425),(895,1013416030775804057),(896,1139543211977146528),(897,3449175),(898,9335174032310597853400),(899,3514711),(901,986399379404505203),(902,1080969471202172961),(903,108203325485551235583762511),(904,1747449987975569480),(905,3514715),(906,1396182409300860978),(907,222108463186019),(908,70730204155719028157448218),(910,37783211994024354503131168),(911,869297543158382706),(912,9298240006267967332527),(913,986403780672577675),(915,563003285842886688),(916,222659225526348),(918,4549855657513092737182362124116101405744381958),(919,35738154893344),(920,3449191),(921,3481959),(924,132504104665134),(925,481917599077490714),(926,132503232192558),(927,3481963),(928,139104932815061),(929,4612167936026800963631),(930,1747430194349965352),(931,33853944816845430664527921),(933,9187564032779678744752),(935,15033663521),(936,1135030266030686301),(937,1139534413333717165),(938,1135043460572610649),(939,12322934004627232382990),(940,932341341542989970),(941,3449203),(943,1139547609620906184),(946,139102919286941),(948,50031738748942),(950,2877957813167284412422),(951,123709890977992),(953,123323420671523352985853984),(954,123323420545413216026755101),(956,563013732679901244),(957,12987642858157554401312),(958,66526963794000),(959,1117024664016519257),(960,792356587177400500631468638240),(961,102816485163122),(962,37783396497502685851615297),(963,102816485294194),(964,481918149437284378),(977,136352328237113),(981,508942495779250208),(986,71031291772857637833588850),(990,10552573523844911292448),(994,1013430876330262681),(1002,1139547611097399374),(1005,102816619405459),(1023,6490532023206920968054703158140934),(1032,1103484175300837491),(1040,1139534414810308722),(1047,71032730812578761746538665),(1053,9150580461642917494817),(1064,9150666052578712027296),(1067,563003285842821152),(1068,72544183090809514660061227),(1070,131954280636463),(1071,12322934001327489499206),(1072,581898015011997952937150177394),(1073,113813011112078),(1074,2629919),(1075,132504104575136),(1076,9150621011627119288416),(1077,123315045831708287037014048),(1078,157236270161952),(1079,86447346669393527331102785),(1080,274752016621166624),(1081,2941215),(1082,6107168787),(1083,3449209),(1084,596758433233301074223644999712),(1085,596758433233301089616807788576),(1086,1139543212648308912),(1087,1008908577555570715),(1089,13872496542763753201752),(1090,1035947773545725979),(1091,2892063),(1092,9335065914029274144883),(1093,8855301948774091194429),(1094,311),(1095,109412029908202684592807978),(1096,7342801794834034060705374474338346),(1097,14630215712),(1098,544999334170386520),(1099,8670956118424497488029),(1100,1117024664621293736),(1101,292766964819165209),(1102,119859250954267),(1103,9298244509318241452204),(1104,20771641892937597656682705808196436000),(1105,1058448728514674830),(1106,517973337956999210),(1107,11142297321521979711530),(1108,11806425149669892284448),(1109,70730646877534465519370282),(1110,69521277926230652866912298),(1111,932341891634348167),(1112,1117015867520663641),(1113,8633913992243559088167),(1114,8486322025257252274310),(1115,14020088509751603241019),(1116,70729761325728686972256298),(1117,70730646787462470421659686),(1118,108203325485551235583762470),(1119,7464223873909382567510261274902572),(1120,11437526296992653131814),(1121,113812741693455),(1122,7261682063565781206096727329161263),(1123,34155733450810477121011761),(1124,767597786022758013658624090162),(1125,1139543212648169641),(1127,123709622419609),(1128,1139543212648317130),(1129,14631256096),(1130,1085491219751624864),(1131,3514721),(1132,864735114222420015),(1133,9187577554574884929689),(1134,1139531664017686696),(1135,1085491219751575712),(1136,7261682063566002567025611843829807),(1137,102814874558598),(1138,990463861641951598581708652594),(1139,34759974954640815620964378),(1140,562982392370036765),(1141,12987070844371908952093),(1142,9150512907648506642489),(1143,160950038792278780001248165894),(1144,3099395317540793450536),(1145,188024609194009),(1146,72543814246066556087255072),(1147,1013431426891784399),(1148,1139534414675706009),(1149,139103322218696),(1150,63225878478903),(1151,106115288629401),(1152,1139531116141191322),(1153,3481903),(1154,3578961115065449054246),(1155,4243233054552609906714),(1156,157783677132838),(1157,45084674621454),(1158,48383209504794),(1159,157235464585223),(1160,990912329109028979),(1161,343),(1162,106114617548960),(1163,139103053766856),(1164,1117015865104736310),(1165,7718264920),(1166,3416445),(1167,9150593972441799458873),(1168,842267148361449518),(1169,213310893555784),(1170,869290945887281185),(1172,9335137998013403193519),(1173,132504104665263),(1174,487304290122605574295806762269036482232358),(1175,3416411),(1176,1058466322847948881),(1177,1540294301392265295),(1178,1445724207648178236),(1179,644065330356371515),(1180,128658296430691),(1182,1013423729370464327),(1183,7261716727097430491967127309467727),(1184,932345739924955275),(1185,9150422813657874776121),(1187,562985690770702365),(1188,8486340029205837258813),(1189,3948067134974747598862),(1190,12886179873),(1191,13208413754460270542886),(1192,8634112177563386011744),(1193,1008926173768187931),(1194,13824811034),(1195,13825851418),(1196,216198623187435534),(1197,9150670557827942449320),(1198,931007081019835621766788350008),(1199,1035930179346415643),(1200,1085491219013042333),(1201,8633913992795529773222),(1203,1040445877024571527),(1204,9335137998014946959561),(1205,1414166021082071069),(1206,15975668589031089176608),(1207,8634058125027579117706),(1208,623996742093032377855052742828),(1209,157235464757274),(1210,623996742093032377854448730280),(1211,83571004416057),(1212,8634062630277010899082),(1213,842273747377537158),(1214,136902151069856),(1215,8486484158686758821927),(1216,71032730817071915745009831),(1217,8855450581309045489779),(1218,1139534411521564825),(1219,102816753819802),(1220,98967926169768),(1221,101716906614956),(1222,269898132273184108093777444874),(1223,17833685210871661313736710),(1224,1918659564040838266886),(1225,1288079526508888075),(1226,11142315338119445266446),(1227,9150639008432972570679),(1228,1085491219952566425),(1229,1121528813467689120),(1230,13651153631026661179442),(1232,8634058125027579355278),(1233,1135026963334570077),(1234,8633913992245169733770),(1235,1085496715766096047),(1236,139104932995265),(1237,132505379938511),(1238,13208332681418425950255),(1239,129207784136843),(1240,1058466322848465038),(1241,981897980947316763),(1242,8302021240248908120221),(1243,1139543212648317098),(1244,1058466323049865370),(1245,76171182131347190535807111),(1246,8670987648569691291822),(1247,16980344949),(1248,9335137998014544224463),(1249,11806479192865622130720),(1250,2040035),(1252,12986944727638216384544),(1253,71032878246906565814698030),(1254,8486430115488344629263),(1255,96218677321870),(1257,9335043393282626437235),(1258,846779097643475418288104751110),(1259,3416427),(1260,1824115085355114528),(1261,8633913992795328397358),(1262,74962256266685568695664792),(1263,1085481323139809415),(1264,76170591596771825752129568),(1265,1139531115805499549),(1266,13355960682153647882282),(1267,9335137998015014060238),(1268,1085497268072218825),(1269,13872496541113814548536),(1270,1013430327178813600),(1271,1085491220020134095),(1272,57181517660198),(1273,131945757810735),(1274,1288158698595016736),(1275,14020088508102268911676),(1276,1080969476168712304),(1277,111225787599529898595065903),(1278,436897547668422671),(1279,9150598484838728335512),(1280,131954281717937),(1281,9150670557827942711496),(1282,767558189237436502995233816586),(1283,136904298930380),(1284,8302030243050049241230),(1285,264950300866598327018450124818),(1286,264938815628590130272194052114),(1287,8302021235300099137689),(1288,132506251927705),(1289,123709286916303),(1290,12987070831177367224352),(1291,8855491060922825105507),(1292,132506252214305),(1293,132506252378321),(1294,103366958025214777635758155),(1295,1117016416404635800),(1296,123709823721632),(1297,594280739692173385789124313168),(1298,11437526317883374034969),(1299,123708950945945),(1300,1288158698593959968),(1301,792726452680319022),(1302,1058466322915647686),(1303,139104597319899),(1304,10552573540341209940000),(1305,856725236208822016331158773818),(1306,563016481593032760),(1307,1080977167783157786),(1308,8892371099300566261929),(1309,563003285842837578),(1310,16174809121),(1311,8634067138824709456076),(1312,1080899648723738656),(1313,11806479192865420607517),(1314,36573880323514957748928556),(1315,105557143191584),(1316,1135037413930541228),(1317,7505387883296789250697935456788507),(1318,32989308600349),(1319,106115422871725),(1321,9298244509318241820880),(1322,134702725243050),(1323,702597279957516320),(1324,157234122457117),(1325,12765709902292852490266),(1326,1540297599927197775),(1327,981886985562406939),(1328,1139539913509396685),(1329,1139539913509298381),(1330,136902151184556),(1331,544997684231733304),(1333,12987052816778052313120),(1335,13872514559911175585817),(1336,1053945129088696492),(1338,1139534414675976345),(1339,9298240006267967471818),(1342,8892371099300633370793),(1346,70730646945145091490701512),(1347,130307229155533),(1349,13208413754460270772294),(1353,11585037213481465954351),(1355,1396182408629633049),(1356,1058469622188753101),(1357,1558296054712582203),(1358,6937411063155642406598052764311628),(1359,4612194978516896579613),(1360,27506124911574656590430214),(1364,1013430876330533017),(1365,8670983144970466771151),(1367,1053962723153895571),(1368,12322934004627232383050),(1371,563012083009585200),(1373,9298276025712023183453),(1375,1035948324778795213),(1376,157236269940765),(1379,8634058125577939419334),(1380,9298244509318241714380),(1381,2878011856362208878602),(1382,3099408830539973672970),(1383,1013430876934242385),(1385,4206335084793312657414),(1386,4206317070394803175430),(1387,8634112168221497196715),(1389,132504104444057),(1391,136901748490410),(1392,990912328639324365),(1395,12953321529),(1398,995409880751382726),(1399,9335174021314072215759),(1401,139102986608851),(1402,9298240006267967611082),(1407,70729023460508926341406892),(1408,1058466873409667279),(1409,563012083009781840),(1411,120960977616923),(1412,9335174027361318961352),(1413,76171182131347190535807180),(1417,702645111263797276),(1419,25390357139784014084825098),(1420,508960090381549647),(1421,121510599188622),(1422,136902151151776),(1423,132506990485703),(1425,1504253408134668358),(1426,1085496717980950733),(1427,1630361895557636173),(1429,134702188298408),(1430,30829305680793252013359110),(1432,106115020095641),(1434,120409074057373),(1437,129205166907531),(1440,1085491220020101280),(1441,562985691509030944),(1446,13577366650333038387277),(1448,9298244509318174744777),(1449,12766200791903456845850),(1451,562985691509047338),(1453,136902150979737),(1454,1139544862318362829),(1455,120960977551443),(1456,188024206442515),(1458,11585037196439035723823),(1459,136901614207129),(1460,9335174030111171772494),(1461,8486484172435084238994),(1467,842273747645841542),(1468,842273747646120104),(1469,14314966168713455632424),(1470,1139540460647653546),(1472,123158188490785),(1473,986403230916870298),(1475,195166803951656),(1477,1035947225267167434),(1478,1058466323519627468),(1481,3408064),(1482,1103511116020621519),(1483,1139547609688015048),(1484,544997684231667760),(1485,1008919579114192929),(1486,131956429406289),(1487,574474002033364376239985836209),(1491,13208413748962376736809),(1493,120409073868934),(1495,792357796324581029851909455904),(1496,1504313881341321230),(1497,1008926176184057889),(1498,37783396483986388673036367),(1499,9298244509318241714379),(1502,2877899250978160459782),(1503,1666430276136091730),(1504,28110587807869520008265734),(1506,188024206614616),(1507,911198831170329078187952701488),(1508,9298240005718076661856),(1512,508960090113040416),(1516,1085495068377948360),(1517,7600851288121429680262),(1519,1085494517682487497),(1520,932341891634372743),(1523,37783396502006285545832488),(1524,1581110),(1525,102816082509963),(1526,508942496047685664),(1528,37783396483989687744757812),(1529,224854087524358),(1530,11806479223652350337056),(1531,114859759342597481028821024),(1532,960732746783178471124440047654),(1534,123709890822301),(1535,1013428677374443677),(1536,292766415130648608),(1537,1819489987075645487),(1539,120409073991837),(1540,129205167055002),(1541,8892380109248801398926),(1543,896312544523829383),(1545,120411087610010),(1549,71032730812578761746538634),(1551,224306882355276),(1553,11142090152090762821673),(1554,12550750355),(1556,1139531116342124698),(1557,1013428677307007133),(1558,932341339932188810),(1559,503678055741790088286143465109240276279323),(1561,106114953076896),(1564,6125438744705404038538038238920710),(1565,1053969871657287846),(1566,986402131404865678),(1567,8043645190834743615543),(1570,11437499272096421175334),(1574,1085491220087267537),(1576,8486511180284925698087),(1580,9187577554574280925337),(1582,9187491979584358441120),(1584,128108541304966),(1585,126458401448070),(1587,1121528814205796553),(1588,129207784546474),(1589,13824811023),(1590,1504258905759932430),(1592,76170370280882236046180384),(1593,927843788289327131),(1594,1080966175620202523),(1596,1504317188130594886),(1597,15033958433),(1598,623989789920938291659305222299),(1599,12322934001327489499150),(1600,8855365002462174257199),(1602,927847080649941007),(1608,120410080764051),(1609,1035933474257379361),(1610,123708011454492),(1611,1035941176878358592),(1614,842274846889312426),(1615,6862977020473640075402),(1616,9335169526511208620205),(1619,1499250),(1620,102815948431406),(1623,13872496542763753201720),(1626,12765628834200420999227),(1628,8634112154473641828406),(1629,1139544862251368620),(1631,76473413397078220452782240),(1632,1058470170803527855),(1633,1751956884660830218),(1635,1121502421832769696),(1636,8117553796211801292946),(1637,123709823385689),(1638,123705796304985),(1639,981890282352754721),(1640,9150449853955188408377),(1642,1085496717980590253),(1643,128104447197230),(1644,12987016787981905813536),(1645,1080983769819512859),(1647,13577348635934797389872),(1648,111225640025577860217970735),(1649,139104396075228),(1651,1008911879848329249),(1652,139104932954293),(1655,139104597450987),(1657,12765628834750780792858),(1660,13355929156955920621615),(1662,1058466322915647630),(1663,9298212975317508284491),(1666,136354475475033),(1667,9335169515515353694236),(1668,623994323983093688972834766890),(1669,34456525938062699905761286),(1670,1053965468308422745),(1671,13651108587333000847410),(1673,129205167063086),(1675,1085491219280551951),(1677,8634058125027780444298),(1678,9298280541963685331113),(1681,1013430323420307610),(1683,1139543211641471157),(1684,136902150955161),(1685,8265132242503352811553),(1686,1080994218401956011),(1688,8486322025807008301102),(1689,1135030261869674529),(1691,1058466322848104590),(1692,1117015865776078881),(1694,130305752514731),(1696,9150666030035837517881),(1697,96768767614991),(1698,1135033563760001095),(1699,74962293209700666021634215),(1700,579425459663898580501503492230),(1701,11142342363015744405542),(1702,96768432914478),(1703,136349642858551),(1706,132506251927576),(1707,1058466873409658961),(1709,1058466322848489614),(1710,9298240006267967209642),(1711,614091105900292572028834799814),(1712,12618581872588350029912),(1714,74962256262181963698995232),(1717,132504104591520),(1719,869291496448434329),(1722,96718677800160054364004384),(1723,9298140911124588765262),(1724,139104060448987),(1725,1139543212648308955),(1726,1080977167783157775),(1727,157239759601690),(1729,113648177610725984444514394),(1730,1085468127255675049),(1734,8486515703133456908449),(1736,990912328102273181),(1739,1540297600732454937),(1742,544971292731113504),(1746,120410617364555),(1747,563016481593065532),(1748,8080516174183870578843),(1749,7626495532557135621407211329585192),(1751,1396179110363332663),(1753,8486430115490425069607),(1755,126447528566823),(1756,126456051392551),(1757,119857236893723),(1759,8265123242997524987979),(1762,119860794843279),(1763,15033630753),(1764,1630433370859986986),(1765,9150620988537844391975),(1766,28110587830386968389304326),(1767,97318255845422),(1768,106114684551225),(1772,1396148323769171987),(1774,1819518574713471015),(1775,1008919572671488015),(1776,355810761995763744),(1778,1080990368231456839),(1779,12619095225769587687442),(1780,252231818252910618),(1785,8855365002463449587776),(1786,1824026575072108616),(1787,1837537373954220104),(1794,113813010571345),(1795,932345739992227975),(1796,1058466322915647623),(1797,213858971246598),(1798,8892389113150192607367),(1799,1085496716705767594),(1801,1013430325634900122),(1802,66498447183652126515789981),(1803,1035951624051876045),(1804,8302021235300837630105),(1805,8117436686676826235034),(1807,1085473625216540847),(1809,1135012669683630113),(1810,1085495068646301872),(1811,1013430876934668495),(1812,1121528813467697312),(1815,1013430325232271517),(1817,2176950012070290743302),(1819,1121520016233693344),(1821,1121520016233332893),(1822,1058470171138973835),(1823,61479310120983581885907971940762877992),(1824,222654258888719),(1825,8634112156672665083962),(1827,195614173428622344027323498511),(1828,1842015682263474191),(1831,1396182411850997801),(1832,1139534414742790297),(1833,9334966834837874622625),(1834,139104396083376),(1835,13429788193594314154028),(1836,15053101672080754696236),(1839,7261399777570449922909246547361830),(1840,33853944816841031007215656),(1841,33853944816850376856051752),(1842,4612194960923368480800),(1845,9150404801458388541468),(1847,129205167022126),(1848,96768164479022),(1849,3288653839),(1852,96768433111086),(1853,252231819058216986),(1854,13208332681419029930031),(1855,136905037275306),(1856,27203745788116975902408719),(1858,19194306592),(1860,616566985831266862540575596744),(1862,106114953125934),(1863,102816485367922),(1865,106114885968032),(1868,824256598410469415),(1869,136351656190009),(1870,1013416030574543001),(1872,1035951069798907937),(1874,19647221518752543628550150),(1875,123158188458017),(1877,12027736552154121953286),(1878,119857237680263),(1879,37782510950181813489213480),(1880,76169041687463665823301664),(1881,12482994203),(1882,67706560945638417969184794),(1885,9298240005716868702286),(1887,15089729417609965043752),(1888,139104060399773),(1889,13651108582384392953911),(1890,2039922),(1891,75264524637605818181296335),(1892,1139547610023583904),(1893,108203104088588605979025455),(1895,69520835506098661749022734),(1896,1288061931168702478),(1899,916146359274931756155043266610),(1900,91277847448039477437923375),(1901,10469777441),(1904,2914837795464966094880),(1905,113809051148334),(1906,1135026965348057115),(1908,10469466139),(1915,1053965470992777249),(1916,1013430326641827997),(1918,1117012566838542363),(1920,10552465453950152851488),(1921,9298275991627162722397),(1922,9298239962829606887517),(1923,1134990677303369817),(1925,986402131403825167),(1926,76473450479738993033724076),(1927,563016480385097808),(1928,517963990832734240),(1930,157244792987680),(1931,14630215707),(1932,14631256091),(1933,157244794028064),(1934,74962293209700666021634190),(1936,103371644061222677013807192),(1937,1058470170803527819),(1939,1499200),(1941,9298244509318174343337),(1942,9298244509318174482601),(1952,10552519480646496944156),(1955,1053939631262097546),(1957,1139534415481405600),(1959,8855473083357954695207),(1961,10470228001),(1962,1062978719843836079),(1963,105561236906039),(1967,106114751733806),(1968,1040445326731919498),(1973,927825094242934862),(1975,13356005721448724906026),(1978,1053957225595887754),(1981,856730678146176996341057290266),(1982,8633760840166997958711),(1992,111228296568403003400085584),(1996,8855419053355559501905),(1999,106114617417881),(2000,70730204160208885702017159),(2002,1139543212648112304),(2013,12618554836696934580288),(2014,9298023770806375309376),(2015,1085463728806281351),(2017,1288115259294613518),(2018,1117015860943790113),(2021,869296444653437081),(2022,9335169526511544615112),(2027,132504104607790),(2028,188023401234511),(2034,1558308699096301594),(2035,132503030800430),(2043,8634112168222302503083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127423182bf0f25 0x357402a81910212 0x20440a08259145e 0x25c13a82470442) (w 0xffc1ba8003014e 0x130433886830086 0x640b189830bfa 0x1e54002806d194e)) (q (w 0x28440774019814e 0xc944af8112812f 0x3b443e440ef8766 0xd74077c0ef0fe6) (w 0x25c4a680e70e16 0x130426386830de6 0x17f400c8043000a 0x29c02c806d194e))) (q (q (w 0x58c23582c88033 0xffc2f1872080db 0x1b450085fd0bee 0x640d78ca703de) (w 0x660b180a70086 0x10e0f9898b048d 0x10c0f980a71401 0x644518003193e)) (q (w 0xe4a036c00502c6 0x9204bc3df0b32 0x13644ff83590696 0xd44341821a8213) (w 0x64405387950982 0x25c084811903ea 0x17dc0f985fd07fe 0x6403688a3194e)))) (q (q (q (w 0x151c501414182c6 0x291a0d3c25b13be 0x504508894d08c6 0x25c0d381f7014e) (w 0x17f42fb81f307fe 0x7d403688a3194e 0x69c4f3801902c6 0xffc0f981f5012e)) (q (w 0x1b465385f70bfa 0x167204bc1630032 0x24442a38a0306ae 0x3ef4409414189a6) (w 0xfac11085b90dd6 0x25342318cc904ea 0x940178a11052e 0x29c0a083e3066a))) (q (q (w 0x4fc0f981f703ea 0x35ec70685f70bfa 0xc64f8043012e 0x58c00c88a3000a) (w 0x9a012c06d194e 0xa5c467827504b2 0x4c4084402782c6 0x31343b7849d004e)) (q (w 0x17dc04b84fd004a 0x29c021806d194e 0xc4518c9f000a 0x1ffa012c1630032) (w 0xb543e081110516 0x2d8474040279686 0x250a017c933064a 0x16e431880270bee))))) (q (q (q (q (w 0x130436686831e4e 0x94052800b08b6 0x6445181f303ee 0x294053862b02c6) (w 0x29c3154027804a 0x360c15c86c08087 0x124426885c91a7a 0x18c44a1863d0c7e)) (q (w 0x116c3b58f270b72 0x1b60c880a70962 0x25e260868305a1 0x1431e83f708ea) (w 0x17dc021806d01ce 0x7cc0fb80a5004e 0x64451802503ea 0x126c04b410982c6))) (q (q (w 0x17dc021806d0212 0x7dc01280a5004e 0x6445181f503e6 0x67a00ccca702c6) (w 0xe4160402586ce 0x1d6c28d4027857e 0x18c426f82d50e66 0x2d0c2dc84c90986)) (q (w 0x1ec2021c84b1b3a 0x12d2036c823050a 0x225a052cdc70232 0x4943f8410987d6) (w 0x50609288148263 0x19c46d782f5057d 0x8b426184c10cd6 0x67e23d862482c7)))) (q (q (q (w 0x1a6a0d3c3cd0dd9 0xdc45241af8aaa 0x7d622f8bbe83df 0x42c5e284bd0c49) (w 0x91e1fa84508437 0xc942d6428b864a 0xa7e30f87ea852f 0xace11682851cf5)) (q (w 0x11ec2408ce31005 0xb462598d268573 0x1fc219ac47b0175 0x1c421a7c80701a2) (w 0xebc00783410cb2 0x264c065845d0756 0xd66240864486a3 0xb4c16a8173040d))) (q (q (w 0xd6e1cd8d9d1182 0x1efa0dbc1b70285 0x2b9c20b43758246 0xa145334379845a) (w 0x64c0cc898e8727 0x130433882c10586 0x229c358826a8333 0x1e7c22d86468583)) (q (w 0x47c3e942c38232 0x2943a743ab9072 0xabe5ce82ae814b 0x1fda1d9cc931069) (w 0x50441f41318262 0xede6dd85e08283 0xf762f082f511f9 0xfde3158a271299)))))) (q (q (q (q (q (w 0x862213c221082d 0xcc0a8445d8c52 0x116c36685c105fe 0xa72235c4c10d46) (w 0x70c180429d803a 0xb6c181813b097e 0x174c5a68be70dbe 0x1df431382da8603)) (q (w 0x9ec0f4830107a2 0x24743a6876b0506 0x10dc262845b0bda 0x64c13282be84f7) (w 0x18cc02f866117f2 0xbe413e827905ea 0xcfc0d0405f8d46 0x123c6fb8c1f0856))) (q (q (w 0x164459826c84cb 0xa0e26083d90d6a 0xc06006800f0a9d 0xe601c803b0ce5) (w 0x308a1e8c22d04d9 0x293c3c7447382f2 0x3240ba8694892b 0x12be0888daf04da)) (q (w 0x226a259c43d0395 0xcd420244b585b2 0x12f64fe83d8866b 0x21e21bac3751079) (w 0x129c3e644bf878a 0x1a7c43289f48a5f 0x30243c745478f1e 0x2f1453788328a9f)))) (q (q (q (w 0x208a2c0c7090ee2 0x20c4426885b0ca6 0x1c0c0de84288b33 0x27520dec8770cd6) (w 0xcfc0078033071a 0x13441ec84050e0e 0x5b441384c70846 0x3734290416d9236)) (q (w 0xf64019800f080a 0x131c383842909a2 0x193c38388190856 0x12f441a433f898e) (w 0x1e3a19fc33f1036 0x246c790438d8d3e 0x29c104813c880b 0x16ae660878e827b))) (q (q (w 0x5922d6c87f104d 0x17066d7816585e6 0x6f638181bd02c1 0xcfa2e9c7031f76) (w 0x2a722f1c7a5086e 0x33641e683251646 0x10dc3bf88470bdb 0x1c1c3798bd10bf7)) (q (w 0x193c421461f898e 0x1c1c379861f0bf6 0x52c34a45fb898e 0x1ad43ce879107a2) (w 0x187e26884c10192 0xf3421884350d31 0x18a6558832519b2 0x1fdc3f285c10b5d))))) (q (q (q (q (w 0x131435f88091032 0x246a319c4c10d6a 0x10dc3934647886e 0x1fcc352864e8cc3) (w 0x69610581a48cdb 0x82e2e482210a65 0x2d841b38b1718d9 0x2ac41e685ed1646)) (q (w 0xfba299ccd9064a 0x5944e145ed8c6a 0x1afc22d86cd1686 0x194c3f14635898a) (w 0x399431a468b8fd2 0x1a6621b84548d2b 0x6d234dc2811801 0x1fb20dac7ef0502))) (q (q (w 0x9ea34fc7e708aa 0xf3435746b18a16 0x214c423884d0d5f 0x208a35fc8231062) (w 0x208a360ccd90d66 0x10dc376c84707fa 0x242408a4709867e 0x8d612682348ebb)) (q (w 0x7860f1885903c1 0x78e2c783a508c9 0x33bc2a6813f042d 0x85e2b58591054a) (w 0x3c3a2a6c22d06b5 0x1fca1d2ca5b074a 0x28d440147718922 0x3ad23bec80119a2)))) (q (q (q (w 0x246421b822d0502 0x2b1a3ffc0d11e22 0x6d441f481195da 0x1fda0dac85b0eaa) (w 0x21164008cd10b16 0xd0400784330621 0x25cc228891b022e 0x119c1c484c10d06)) (q (w 0x18941fa84c70e26 0x2166513862a8623 0x21961e3848f06c1 0x1e3243cc7a30c61) (w 0xc841d6487f894e 0x19946fa80630796 0xd742da84e10e56 0x11ec23a847707d6))) (q (q (w 0x219460f43218a6e 0x1344031871b17e6 0xeb61ec84bd08b6 0xf6410182051c8d) (w 0x245c58043cb8b5e 0x1a6c3c844bd9382 0x389c5ca8a2e89c3 0x23f43c948818936)) (q (w 0x17f43c887a3112f 0x1b0442948a38db6 0x8b44b546c18d66 0x22ce40087ed0fae) (w 0xf622a6c54d0fdd 0x122c3a348cd9bbe 0x1b8421f87728e8f 0xafa370c86514d6))))))) (q (q (q (q (q (q (w 0x30c2684773832e 0x134405e86b89213 0xf6472484d0922f 0x24ee15e826c924f) (w 0x1e3a4a2c437122d 0x259602c8d171e3a 0xbfe0898ea505fd 0x107624d841d0c79)) (q (w 0x348c48880df1ee9 0x37e24e84d709aa 0x20847a54911929a 0x1cbc52c8e6a9043) (w 0x25ae263868108c6 0x260e01980791779 0x1fd43f98a330fed 0x148e29188269317))) (q (q (w 0x264e4138dbf1fc9 0x20043fb86510fb9 0x22b645688aa933f 0x1a0419f886d1161) (w 0x20da4e3c8a3098e 0x297c26849939326 0x267e4e3899e93a3 0x16478e81f714ad)) (q (w 0x131c34086f301de 0x15ac2a4835d1146 0x3be45183ff0be2 0x3bc4e3c4a719c5) (w 0x275616b8a4c81df 0x3bc4ea89c70f85 0xffc4db81910f26 0x1fe2077c99f1146)))) (q (q (q (w 0x10dc327466d8cda 0x257c06187d7138f 0x131c3408f0109a2 0x39cc27c49f59146) (w 0x1f34192858d1da2 0x27d44a888351032 0x130c39884c70d02 0x27d645180ef0cda)) (q (w 0x129c51f8af309d1 0x267c25180ef13ea 0xf962b583e481df 0x98c1f281f710f1) (w 0xffc4f380ef14c2 0x12443e543e59146 0x131c389898b1212 0x105c0df86c689d3))) (q (q (w 0x36741cd888f174e 0x1fec66887f91c86 0x98c3fa87f31002 0x130c398845b0d9a) (w 0x3c44518b9313ae 0xd6c41844e989d2 0x19ac22d86cd0922 0x205a1adc22d0986)) (q (w 0x19c4a546c78ee2 0x12441ad88291056 0xd6e45184e90d8e 0x19a436f848d1391) (w 0x16c2171c2e30276 0xb8c17685cd049a 0xcd45d381c3087e 0x390c6ce839b14d6))))) (q (q (q (q (w 0x20043fb8cd10ff2 0x1b3413186230fe6 0x1d6c398845b0e36 0x39ac600424d8986) (w 0x16ca171c90904c6 0x1d6c51f83eb137e 0x129c17143358986 0x128c126822d066a)) (q (w 0x228c07783e506b6 0x17e2077c5830c46 0xd7435283f50572 0xffc46883770fea) (w 0x93607788a30fee 0x209a15cc3f50c21 0xd7415c88310ca2 0xae61ff88d106ee))) (q (q (w 0xddc3f687ff0fc5 0xae615c83ff11a2 0x26dc0c880d111cd 0xb8e1ff88d106ba) (w 0x52c0a98e0b16f5 0x230416282bf0492 0x83c35686bd0286 0x20a41d882a50d9a)) (q (w 0xae411682e31062 0x23440c88377049a 0xffc2f889b719aa 0x72a077c0ef1146) (w 0x1f8a0a5c7930ca2 0x1e6c0a5820f8922 0x6440f6414b8f26 0x72a126c78f03db)))) (q (q (q (w 0x52e3c9814b0d36 0x7dc253858d0fad 0x154c6c2895b0c7e 0x19cc29d81910166) (w 0x341c23b41cb909a 0xd7426880bd0186 0x154c76088b28573 0x275c15c853b0396)) (q (w 0x137c2608b930ce2 0x25144518847109a 0x72e07787930296 0x1f3215cc3eb1495) (w 0xb1605e80c3185e 0x2e4c3ad89d709a2 0x72c4a888370986 0x228c07787930296))) (q (q (w 0x10fc2e6848281df 0x21146ce839b0bbe 0x21ba0e5c7dd19a2 0x207a171c4c70d02) (w 0x228c22d871b0bf6 0x206c1e587e6866b 0x29ac21f856686b7 0xf961e68bd119b2)) (q (w 0x110420788c70acd 0xe6c2c582d3087e 0xf943f088ed1b3a 0x188c19a865106b6) (w 0x52c3d284570a6e 0x1d3438d86cd01de 0xcd6451879308b6 0xb6c1e2887f1601)))))) (q (q (q (q (q (w 0x27543d0879d0a16 0x15242a885530322 0x116c3a6833506ee 0x52c3d283ff0f26) (w 0x114219ac8a301de 0x30c3e68c2907d6 0x13441adc325017a 0x52c40c87f7106a)) (q (w 0x2c02207c8a3066a 0x27541e287cd094e 0x15442a9819105b6 0x1d3420783770a92) (w 0x20d441c845b0a16 0xffc3d283350fee 0x52e0a580ef1146 0xcd645180ef0821))) (q (q (w 0x20043fe81cb0fe9 0x72e22d876b0d9a 0x25bc01888751779 0xc602c83a303a6) (w 0xcd4311820f0395 0x1c52107c0ef1146 0xb8c107840f845a 0x19ac31183350396)) (q (w 0x72e45180ef0986 0x21d432c83f11245 0x9465a831f164e 0x131c38988190a46) (w 0x542107c837104e 0x16c2ac82d30462 0x8c66708bed1526 0x83c11880310f1d)))) (q (q (q (w 0x1da445e831b0022 0x20f441a88391516 0x209c2d688370fee 0x116c3a681cb12a2) (w 0x130433884c30e62 0x3bc0a58b9313ae 0x228c20840319146 0x1ff42bb87dc8397)) (q (w 0x26fc2d8420f9002 0x137c11684a70463 0x211c42687ed1166 0x130433884c30eb6) (w 0x19ac20787e685c7 0x16c4c6431f8986 0x5260a4867305a6 0xb8c3d085770f21))) (q (q (w 0x3bc0a581cb041e 0x7b20e5c0311146 0x1e3c1ca854103ee 0x206446683a70752) (w 0x7b602c845b0e9a 0x33840cd814917d9 0xfc07a845b0e9a 0x51402c81ed0746)) (q (w 0x2a2c45e88690226 0x20f441a8839058a 0x72c4a888370fee 0x1d6c4eb803108ae) (w 0x130c5c986810e62 0x228c077814b098e 0x3be451866c8063 0x3d642d83ad1045))))) (q (q (q (q (w 0x2d0c1b987470671 0x1e9c2e5886505b2 0x1c6c2c1853714d6 0x39820a4c45b0eee) (w 0xdcc19c828d091e 0xb644e18b4317ea 0x524412860f0297 0x1b342c1853701ea)) (q (w 0x398207ac45b0eee 0x3ba0a4c339051a 0x398a077c03101ea 0x2fd41b98339051a) (w 0x172c16c89c31686 0x3d63fb883d107e 0x116c366877701de 0x3be2c185370062))) (q (q (w 0x20c455d80d100a5 0x11ec04c405390b6 0x154c3f6864b1c0e 0xddc0e985490c6a) (w 0x2d0c0fb8053137a 0x14dc400885b05b2 0x10fc22085d680a7 0x1ddc24088570e4e)) (q (w 0x144c75741cb88b6 0x11041cd82190c8a 0x1df43ee8cd10aa6 0x1fd41bb86510a92) (w 0x200c3fc85cb0396 0x1dac366853707fe 0x191c41941cb88b6 0x7b42e5814a83db)))) (q (q (q (w 0x52e22d87770d9a 0x154c2a685cb116d 0xddc32881d30a92 0x14c0e5814b137a) (w 0x1ddc366853707fe 0x228c261866b08b6 0x116c366877701ea 0x3bc2c185370062)) (q (w 0x3be01887a680a7 0x10fc22086070431 0x22543a6876b0eee 0x1fe428585cb08b6) (w 0x3d640087fd1006 0xf94412850303d9 0x215422d871b0e9a 0x14dc1ff884910b6))) (q (q (w 0x1a5420887ec8297 0x52c32881cb90a6 0x14dc02988a301ea 0x110430341ed8062) (w 0x1ddc2458d41112a 0x1814397831f0e9a 0x7b42e582d908b6 0x228c07a814b0396)) (q (w 0x52e02985370062 0x81420682891b55 0x2d0c6d3872f0ed6 0x142c16c878508b6) (w 0x20e441f85cb112a 0x52c3fb883d106a 0x14e01888a300a6 0x19142c7855b07a9)))))))) (q (q (q (q (q (q (q (w 0x1aac37c8df50dc2 0x163a0a5c6a70d52 0x3abc21f8a45070e 0x2e9c3be821905d2) (w 0x8cc13182810736 0x14442d8807d0296 0x1cc43ad89d717ea 0x160c36a88d70ed6)) (q (w 0x15ec22d84c31726 0x3d426085cb098e 0x1fec40187f91c86 0x157429e40f59002) (w 0x19a4132414b832e 0x72e2d88373044e 0x74c0e585d1040d 0x72e0bc84c30eb6))) (q (q (w 0x32411381511419 0x2cc3c485b7019a 0x1cba059c84d0f1e 0x2cc5a182d90396) (w 0x235c3bb89d70296 0x116c26f8b930e0e 0x160c423884d098e 0x14c07a80ef05b2)) (q (w 0x5220a8c8a30062 0x1cbc3bb848f0512 0xb6422d8b430c0a 0x72e06489908293) (w 0x32e43f3851111e1 0xa04144828d05be 0x1ddc398848f0916 0x181439781490ed6)))) (q (q (q (w 0x172c16c845b0986 0x160c07781510ca2 0x228c018805301ea 0x15540548df681df) (w 0x213442989f704a6 0x116c3bb874d108e 0x526450884a8153 0x210c47884df0a21)) (q (w 0x122c0e281490686 0x2fd43028339091e 0x270c0bc80a90b96 0x1cc43d382d91686) (w 0x130c366876b0eee 0x228c07a80ef08b6 0x23c2054c0530062 0x5e459380ef8812))) (q (q (w 0x369c5fa851105be 0x1ddc39889d70e5e 0x2d0c2bd86cd0ed6 0x116c2618b9305b2) (w 0x20f441a883f0b96 0x2a44a888370fee 0xc6451803100a6 0xadc29e8e570ce5)) (q (w 0x19a43a487670816 0x130c3ad82d305aa 0x65c0e2853c80a7 0x3d60b981008153) (w 0x1cbc318805302f6 0xf041bf414989be 0x79c4b483e3163e 0x15ac43e8fcd0c7e))))) (q (q (q (q (w 0x17c44db88d10362 0x1e9c01888a307fe 0x1e2c508878c82a3 0x5ee16b8031051e) (w 0x1f3c103851301e9 0xc5469340f58fa2 0x351c2ba84b10a56 0x3d43c88aff12c6)) (q (w 0x130c33585831b5e 0x32840e9863103ee 0x33e472c867281eb 0x1e7426f819b0cd2) (w 0x3d43c781fd0f3e 0xb4c16a817b0c62 0x160c3d2803105ae 0x228c5c989d702a2))) (q (q (w 0x29643c640f58f26 0x35540a8c4c70d02 0x1e4c07a872f051e 0x3d63d387a50062) (w 0x337c1ca81c7071d 0x142c144828d05e6 0xa3c3dd87b702f7 0x1114095838a8363)) (q (w 0x222a0f3c7cf038f 0x6c40f381c702f6 0x10f4533417b8a6e 0x81a0d8c88b0f52) (w 0x32bc10c851313e6 0x6c4258863d0b92 0xb5c22d876b0f3a 0x6c631882d505a6)))) (q (q (q (w 0x12c40958ccb0175 0xb5c0bd81b10f1a 0x12b205dc45b0e9a 0x71c3c6417b8aa6) (w 0x2ec39789771212 0xc445180f50f4a 0x288c31240bb8f26 0x6c666d882d144e)) (q (w 0x1e740d8850b0729 0x107426a83c5085e 0x1e34258812b1ca2 0x1d3414782f30f16) (w 0x5520d8c2d708b6 0x1a1427980118022 0x22a410288bd09be 0x222c4a487d10a16))) (q (q (w 0x134c0bd864082ab 0x299c657842f0b92 0x12c43d0879d0a16 0x1d343668daf02aa) (w 0x1cc4335845b0ed6 0xb5416982d70986 0x2a2a0aac1b10c62 0x2a410086850022)) (q (w 0x1eec3db84df117a 0x4ac1ce40118f72 0xa3400881510962 0x16e41cd8289051e) (w 0x1e4c05d81550e5e 0x1b3407a87a50062 0x275c261873108b6 0x463d388a31726)))))) (q (q (q (q (q (w 0x369c19c81791cc5 0x1e4c16c8b431386 0x1ddc3d285cb17ea 0x160c008845b0d9a) (w 0x24d417e40bb8a6e 0x5e4143820681eb 0x30c039829082a3 0x28444b587d704c6)) (q (w 0x2cc0e981510f7e 0x5e433889d70152 0x137c2608b930e5e 0x200442682d91686) (w 0x188c01888a3108e 0x1ce05d85830022 0x1a9c19c855d0d11 0xa34508823308c6))) (q (q (w 0x2ce31189430502 0x29142ad8b270c89 0x28d410c82e9080e 0x16c403e80b30e5e) (w 0x1ddc3ad89d717ea 0x2e4c2bd86cd0ed6 0x1fec721845b0986 0x12da03ec5cb0ff2)) (q (w 0x2ce2d284d30a12 0x1a044b589651f85 0x1e2c0598a11098e 0xa3c23d83390aa6) (w 0x369c3b5877703ee 0x188c22d8b430e5e 0x1cc03e82d90b96 0x4445180310176)))) (q (q (q (w 0x1584394813a8063 0x1e145fa828d0abe 0x142c366876b0432 0x1fe43fe889508b6) (w 0x1ca40f440738b96 0x71442185870276 0x220c2068daa80fb 0x5e43b5807d0aca)) (q (w 0x369c1c8872f0512 0x116c3bb8339038a 0x2d0c3d285cb05b2 0x15ec28880ee80fb) (w 0x1f42aa884309be 0xa2419c8391038a 0x1dac3bb873102f2 0x130c5a1872f1b4e))) (q (q (w 0x1cc16c85cb08b6 0x4445180310f4a 0x11dc1a740118f2a 0x129c61482b9017a) (w 0x2f41a780c30f8e 0x275c261875b0fe2 0x7dc12640319726 0x1f62458a4480e7)) (q (w 0x2ce1e6835119b1 0x2ee16982d508d5 0x2f4077c4370d71 0x8a461487cc82a3) (w 0x5e624d852e82ab 0x23cc3c68d550f35 0x2f40a8815507d6 0x54626387070186))))) (q (q (q (q (w 0x2f425d87550d71 0x11d41f588f282f7 0x20fc508849d0f82 0x30c0a887d902f6) (w 0x1e4c3d284c70e0e 0x1e920a8cf19017a 0x3be78c80bd01de 0x2fb4100819b0175)) (q (w 0x20dc004829d0f1e 0xd6c40c8377007e 0x11dc0648839106a 0x2ee05e80c302f2) (w 0x2ec691812b0f15 0x23cc12b88a31dd2 0x30c0aa83eb0022 0x13842638707017a))) (q (q (w 0x3c643c987a501de 0x23ba05dc7a702a2 0x16bc02e82050406 0x460088ca681df) (w 0x355a05dc0bb09a1 0x4ae35981b308f6 0xa9a0a8c5ff1079 0x16c72086591806)) (q (w 0x55622d86cd17ea 0xba403c8e4f0cc5 0x130c39784170cd6 0x1cbc1fd87ec82f3) (w 0x2ec008879305b2 0x5ec6ba879082f7 0x443c9845b0d9a 0x95c61640118176)))) (q (q (q (w 0x2ee01f89b91a6e 0x17ca0bdc0591a6d 0x5ea0d8c111017a 0x7160888115017a) (w 0x78a008c0110f29 0x20143b484c70e26 0x11d424e87c6838f 0x420f1c0bd0186)) (q (w 0x24cc41141e798f6 0x131c38388471062 0x7b6451879c83d3 0x7b40fec28b0f31) (w 0x1f14315420f8f2e 0x1e64312847b0232 0x79c008820f1e32 0x89e51e87a0841f))) (q (q (w 0x174327843b0ded 0x8ce233829700c6 0x121c119845908a1 0x93619284c70e26) (w 0xfb41af87290999 0x116c3b5860d08ca 0x1d8c39584c70e26 0x1ca450e42538dba)) (q (w 0x1cac1298b230466 0x131c38987070de6 0x2c8c1194253864a 0x8ce1928cf306c6) (w 0x45c37b800d129d 0x337a132c43b084a 0x220c533862705f2 0xa242ea845c850f))))))) (q (q (q (q (q (q (w 0xa5c22f842c8513 0xbe41ca428d864a 0x135c21783c514ce 0x142c08c84b10716) (w 0x8cc12984e4851f 0x2a2c26387130de6 0x142c14788251a8a 0x116c3a6894d0f42)) (q (w 0x42119c4c30e62 0x9943274227844e 0x116c3a680ab06ca 0x130c398850b0d02) (w 0x131c38984650c1a 0x3acc51e82330f2e 0x83c0f381ed0f4a 0x2ae11388a30022))) (q (q (w 0x10ec16c828900e9 0x121412682870fe6 0x1d3436680ab090e 0x8cc22d87770ed6) (w 0x83c0f38eb3147a 0x440f687a5044e 0xa3c3d340759146 0x116c3a6894d0f42)) (q (w 0x79c0f687a5147a 0x10ec21140ab8022 0x3ee3c980fb0646 0xf4c16d862707e5) (w 0x121c24282870876 0x1dac3a6812501f6 0x1e8428583a308b6 0x1e9451e80750156)))) (q (q (q (w 0x1d63cc801103da 0xfac4da8c7908e1 0x1274215842d085e 0x1c1c3798119064a) (w 0x25340f68797098e 0x216403a801103ce 0x1e5400881e7129a 0x297a03ac5f50023)) (q (w 0x8140c440ab8796 0x1fac16c85e081f7 0x62666d88550ffa 0x45207dc27d01f5) (w 0x15e40a141e780c6 0x17dc00841ed8a52 0x1fd414587f2840b 0x9e417f420f8ff2))) (q (q (w 0x18d40f389c300ce 0x1b3440b87e31066 0x1a8c263868108b6 0x279c10784910982) (w 0x442113c3ff0a6e 0x1ff447a82338166 0x116c38d87f50fe6 0x93626386f30d02)) (q (w 0x79c07780ab0225 0x1a0440b87e3105a 0x89c1268491098e 0x44762820500ea) (w 0x3be248820e8157 0x3b5c2da83f91409 0x8b426f80250152 0x205c3f1882b0b5e))))) (q (q (q (q (w 0x19ac10780ef1052 0x2e4c4eb84c30eb6 0x3b14055820500ea 0x11da012c79b0022) (w 0xeb442a40ab95ea 0x3c340e482a481df 0x307c327420f936e 0x3c41e380b8844f)) (q (w 0x93619289f9044e 0x9341e687750171 0x2e6192845b0e36 0x199c05c8865044d) (w 0x2d841ec806300ba 0x1c1c22d871b064a 0x10c43734063898e 0x30a419f876107d6))) (q (q (w 0x1fcc05e8c731c16 0x2e631184c30eb6 0x137c0a480a90a35 0xfbc1e387748153) (w 0x114402e802f0cce 0x4440f3843516c2 0x1fcc19f8325022a 0x1a0422d871b0ff2)) (q (w 0x12ba113c4c70e0e 0x19ac2638681045a 0x10bc19f424d8986 0x89c30f87d504a7) (w 0x996008820500ea 0x2122143c635109d 0xeb43f7428996ae 0x36cc039428f849a)))) (q (q (q (w 0x2d0c5ab8059028a 0x2094116811507a2 0x1ce113828f0fc2 0x130c340866b04ca) (w 0x9961028075098e 0x1f82054c0a90085 0xc0a031c7e700c6 0x264460f85c10ac6)) (q (w 0x207c6d984df09e2 0x199c12680b91036 0x3240ba800d04f2 0x4441e88c010066) (w 0xcfc1138063022a 0x1d34340866b0ce2 0x116c26384c30982 0x115c008860100ea))) (q (q (w 0x18e1328205004a 0x9f413c81bf0395 0x270c5ab85e1004e 0x1b3442a85af05b2) (w 0x79c260867108b6 0x2e611684c70d02 0x72e064800d1779 0x130c340866b00e5)) (q (w 0x8140318075098e 0x1d60ba8b2c80e7 0x19743498c6b02ad 0x3241e8800d02ea) (w 0xf64268866b0066 0x1e4c11684170986 0x55e053879109da 0x17bc102c0bd1c25)))))) (q (q (q (q (q (w 0x55c36d422789a2 0x68450a8f9882af 0x32403a826c8343 0x148203ac22d1b5e) (w 0x2822147c3d91186 0x1eb409787c511ee 0x8b40a28801152e 0x34dc3cd8283134a)) (q (w 0x13443358059017a 0xa4601f84c307b2 0x1a94147c47f051d 0x2f469b8283045a) (w 0xfc1ec84d100b2 0x221c0d8429d8976 0x55c14e82908363 0x4bc277429191a6))) (q (q (w 0x141214ec42f13da 0xf041f583df0452 0x1e6c14e847f0852 0x1c1c02c80bd1a6e) (w 0x55c26383d909a2 0x8a6148878f11a6 0x390412886bb0525 0x3240cd85b708e6)) (q (w 0x10dc21c822d1b5e 0x1e7c14784bb0d4a 0x1a8c02c80bd1a6e 0x13041ec84d10cd6) (w 0x234c0ab82f10986 0x17d411482910f1e 0x112c3b7415797d2 0x55e0ab86da8453)))) (q (q (q (w 0xa460cd8ad50ce5 0x213214ec12b0f49 0x10dc0d842a59efa 0x2662095c3770256) (w 0x3dac41141b1825e 0xade18d842a854f 0xf7c508812d0655 0x36bc35a85808573)) (q (w 0x289c3d9843d050a 0x8b441988e90f96 0x12c470d8570850b 0xacc05e889d025a) (w 0x209c1428a750f66 0xde2142c0a71062 0x29c159c7910232 0x55e0ab8793058b))) (q (q (w 0xb6e4f6876f18b9 0xc341068209036d 0x129c03f41b78232 0x27604e814280ff) (w 0xc12104c52d1139 0xe245e0420d83ee 0x2c6418e83270852 0xec26387070846)) (q (w 0xb8e2e486ea85bf 0xaac15482a30139 0x135c51083e6813b 0x2fcc0c9872c8547) (w 0x2d9401382bf0192 0x130c3ad822d0bc2 0x9e0a684c10ce2 0x9c0b4810b0cad))))) (q (q (q (q (w 0x13043518119041a 0xf44116841704ee 0x29c3c884c30cd6 0x382c3a28268804f) (w 0x7ec0a6898f066e 0x3340ef899502e6 0x1a8c261866b0216 0x5a60cd84c10ce2)) (q (w 0x9a20abc1570db5 0x534182898f04ee 0x26540fb81ff03f6 0x42c0668cdb01da) (w 0x1a8c261866b0232 0x1e7c05387910982 0x129c0b483aa81db 0x534148835d08ee))) (q (q (w 0x42c06680c9132a 0x5a626086a3017a 0x9b20b9cdd1082d 0x19ac5f4822d1b6e) (w 0xf42106c1570986 0x1e4401382a9829e 0x1a344244027814e 0x7ec4c7826c8557)) (q (w 0xaac76c814f03fe 0x10e414941fb819a 0x251423982dd0d76 0x74442a8e410d72) (w 0x29c17881fb1072 0x130c335879f0336 0x2f426086710d46 0x45403081110192)))) (q (q (q (w 0x7463c784c70d02 0x129c7608dc908ed 0x5660ff815883f7 0x3b640a7826d18ea) (w 0x1840e881fb0f9e 0x45452c80bd019a 0x1e7c0cd8be90222 0x19ac26386810f1e)) (q (w 0x275c26086a30986 0x210a0e8c157098a 0x374413541ff8556 0x3b640a781f70557) (w 0x130c33581ff05bb 0x1e4408c84c10d46 0x18240b441ff814e 0xdaa0b4c19b0216))) (q (q (w 0x1b8c1488de7061e 0x197416e86fb0dd2 0x16c11580010cbe 0x25cc362873b00c2) (w 0x4643c881ff02d2 0x1c1c33586a303a2 0x131c26184c10d02 0x1e7c0ab80a708ae)) (q (w 0x562000c78f041a 0x53c304826d00c2 0x22140668cdb1db2 0x1a8c261866b0336) (w 0x131c34081110982 0x1e3c3cf815717d2 0x156417741698002 0x210c271811f19f2))))))))) (q (q (q (q (q (q (q (q (w 0xb7439586c9106a 0x1a8c4eb86231c82 0x1b14111822b0cd6 0x130c26084c503fe) (w 0x1e44076873b0f12 0x83400081690232 0x55c05382f10f1e 0x303c45a40018f3e)) (q (w 0x65c45240ed8786 0x137c2d88ddd0ab2 0x9b4006866500ea 0x19ac0e983d91b5e) (w 0x32406684c30eb6 0x28142d84169845a 0x210c42a84df0296 0x1d6c335822d02d2))) (q (q (w 0x55c26289d70986 0x211a0b4c0c9019a 0x163a0e8c1571d8a 0xd7423b847b079e) (w 0x275c22d87770a7e 0x1de2106c555098a 0xaf415d8197140a 0x334261866b041a)) (q (w 0x1ae421a89450192 0x3b143aa420d817a 0x1e6c35c879f041a 0x3b143bf420d817a) (w 0x251435c81d1041a 0x43cd879f02d2 0x1a0478a80bd17d2 0x33640344169898e)))) (q (q (q (w 0x197c33386751bee 0x1a040b4811080d3 0x55c3ce4169898e 0x15040cb8a0483a3) (w 0x16c41f5847906ba 0x19ac11684df0b6a 0x13144eb84c30eb6 0x3441fe876c841b)) (q (w 0xd140fd87d68457 0x9b427c8451057a 0x1cc433581530652 0x2f426289d70986) (w 0x83408a89450456 0x32406684c70d02 0x74c0e880bd0186 0x5a408880d10f32))) (q (q (w 0x1e7c5f484c70d02 0x2720b4c0010f36 0x1f5a04ec1b705e2 0x6ec04e8375124a) (w 0x6ee08f81b704ee 0x6dc08c8fcb0f75 0x1e6c3ce81230376 0x60ab800102d2)) (q (w 0xddc40d832119b1 0x2f41ff822d0156 0x1c6c42180c9019a 0x1d6c26386f308b6) (w 0x211a0b4c8490986 0x6de0ab8ec5128a 0x30a431e83eb05c5 0x6dc1168169094e))))) (q (q (q (q (w 0x29c3f3895f017a 0x55c41a8157110a 0x10d403441698002 0x2ac419f800d104a) (w 0x3340e9811507a2 0x116c38d81690192 0x19ac26386f30d02 0x2ac1bb835d0986)) (q (w 0x40ab83ff017a 0x6dc077881e836f 0x2f400080ab06ee 0x1a2055c15707fe) (w 0x4541e88435001a 0x2ac66d8ee502da 0x1c6c06480cd03a6 0x19ac263868108b6))) (q (q (w 0x1a605387910986 0x55c76280bb0e11 0xf64007894e8157 0x3e261873102a6) (w 0x3c5f98c1f10d5 0x3b9477e850b169a 0x34405e80ab19b6 0x3b1422d874d02d2)) (q (w 0x29c3c8800100d2 0x1adc1248292801f 0x10e40f98e0b0d1e 0x1640a2800d02ea) (w 0xf441348945122e 0x1a04178822d022a 0x1e44261866b098e 0x1a60688799014e)))) (q (q (q (w 0x3bf2077c9190d3d 0x3b140558cdb0d32 0x4007862300d2 0x1e6c0b480d1017a) (w 0x36cc136400f89a2 0x56445340698bb2 0x206c40f80ab857a 0x1640308d3700d2)) (q (w 0x2f406683d90bb2 0x130435184c30cd6 0x5a626386810222 0xf6413680610155) (w 0x3344428cdb12fe 0x130c33580a701a2 0x4440ab84c10d46 0x1e3c00080a702d2))) (q (q (w 0x55c00784c70d02 0x2234013400f97d2 0xb7c63f40ab8f1e 0x210c423881b086e) (w 0x1ec449287c882d3 0x6de26386f30eae 0x6dc3bf864f103d 0x1bcc091811f02d2)) (q (w 0x2f405d810b098e 0x29743cb40bb9d8a 0x131c383879d0f4a 0x39c084845082d3) (w 0x356c4d8865b0636 0x5a4073c3771a6e 0x3b1405d86c500b2 0x40ab800f058a)))))) (q (q (q (q (q (w 0x53c49d86088177 0x5a6085879d0213 0x130c335878f0f22 0x55c053800f0176) (w 0x5f42858292836f 0x390456986bb09ea 0x9b41358dd90446 0xbc451b881b1b66)) (q (w 0x130c398866b014e 0x184263868112e6 0x16407386c500b6 0x2ec3c781b70d8a) (w 0x429b8123058a 0x29c007879102ae 0x39e08581088177 0x3a05dc0bb0f35))) (q (q (w 0x3c5a091c0a70566 0x51415540bb8176 0x6de261866b03e6 0x6dc3478b311b8d) (w 0x1e4436280590232 0x70c61c41bb814e 0x2b4c0be8199131e 0x9b41358dd90446)) (q (w 0x18402d879d029e 0x1b140dd878f03a3 0x1cc435181230176 0x14dc26184c10cd6) (w 0x29c3c881570002 0x218419d4001801e 0x3e6ad89b10632 0x51413582771255)))) (q (q (q (w 0x19ac1ec805903e6 0x1e4400082110986 0x7ec42440bb814e 0x25fc0a7895f0e86) (w 0x8b405e80d104da 0x19ac0cd80a7120e 0x55c26289d70986 0x251476287a48247)) (q (w 0x48c26386811e36 0x1e7c05d87910f1e 0x350c13640bb814e 0x48e261866b07b2) (w 0x6ee0008211045a 0x34dc1e288b10a41 0xf6402c870909fe 0x2ec05381bb1d8a))) (q (q (w 0x2f40ab80010422 0x6ee5f484d101a2 0x1a413689bd12fd 0x130c33580698f1e) (w 0x7ce11683ff01a2 0x1e6402c8d3718d5 0x2b20fdc0bd07b2 0x7ea056c3eb08f6)) (q (w 0x2ec0dd878f01a2 0x5ca05dc79b09a2 0x29c3c881190422 0x29c3c8822d0156) (w 0x35aa055c0010176 0xb743ce41738232 0x130c260866b0d46 0x43cf81730f1e))))) (q (q (q (q (w 0x29c3c881570232 0x19ac0b441bb8176 0x1e3c05387910986 0x2ec000815702e6) (w 0x1cc435181d082d3 0x130c26086c50cd6 0x1e3c0b480a70f22 0x2ac0dd853702e6)) (q (w 0x605d800102ae 0xfc141822f1779 0xc04721803903a6 0xe8c3fc87fb07b2) (w 0x600087928073 0x894505849f03dd 0x9b445d850f045e 0x1f743fc814f118a))) (q (q (w 0x130c398866b0ff6 0x9b4685826a8157 0x2ee019814f00c2 0x174089803b18fd) (w 0x44405d811480bb 0x2c2a0b4c6830d6a 0xddc2a48881150e 0x6ec28083828377)) (q (w 0xffc00080a706ee 0x124414241bb82ae 0x13420e8c0010976 0x1e4c00081d10412) (w 0x29c0dd89d10376 0x385c050800e8377 0x3e00081bb02ae 0x40078a27012d)))) (q (q (q (w 0x1ecc259839283a3 0x124466d88851dfa 0x3c0e8879109a2 0x1e4c0ab80a71d8a) (w 0x3254184400f8376 0x130c3358daf04ee 0x1e440ddc4d10186 0x1f220e8c001014e)) (q (w 0x30c7098a3107fa 0x131c2688681017a 0x744000845702ae 0x1e4c007889303a3) (w 0x1b415389ea801f 0x1b640f881b1046 0xd3403782111c49 0x33f45168b010ede))) (q (q (w 0x7be1ef803f1c1a 0x3c0f781d10f25 0x1e4a007c8d30002 0x3c3c8811906f2) (w 0x385c5c641d1814e 0x2c6c70a41ef93da 0x289c6158309143e 0x2cc47a941fb8232)) (q (w 0x1640db868f03f6 0x3b143cc80d10d8a 0x7bc0538791027a 0x30e40cc42098232) (w 0x2b4c125815902fa 0x36e46ec826b04da 0x16c03087a10f3a 0x1e3c3cc80d10d8a))))))) (q (q (q (q (q (q (w 0x1a8c35a87310412 0x1e4429b84c10986 0x1e4c08c81ef014e 0x55c000800f03a2) (w 0xd7449b879882b3 0x135c5c5847b1412 0x5641ef88d50f26 0x464000815703de)) (q (w 0x23fc1844159801e 0x135424e817d9ea6 0x12747a941998232 0xfac54c82a3119e) (w 0x4f40cc842f0852 0x131c38381190002 0x6660ab800f02b2 0x30c0738e130f9d))) (q (q (w 0x463586c5017a 0x130435a87930f22 0x1e3a061c157014e 0x56400780c30332) (w 0x5ce0b9800e8333 0x31ac7a982050d89 0x6640d881730f1e 0x5ce0ac800f0002)) (q (w 0x243c3068aa11535 0x34407e833d08f6 0x1e6403689dd0546 0x1c1c3408119143e) (w 0x116c3b584c70e26 0x6dc150868e8333 0xe6444e86c500b2 0x4f476287930332)))) (q (q (q (w 0x3c3c881190002 0x55c0b981d1014e 0xa343cc41d182b2 0x31ac36288851366) (w 0x564263870702e6 0x7443c741ef82ae 0x3c08c8d6b03de 0xa3407387f483a3)) (q (w 0x1c1c35a88851366 0x31ac26384c10d8a 0x5640b981d10f1e 0x29c007879102ae) (w 0x134405e8102801f 0x81426840e7883e 0x16408241598002 0x426883d9017a))) (q (q (w 0x1f5c0a28a96820b 0x1643d48ec5134a 0xa0c1ec8a59045a 0x130435a84c70d02) (w 0x4bc3c8803f001e 0x1e4c00080a7020a 0xff4639410582b2 0x115c26881bb0f7a)) (q (w 0x40ab84c70d02 0x1e4408281590f26 0x107c0204105814e 0x135c7a98a13122a) (w 0x27b470b806b119e 0x2b8415141598232 0x135c217842907d6 0x5ce263870709aa))))) (q (q (q (q (w 0x17ac1e282c30f4d 0x126424e849b0f42 0x41408c815902e6 0x41600781570002) (w 0x30ac51080e708a5 0x4b424e8a0f0a5a 0x1412073c02d0002 0x1ad43c980271042)) (q (w 0x46400780010982 0x1e3c07380a70f22 0x89c0004027820a 0x30c01381050f1e) (w 0x9e082878f004e 0xf7c77c8f5301cd 0x30e00080270362 0x28845a080df030d))) (q (q (w 0x4013812d093a 0xb4061c00f0186 0x9c0d880c31ea6 0xe4c40040278002) (w 0xb63fc87fd0f5a 0x25bc4d080031169 0x353c1354003814e 0x164001878f1b72)) (q (w 0xb43cc80d10d8a 0x130421186b50636 0x14b45138c2b085e 0x40538791025a) (w 0xe0078157004e 0x3b2016c027012e 0x119448a835d1fee 0x2aa40ff847b0f1e)))) (q (q (q (w 0x3d4c3cf879314ea 0x131c02c87130f32 0x227401681190d8a 0x9c00080a70006) (w 0x234a001c00f02ae 0x424442402d804e 0x1ad43c7895718d6 0xde476240c38982)) (q (w 0x1e4c0618f9f0332 0x29c3c8812d005a 0xc0ab80270002 0x25e01380970187) (w 0x4647a986ff12ad 0xc061889d012e 0xae2001c0270002 0x26ca04bc12d016a))) (q (q (w 0x30e0858885051a 0x31ac3c78211036d 0x30c06fc6c500b2 0x131c38388d30f32) (w 0x55c3c8812d012e 0x9c00080a7001e 0xee45c540c38006 0x235426b88111412)) (q (w 0x37c3c840e787be 0x29c007815701ce 0x30c44e80030002 0x4640164001804e) (w 0xdc4d640018002 0xc6c5db83ba8007 0x23143fc89ad0a12 0x2c7c516400f9c86)))))) (q (q (q (q (q (w 0x9e4e084bd0ad6 0x10dc0d08bd110a9 0xb63608d7706aa 0x22001c00319f1) (w 0x369433940379c12 0x130c3ad85b507d6 0x37e21e81aa8187 0x39e512850b0f75)) (q (w 0xb6a082c2291551 0x193a084c9ed0892 0x15b471b410b885e 0x149c529412d87be) (w 0xf7c7638e8909a6 0x5660b3878e82af 0x1ba0aec15d0f1d 0x6b43c7406f83a6))) (q (q (w 0x5ce0f5878e82cf 0x1e3a0afc15f0f1d 0x273c3c7418783ca 0x686605878e8333) (w 0x1e3a0d5cbeb0f1d 0x306c3c741ad997e 0x6de64e878e8363 0x1e3a0ddcda90f1d)) (q (w 0x74c4de41d19c3e 0x7ae4bd878e83cb 0x1e3a0f7c1d3041d 0x74c56b41ff8c16) (w 0x3960e980e4840b 0x29c2104c9a70f1d 0x2f6c3c7420d83a6 0x8467aa878e841f)))) (q (q (q (w 0x1e3a111ca390f1d 0x24a43c742279c7a 0x8ae1a3878e8453 0x1e3a124c1d31e8d) (w 0x14743c7424b9f7e 0xa364a0878e850b 0x1e3a148cbe10f1d 0x1d643c74293905e)) (q (w 0xa9e53e878e8547 0x1e3a155c1d30de9 0xe5c3c742b38f6a 0xaf6390878e8577) (w 0x1e3a0f8c1f10f1d 0x22243c742c3915e 0xb6e2ed878e858b 0x1e3a0d2c1a50f1d))) (q (q (w 0x25b43c742dd8ae6 0xb8e4c0878e85bf 0x1e3a141c2830f1d 0x4f43c740198032) (w 0xe601c878e827b 0x85a0f9c1d303e5 0x48c3c7421783a6 0x1a60e980688247)) (q (w 0x1e3a076c0ed0f1d 0x7b43c7409d813a 0x7b6663878e83a7 0x4141528a351099) (w 0x213c4f68109085e 0xbbe7eb8e78854b 0x1e5217cc0010021 0x12fc0d942ff8002))))) (q (q (q (q (w 0x376402f41b3886e 0x4641c5894c80bf 0x2f40bd834e860b 0x5ee0008111022a) (w 0x45413481531305 0x1ad434187f90222 0x1ad41358daf0982 0x11420a9c3a30982)) (q (w 0x1fd406583f51596 0x2f401980591a6e 0x13043418111022a 0xcc0e5430d8746) (w 0xe8c088811507a2 0x1ad4341830d0397 0x3b8c004430d8982 0xbe41868ec4861f))) (q (q (w 0x40318632861b 0xc3417f853704c6 0x463d82f91d8a 0xc360a7826c80c7) (w 0x170c45380350b79 0xc3471f40358ff2 0xd411682d5063b 0x2fb407d87ab04a2)) (q (w 0x1a8c22d86cd0402 0x130c3ad84c10d6a 0xc86154880a84a3 0x130435a80010fe2) (w 0x188c30082508647 0xa7c13643298646 0x1ad413183291e9e 0x18c29b8ec50982)))) (q (q (q (w 0x53c135406385f2 0xb4c0a38e3e853f 0x1fe411682d5188a 0x31ea194c0a3053e) (w 0x18e031832b8002 0x207c02fc05f1889 0x3b1417c43359e9e 0x12c424d8f40866f)) (q (w 0x5942dc82d715de 0x1304338868302a6 0x298c17f8793140e 0xffc03182f90a6e) (w 0xd3c1f581e282a7 0x1304341811108a2 0x464b80010fe2 0x38ca0a9c15300c6))) (q (q (w 0x4541e88111001a 0x5942dc82d503c7 0x1ad43418c0104f2 0x3ec0b2c4c10ce2) (w 0xb5e22d86cd0a6e 0x596600827d02c9 0x54c3c982d70f41 0xc14226862a82a7)) (q (w 0xbe4000815305af 0x54e17c8ec500c6 0x188c300853704a1 0x43ca87a105f2) (w 0x9e401a433982a6 0x19241008bed01f6 0x1b3400087f10ffa 0xd626086a308b6)))))))) (q (q (q (q (q (q (w 0x9e415f81930639 0x8b419482f504fa 0x3b243ca83350327 0x419c81190f26) (w 0x188c300853704c6 0x1ad422d86cd00c6 0x130c3ad84c10ce2 0xbe476282f902a6)) (q (w 0x1304341817a80c7 0x122c493836e82a7 0x219466c805d10ae 0x20540a988051be6) (w 0x44058809101e 0x116c38d80630a6e 0x131c37984c10d06 0x72c039405d8f26))) (q (q (w 0x1ad402e8635107e 0x14dc00084c10d06 0x26202ec79300c6 0x2661bb89bb15ea) (w 0x24a0a9c6350f4d 0x98c000880503e6 0x180473282508127 0x215416c8a4082f7)) (q (w 0x18c000879502f6 0xbe401ac537006a 0x344234405d80ba 0x2d7a068c1411766) (w 0x217c1ae845115ea 0x131c3798809101e 0x192c23d8d2a82f7 0x2f42a58553039e)))) (q (q (q (w 0xb645ab85e10322 0x140c5cd832502f6 0x4c4116814101a2 0xffc03180010766) (w 0x3b94268405d80ba 0x54c3c9417b8c6a 0x72e17f80630a6e 0x25320e7cee507b9)) (q (w 0x13f450384d5093a 0x17820f9c1190002 0x7cc0e782d91e2e 0xbe402e80630f26) (w 0xd40e5805d85fe 0x71201ac05d05f2 0x2b202ec4c10d06 0x34dc4dc847700b2))) (q (q (w 0xd419b406386ee 0x44405e8062806b 0xe8c5318b68815b 0x72e13f82de838b) (w 0x71429b805d02f5 0x17617c803507fe 0x87a0e7c4911065 0x1740f281cf061a)) (q (w 0x130435a8793045a 0xd41ff81c505fe 0xc34424405d85f2 0x71611684c10d6a) (w 0x4c20e7c05d066d 0x31ec0e740d181a2 0x46409641cf8002 0xbe401a81cf00ba))))) (q (q (q (q (w 0x1fc202ec2f91d8a 0x4b600087f704ca 0x3f9c4c485e519dd 0x15ac4db8b091f4a) (w 0xeb440a41cf964a 0x20fa0f2c809100a 0x79431a8825049a 0x4b41ff8537039e)) (q (w 0xd402e82f90002 0x71a0f2c00118f6 0x201c1a788150902 0x5ec0e3c0011012) (w 0x7944f38537025a 0x34402e803507fe 0xd400081e513ce 0x1e52068c3ff00ba))) (q (q (w 0x14dc0e7815382a6 0xbe4000879307fe 0x54c3c9417b806a 0x14dc000817b13ce) (w 0x54e01a83ff00ba 0x165a068c0d1066d 0x1b343e0827f10e2 0x24c068417b88b6)) (q (w 0x24e01a805d025a 0x130435a845700d1 0x8b4049802504c6 0xffc02e8001025a) (w 0xc8a034c0d1006a 0x24e0688069024a 0x1fdc40c8c5100bd 0x98c03483230126)))) (q (q (q (w 0x34426086710d6a 0x39f43f9405f80ba 0x17c76240698ff2 0x4190405f85f2) (w 0x9b2049c4c10d6a 0x7145a18b5703aa 0x1ad43c9822d0126 0xffc0a981ef0982)) (q (w 0x24e17c8ec5006a 0x279c3c98463076d 0x46402e83ff1336 0xbe401a805f0126) (w 0x24c08c80b50002 0x3b1401a82f900be 0x4451803585f2 0x17e1ef82aa80bb))) (q (q (w 0x43f880730fed 0x172039c0010262 0x44201ac0350bea 0xd426086830072) (w 0x17601a82828073 0xe601f8039045a 0x1c385804f06e1 0x17402c80bd028a)) (q (w 0x8b41ec811107a2 0x1ad4341803900e6 0x65c4f240078982 0x196c477807506ba) (w 0xf4402c80cd001a 0x1ad434181150222 0xe626289d70982 0x23bc26f814b0815)))))) (q (w 0x33403a82790ec2 0x1a0c08882691c16 0x13144eb84c10d6a 0x13e261875b045a) (w 0xa1c22d86cd01f6 0xbb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,4036922185888840249218562394648995687376961574),(3,569520125997684982728465170464),(7,32703909357245053949453923665505833452152568602671),(8,16644571322),(12,1058469619772219438),(14,113812004331655),(18,67707889606682459985420320),(19,1139543212648259791),(21,16980123835),(22,7140032177227444083076548151484448),(23,846785747288899124062220148751),(24,626455695180450689506892840987),(26,15772106807),(27,8670956117324985417866),(28,313094174059781966524039516280600316411936),(30,1085491218207809689),(31,14698537099),(32,8117486221324924985492),(33,39881586242154793436902133908132724768),(34,517963989892988957),(35,9335115480016474161266),(37,1292563332779548686),(38,995415378242396315),(39,19940752678816973664259500359289143302),(40,623996742056138868812214173756),(41,492749472769627473792103522737424108576808),(43,1053970420540760265),(46,343043508209356592762152875570106609172486),(47,5132063720829809780794784303964207),(49,8670956116771672432672),(50,74962256072979098611605536),(52,886434588963856399784307253295),(53,1013431426891767841),(54,931005871798895170287752036407),(55,78624343506991),(57,1008919578711842874),(62,2535600813684069096083428248813612),(63,1139532216457388065),(64,1058448728715903022),(65,134702389682331),(66,792727003308638254),(68,12550594707),(71,9003029042994028437618),(75,72846414721437680665108637),(76,9298240006267967594703),(77,8117526758669172293772),(78,1121519465469952033),(79,4612167953620597448730),(80,1171488),(81,11806425149670160793647),(82,132506185113633),(83,1581239),(84,2268364313744760512468502519635505475591025628531971776544),(85,579425458483194323611972747311),(86,10552596076484711161888),(88,1269792),(89,58492806847479776270408966350062223387),(92,5111761466099827669779867266113568),(93,767557282543085305571215368207),(95,563016481593114715),(96,224852074258438),(97,66194370739048437453832234),(99,139104395567159),(105,1824007880823758854),(106,36270136028414079079350296),(107,27202970889757340920266758),(109,9335174030109896728768),(111,66528171450393),(114,8634062609383940841519),(115,767595365514467839881828032559),(117,563013732679770189),(118,69520872489714884996612142),(119,41210733378193380244164358285149257760),(121,114852565094406978030247963),(122,37783211994006760236449824),(124,1558295504352829451),(125,11806425149669825126432),(126,12766687287315840753683),(128,517972787999858726),(130,8302021240798597095577),(132,1121520016971915424),(133,14563467343),(134,104581381537576552160452686),(135,3357685767769604374542),(145,792663774342791200),(147,105563586494497),(148,76471679362562207540445216),(149,8670956116769457840160),(153,9187577554574281023641),(154,4543794605395098277303889389887624),(156,111234457600773039487164461),(157,222104838832168),(158,1058472369222688814),(160,1135030264285593633),(164,492749472769627473792103545255422111186976),(165,13356005718149585920045),(168,136354475729016),(170,309521582225676827615438168070),(171,623997044324487281515031126223),(172,127004801294382),(173,100616656707630),(174,92919940833326),(175,127004935774254),(176,12618689958979742621784),(177,4243043903368260304929),(178,34760528316430630261211168),(179,102815813951534),(180,130870426294835065087451168),(181,842271545871089778),(182,1008926171016658976),(185,94019452526638),(187,891425031574052344718489616454),(188,20771641887982813561503031463181025307),(189,76167935004402137591898144),(190,869289296821190689),(191,15705333875),(192,3357559653233391304733),(194,15235178610),(195,97318256042030),(196,623994323392626722030972960833),(197,35738154893360),(198,819754100241612915),(201,18582182966027897788169410492178592639606954155701189640314913),(204,93469830922286),(206,32340684347767820887670790),(207,121503753134106),(208,8892380109248801128494),(209,747805852612901954708832616486),(210,8892366574258851520558),(211,66196436765371994835517454),(213,102814673100846),(214,76473413397078220452659246),(215,4612194984015260409898),(216,71032730812578761746235438),(217,871582634144947686613256175648),(218,41875712459458703910683880769037008922),(219,842274846687969326),(220,114362497228815),(221,8080516174183534911534),(222,127248593081348227166904375),(227,623989487689438337702421815328),(229,130872344585080295169196057),(232,1085473625216540718),(233,9187564032779745656878),(240,747788327911460495553596801038),(241,6288255113593283346388746458431520),(243,157235464634375),(244,9150621008334825652339),(245,842273745968087086),(246,1121502421430042670),(248,76170997641370311213563950),(250,111832242766699426004688923),(253,5030594717292325109778235694104609),(254,119854485790799),(255,842265499630714926),(258,8634112168221362970671),(259,4132304886632685076520),(260,1085496715766095918),(261,9039958564888953380979),(262,1053945129088679983),(263,7600851285371643805742),(264,1062978719843835950),(265,517964540790112282),(267,76473708761182570936164399),(268,1693419988130267192),(269,12618090913706902036495),(270,8634112159971199967296),(273,8892371099300566212654),(275,1058470171138678830),(276,9335137998013403193390),(277,986391132597272622),(280,13651730146204790308914),(281,7140235210873996126758907025154080),(282,4206132396422405898246),(285,120410819158130),(287,102816619585650),(288,102816350888050),(289,1085491219147391136),(290,116562393710707),(291,7718264902),(292,1053939631060500527),(293,1085460428459401262),(295,10551902445167423258650),(296,313090684633481316903372031685358673846304),(297,1035951074161836064),(299,120410684416114),(301,1085491219147604110),(304,14161436786),(312,134704335839346),(317,37783396483986938428579873),(322,9187347846251588730926),(323,5111746610819134821233990375424032),(324,76170812597398444479758378),(325,63228831555663),(326,932345738582646830),(327,113805963755552),(328,932341891231440942),(329,71032730812578761746489390),(330,9297861658260877738016),(331,56630151036942),(332,916146359718113023418067058738),(333,1139531116141191283),(334,106394622769614250159382560),(335,1396172513092231215),(336,123708011618457),(337,932338592495321134),(338,41875428508211318492215479920038330423),(339,8892371099300633321518),(340,11437499296285878313007),(342,139104395993293),(343,111230030850620838470582320),(345,71031291678273249297186862),(347,22952861784),(348,614091105900270054030630723741),(349,8486434621845811585070),(350,9298240006267967332398),(352,31131906138137327657369638),(353,932341891030114350),(354,9335065914029139451950),(360,1139543210299138205),(363,1139547610023460897),(365,72846525437937515333238830),(366,842257801707143214),(367,15975628001108501577760),(368,12618689958981890105414),(369,71032730817071915744944174),(371,279805884528870633537433624608),(374,37478951172067865624117276),(375,1085473624478236718),(380,2031802),(381,1711436585663037532),(382,1441187618913452064),(383,1523776),(384,517972787932028935),(385,1657386792527921200),(386,1139534415279947809),(390,1396172513025081391),(391,932325396812218414),(392,4464630035876059406362),(399,69519949787682791498457147),(405,15033909281),(407,1044962122310926407),(408,8560329705973458714759),(411,1523826),(415,1035951073422671904),(417,4612231017211802509372),(420,1008926173768138785),(428,4612231017211466883163),(432,1585320401323032608),(436,1585320401323098192),(438,32039633624114613744893962),(440,93469629595694),(449,136354878374003),(454,96722736381093845670412320),(461,11806461178467179749408),(463,130306826412147),(466,856692290581895072426550837263),(469,1080987066341130273),(472,792358098593123057195991621664),(473,1035951072483262497),(478,936862535235256395),(485,4169319980767008710688),(488,1396179110363324454),(491,1558308699163549722),(492,262158),(494,4243043903368260231194),(500,292764765326147598),(503,4243124977508542398470),(507,123708951232545),(509,136343804387383),(511,15436898419),(512,1117027412326383731),(513,1139534415481012377),(514,12618608894192221315160),(520,1117024664419754081),(522,70730241049186286936604787),(523,3758546994),(525,1116998822540869784),(526,1139534415481012339),(529,720966),(531,12012945463),(545,1121525514932789455),(547,136903761952921),(551,9150566911256583331915),(552,671814),(554,307045703955184262902547415072),(557,413),(561,1135012671697158205),(567,1116928445407166496),(574,911200039874296828144063881264),(585,563003285104230429),(586,106115422855214),(587,563012083009683516),(591,4612203994514123972650),(592,4464621008333423632416),(593,139104395944141),(602,4611978784842451255321),(604,8892344070006086434985),(608,432),(609,420),(610,416),(611,428),(612,424),(613,1116998272919207993),(616,262170),(629,990912328773484659),(635,986399381619105906),(638,1058469622188712051),(646,114852565094406983399596124),(651,132504104468526),(652,995407130629849244),(653,4126125166683064173642484422395012804478689324),(656,53332220182560),(662,1121520016166494365),(665,3925396716716939097658544245706516263925776416),(668,13651725658005238079538),(674,9335038901779036323954),(675,8670811923511693918240),(679,129205166882862),(692,896306371617738378730550288463),(695,8634112174262502154254),(699,4464621025926280831008),(706,138546586230899),(711,53332488618016),(712,1139547061341233267),(713,76473708756678420748140659),(716,76171477274744371341623411),(723,76473708756678421083684979),(724,12282200097),(725,1058470170803527726),(731,481918149437308975),(732,35738154827808),(733,1013430326574817395),(735,517972787932512298),(738,623994324019964650324212531314),(739,8338874180054748971122),(743,20771520163811004558456401839370944518),(745,127248593081390560176701495),(750,53331616145440),(752,517946946456313882),(753,9150621011633360347168),(756,34456784196986082125275168),(758,68457574539831355788750216222407213062),(767,16644497505),(769,842259450974584878),(775,9298276019114752237646),(778,12986944727088460570656),(781,2535600816102105108162437013962792),(782,1058448727910498350),(786,63228093358106),(788,58492806419150407278871016666615636000),(789,12886147105),(790,842274847359058035),(791,842273197957398643),(792,35737886392352),(795,9335156013512968044752),(796,1103481976277581939),(801,3758546982),(803,66528171794523),(804,72542633564303475236790304),(806,36574175408367542557081632),(808,12281913441),(809,563013182521303119),(810,11806425149670160719904),(812,213856219643910),(813,1035941727305842822),(816,563016480385097760),(819,224851335921670),(820,224853617901608),(821,3449143),(823,50029926785038),(824,3547451),(825,58830449360938),(827,211692274780995598),(828,3383583),(832,3514655),(833,3547423),(835,5111783787106199810167835981381839),(836,220455571390504),(837,70730204047595803461148726),(840,7674777839166848057376),(843,164380478373928),(849,3547439),(854,3383607),(855,4169446102449846444111),(856,37783396483986388672765985),(857,1585333595798208544),(858,3547447),(863,614090803668837668371406192737),(865,72544293987523164351414387),(866,213006),(869,1072090530805336304144766730269),(874,3547457),(875,916146359718113031114648567858),(876,31132939250394243316989962),(877,1892466),(879,222656742391880),(882,3318087),(886,74961887246188416812662816),(887,616567892599378002565429207196),(888,3481935),(889,3514703),(894,93698650796007409249083425),(896,1139543211977146528),(897,3449175),(898,9335174032310597853400),(899,3514711),(901,986399379404505203),(902,1080969471202172961),(903,108203325485551235583762511),(904,1747449987975569480),(905,3514715),(906,1396182409300860978),(907,222108463186019),(908,70730204155719028157448218),(910,37783211994024354503131168),(911,869297543158382706),(913,986403780672577675),(919,35738154893344),(920,3449191),(921,3481959),(924,132504104665134),(925,481917599077490714),(926,132503232192558),(927,3481963),(928,139104932815061),(933,9187564032779678744752),(935,15033663521),(936,1135030266030686301),(937,1139534413333717165),(938,1135043460572610649),(941,3449203),(942,252231818252910606),(943,1139547609620906184),(946,139102919286941),(951,123709890977992),(953,11585037196439035723821),(957,12987642858157554401312),(959,1117024664016519257),(960,792356587177400500631468638240),(961,102816485163122),(963,102816485294194),(977,136352328237113),(981,508942495779250208),(1002,1139547611097399374),(1005,102816619405459),(1053,9150580461642917494817),(1064,9150666052578712027296),(1067,563003285842821152),(1068,1013423728498024481),(1070,131954280636463),(1073,113813011112078),(1075,132504104575136),(1076,9150621011627119288416),(1078,157236270161952),(1081,2941215),(1082,6107168787),(1083,3449209),(1085,596758433233301089616807788576),(1096,7342801794834034060705374474338346),(1098,544999334170386520),(1099,102262299361335),(1100,1117024664621293736),(1101,292766964819165209),(1103,9298244509318241452204),(1105,136354945564858),(1106,517973337956999210),(1107,11142297321521979711530),(1108,11806425149669892284448),(1109,70730646877534465519370282),(1110,579425459663894030720105799722),(1112,1117015867520663641),(1116,70729761325728686972256298),(1118,108203325485551235583762470),(1119,7464223873909382567510261274902572),(1122,7261682063565781206096727329161263),(1124,767597786022758013658624090162),(1125,1139543212648169641),(1127,123709622419609),(1128,1139543212648317130),(1130,1085491219751624864),(1131,3514721),(1132,864735114222420015),(1133,9187577554574884929689),(1134,1139531664017686696),(1135,1085491219751575712),(1136,7261682063566002567025611843829807),(1137,102814874558598),(1138,990463861641951598581708652594),(1141,12987070844371908952093),(1142,9150512907648506642489),(1147,1013431426891784399),(1148,1139534414675706009),(1149,139103322218696),(1150,63225878478903),(1151,106115288629401),(1152,1139531116141191322),(1153,3481903),(1154,3578961115065449054246),(1155,4243233054552609906714),(1156,3959685149),(1157,45084674621454),(1158,48383209504794),(1160,579423948543513042915743916065),(1161,343),(1163,120403033522208),(1164,1117015865104736310),(1165,7718264920),(1166,3416445),(1167,9150593972441799458873),(1168,842267148361449518),(1169,213310893555784),(1174,487304290122605574295806762269036482232358),(1175,3416411),(1176,1058466322847948881),(1177,1540294301392265295),(1180,128658296430691),(1182,1013423729370464327),(1183,7261716727097430491967127309467727),(1186,120404644208672),(1187,562985690770702365),(1188,8486340029205837258813),(1190,12886179873),(1192,8634112177563386011744),(1193,1008926173768187931),(1194,13824811034),(1196,216198623187435534),(1198,931007081019835621766788350008),(1200,1085491219013042333),(1203,1040445877024571527),(1207,8634058125027579117706),(1208,623996742093032377855052742828),(1209,157235464757274),(1210,623996742093032377854448730280),(1212,8634062630277010899082),(1214,136902151069856),(1215,8486484158686758821927),(1218,1139534411521564825),(1219,102816753819802),(1220,98967926169768),(1224,1918659564040838266886),(1225,856725237611053849034976133146),(1227,9150639008432972570679),(1228,1085491219952566425),(1229,1121528813467689120),(1230,13651153631026661179442),(1232,8634058125027579355278),(1233,1135026963334570077),(1236,139104932995265),(1237,132505379938511),(1238,13208332681418425950255),(1239,129207784136843),(1240,1058466322848465038),(1243,1139543212648317098),(1250,2040035),(1251,66527366488143),(1253,71032878246906565814698030),(1254,8486430115488344629263),(1257,9335043393282626437235),(1259,3416427),(1260,1824115085355114528),(1261,8633913992795328397358),(1263,1085481323139809415),(1264,76170591596771825752129568),(1265,1139531115805499549),(1268,1085497268072218825),(1270,1013430327178813600),(1271,1085491220020134095),(1272,57181517660198),(1277,111225787599529898595065903),(1280,131954281717937),(1282,767558189237436502995233816586),(1283,136904298930380),(1288,132506251927705),(1289,123709286916303),(1290,12987070831177367224352),(1291,8855491060922825105507),(1292,132506252214305),(1293,132506252378321),(1295,1117016416404635800),(1299,123708950945945),(1300,1288158698593959968),(1301,792726452680319022),(1306,563016481593032760),(1309,563003285842837578),(1310,16174809121),(1313,11806479192865420607517),(1316,1135037413930541228),(1321,9298244509318241820880),(1322,134702725243050),(1326,1540297599927197775),(1330,136902151184556),(1339,9298240006267967471818),(1346,70730646945145091490701512),(1347,130307229155533),(1349,13208413754460270772294),(1359,4612194978516896579613),(1365,8670983144970466771151),(1367,1053962723153895571),(1371,563012083009585200),(1375,1035948324778795213),(1376,157236269940765),(1380,9298244509318241714380),(1382,3099408830539973672970),(1383,1013430876934242385),(1389,132504104444057),(1391,136901748490410),(1395,12953321529),(1409,563012083009781840),(1411,120960977616923),(1417,702645111263797276),(1422,136902151151776),(1429,134702188298408),(1434,120409074057373),(1437,129205166907531),(1441,562985691509030944),(1448,9298244509318174744777),(1449,12766200791903456845850),(1451,562985691509047338),(1453,136902150979737),(1454,1139544862318362829),(1456,188024206442515),(1459,136901614207129),(1461,8486484172435084238994),(1467,842273747645841542),(1468,842273747646120104),(1470,1139540460647653546),(1472,123158188490785),(1473,986403230916870298),(1475,195166803951656),(1481,3408064),(1483,1139547609688015048),(1484,544997684231667760),(1485,1008919579114192929),(1486,131956429406289),(1487,574474002033364376239985836209),(1493,120409073868934),(1495,792357796324581029851909455904),(1496,1504313881341321230),(1497,1008926176184057889),(1498,37783396483986388673036367),(1499,9298244509318241714379),(1506,188024206614616),(1507,911198831170329078187952701488),(1508,9298240005718076661856),(1512,508960090113040416),(1516,1085495068377948360),(1519,1085494517682487497),(1526,508942496047685664),(1528,37783396483989687744757812),(1531,114859759342597481028821024),(1534,123709890822301),(1535,1013428677374443677),(1537,1819489987075645487),(1539,120409073991837),(1545,120411087610010),(1551,224306882355276),(1554,12550750355),(1556,1139531116342124698),(1557,1013428677307007133),(1561,106114953076896),(1565,1053969871657287846),(1566,986402131404865678),(1567,8043645190834743615543),(1570,11437499272096421175334),(1576,8486511180284925698087),(1580,9187577554574280925337),(1584,128108541304966),(1585,126458401448070),(1587,1121528814205796553),(1588,129207784546474),(1589,13824811023),(1592,76170370280882236046180384),(1597,15033958433),(1598,623989789920938291659305222299),(1599,12322934001327489499150),(1600,8855365002462174257199),(1602,927847080649941007),(1608,120410080764051),(1611,1035941176878358592),(1619,1499250),(1620,102815948431406),(1629,1139544862251368620),(1633,1751956884660830218),(1638,123705796304985),(1639,981890282352754721),(1643,128104447197230),(1644,12987016787981905813536),(1645,1080983769819512859),(1647,13577348635934797389872),(1651,1008911879848329249),(1652,139104932954293),(1660,13355929156955920621615),(1663,9298212975317508284491),(1666,136354475475033),(1668,623994323983093688972834766890),(1670,1053965468308422745),(1671,13651108587333000847410),(1673,129205167063086),(1675,1085491219280551951),(1677,8634058125027780444298),(1678,9298280541963685331113),(1681,1013430323420307610),(1684,136902150955161),(1686,1080994218401956011),(1688,8486322025807008301102),(1689,1135030261869674529),(1691,1058466322848104590),(1692,1117015865776078881),(1696,9150666030035837517881),(1698,1135033563760001095),(1700,579425459663898580501503492230),(1701,11142342363015744405542),(1702,96768432914478),(1711,614091105900292572028834799814),(1712,12618581872588350029912),(1714,74962256262181963698995232),(1719,869291496448434329),(1724,139104060448987),(1726,1080977167783157775),(1727,157239759601690),(1734,8486515703133456908449),(1736,990912328102273181),(1739,1540297600732454937),(1742,544971292731113504),(1756,126456051392551),(1762,119860794843279),(1763,15033630753),(1765,9150620988537844391975),(1767,97318255845422),(1775,1008919572671488015),(1776,355810761995763744),(1778,1080990368231456839),(1780,252231818252910618),(1794,113813010571345),(1799,1085496716705767594),(1803,1035951624051876045),(1804,8302021235300837630105),(1809,1135012669683630113),(1810,1085495068646301872),(1811,1013430876934668495),(1812,1121528813467697312),(1815,1013430325232271517),(1821,1121520016233332893),(1824,222654258888719),(1825,8634112156672665083962),(1833,9334966834837874622625),(1834,139104396083376),(1839,7261399777570449922909246547361830),(1847,129205167022126),(1848,96768164479022),(1852,96768433111086),(1853,252231819058216986),(1855,136905037275306),(1858,19194306592),(1862,106114953125934),(1863,102816485367922),(1865,106114885968032),(1868,824256598410469415),(1869,136351656190009),(1870,1013416030574543001),(1872,1035951069798907937),(1875,123158188458017),(1877,12027736552154121953286),(1878,119857237680263),(1880,76169041687463665823301664),(1885,9298240005716868702286),(1887,15089729417609965043752),(1888,139104060399773),(1889,13651108582384392953911),(1890,2039922),(1893,108203104088588605979025455),(1895,69520835506098661749022734),(1900,91277847448039477437923375),(1901,10469777441),(1904,2914837795464966094880),(1905,113809051148334),(1915,1053965470992777249),(1921,9298275991627162722397),(1922,9298239962829606887517),(1923,1134990677303369817),(1925,986402131403825167),(1937,1058470170803527819),(1939,1499200),(1941,9298244509318174343337),(1942,9298244509318174482601),(1959,8855473083357954695207),(1961,10470228001),(1963,105561236906039),(1967,106114751733806),(1968,1040445326731919498),(1975,13356005721448724906026),(1978,1053957225595887754),(1981,856730678146176996341057290266),(1992,111228296568403003400085584),(2000,70730204160208885702017159),(2018,1117015860943790113),(2027,132504104607790),(2028,188023401234511),(2034,1558308699096301594),(2035,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203410e803109a1 0x1782018c0350002 0x10c66d814905e6 0x13144eb88431096) (w 0x13c4154043806a 0x4541e8886d001a 0x1b34018804301f6 0x130435a868308b6)) (q (w 0xbe43118601006a 0xa62021c793000e 0xd4261875b0002 0x172049c22d00eb) (w 0x62407d80390016 0x1b341318093050e 0xbe4300803508b6 0xe60218793000e))) (q (q (w 0xc600080250061 0x1cc0188025038d 0x1e00080070072 0x281406a80cd07b9) (w 0x1ad41e8826902ea 0x52c2e8822d0982 0x16c426289d70b96 0x1d6c26f85b507f2)) (q (w 0x8c2012c22d0986 0x2ecc012814100fe 0x137c11680af1d86 0x3bdc1d987931d4e) (w 0x130c3ad8001000e 0x2a44214007806a 0x1d6c26289d70e62 0x9f410340318986)))) (q (q (q (w 0x10e01a89388073 0x8c202eca171085 0x130c3ad849b0086 0x10e3c9822d000e) (w 0x24243db8a270f9d 0x1e2a039c8fd04fe 0x78a049c17b096a 0x1cbc2dc82790406)) (q (w 0x1a0c0008a2708c6 0x1b3407d84c10d6a 0x1c3d0809308b6 0x1e4c021809385fe) (w 0x454180804e8153 0x13a057c4c10d06 0x3ec08a83d1001a 0x1ad4341845b0d9a))) (q (q (w 0x18043ca82870982 0x13c05c881e809f 0xd4000879505f2 0x10e05480430f26) (w 0x1d2027c3fb11f9 0x10c3c9822d02ca 0x1b3407d80ae8153 0x1804018860108b6)) (q (w 0x1d403980a905f2 0x10c00380350c46 0x1e4c0498793045a 0x8b41e586d680e7) (w 0x180401884c30eb6 0x1e54311879f05f2 0xd4021879300e6 0xd43cf40318002))))) (q (q (q (q (w 0x30fc28488da80eb 0xc9447e84f304ee 0x16c42e486d71a1e 0x130c3ad873109be) (w 0x15a44064093845a 0x20544078805100e 0x24c3ce40a99016 0x2a41438007009e)) (q (w 0x13144eb804300e6 0x1e4c01a80310002 0x416b80108063 0x1e01880070023) (w 0x1e7409080250f4d 0x1c3c987950f3e 0x1e00080350062 0x674344822f11c9))) (q (q (w 0x7846a581c10602 0x142c287865504f2 0x1fc43fe8649029e 0x1fe472188c50ff6) (w 0x116c36682630002 0x1d6c39884c10d46 0x9600380350986 0x238476c858719f1)) (q (w 0x202c407880d043a 0x944425403184c6 0x275c00380250062 0x1a8c2618731098a) (w 0x180400080350982 0xc442584a1109a 0x13144eb8007004a 0x130435184c30e62)))) (q (q (q (w 0x3112021c001006a 0x16dc0a78ed905e6 0x3b044bf404f845a 0x4ec0a6855301a6) (w 0x1eac07d8d4b117e 0x210c18f89490402 0x16dc16982d5009e 0xc4021819b120e)) (q (w 0x98c0008025045a 0x1a8c22d874d0d9a 0x130c39884c10d6a 0x1c01a84c513ae) (w 0xc43f840258c46 0x1cc426086a30002 0xd426289d70986 0x2ac3fe4031800e))) (q (q (w 0x10e003803504c6 0x21040c98281053d 0x1ad422d86cd1096 0x130c3ad84c10ce2) (w 0x188c0188007006a 0x58a039c0250086 0x9402180730336 0xa22012c031000e)) (q (w 0x13e116819b009e 0x8b4027830d1081 0xc40128043009f 0x130435186b5000e) (w 0xa6c3af4007806a 0x17d400088a2804b 0x2541224007800e 0x129c61481030832)))))) (q (q (q (q (q (w 0xbe40038ec48063 0x10e1fd87aa800f 0x1ce0a281f713b5 0x1ad41318db91889) (w 0x7e445340938982 0x1dcc28d4095832a 0x311403986308157 0x130435a80c7006a)) (q (w 0x14c0554073800e 0x1cc4260867109be 0x1d6c11684c513ae 0x1e74029c27d0986) (w 0xbe430086230b06 0xbfc03a8073000e 0x17d417c8ec50f26 0x53c001407385f2))) (q (q (w 0x2034405821d0336 0x130c26289d70e62 0x1e4c04980728007 0x130435a82a880eb) (w 0xb540a689908127 0x16dc06480cd04da 0x1ad404988410e76 0x9e413e822d0982)) (q (w 0xd4000800300ea 0x3b1403987930c46 0xe17c85f505f2 0x225c3ca80530765) (w 0x1c2c180010f26 0x1e7c17c86010c46 0xc0088003006a 0xbe42fa82f91d8a)))) (q (q (q (w 0xc4c5ec8b5c8007 0x14e02988488023 0x7dc0c88d1d1a61 0x23f40298b4316ae) (w 0x1e4c11682ff050e 0xc003858304c6 0x14e17c8601006a 0xbf431882e51259)) (q (w 0x130c398845b0d9a 0x9e413e8e5e80e7 0x200c0a7809500e6 0x1fec3f88e430ff2) (w 0x1a8c00385830002 0xc26187310982 0x13c3ca4073806a 0x18040298073009f))) (q (q (w 0x130435186b505f2 0xcac01a80030002 0x1c0008a3c80e7 0xf7c007405380a6) (w 0x1cc1318e4300d2 0xc2618731000e 0x14c0278053006a 0x426086a30d6a)) (q (w 0x619b80350006 0x2001c9ab0d0d 0x63c882f90bea 0x600085f705f1) (w 0x31ea003cd4912dd 0x3a646a5400f87ee 0x17fc3cd40358f56 0x14e2008636809f))))) (q (q (q (q (w 0x1a608c88f90c55 0x1ec43d989330f6d 0x131c383840480e7 0x24e48c8eb080eb) (w 0x6ea04ac2b50001 0x206c66f82cd03ee 0x8442a9881f1046 0x4737855106ee)) (q (w 0x272c02c82968157 0x39bc1ff855106ba 0x274c16440af8002 0x2bc00282cd08da) (w 0x2ac7378551057a 0x4a2057c00107fe 0x1f3c1e6811f0c5a 0x2bc421880b106a))) (q (q (w 0x301c22d874d0156 0x473783ff057a 0x2be23689d28157 0x23616682c9011a) (w 0x1e5405ac02b0001 0x2041be85c48173 0x39e40dd815d0566 0x12543c381431ebe)) (q (w 0x2e43ca80011cde 0x2f42055cf270156 0x247c14e88ed0c52 0x301c5c0838d1a82) (w 0xbc4737853708ae 0x1bc422d871b0d9a 0xe32063c0010992 0x2e043f388470502)))) (q (q (q (w 0xbc47378c07018e 0x422d86cd0156 0x3b427b830e8157 0x473782bb06ee) (w 0x116c3a682ae818f 0x39e41bb81f70f42 0x84417185510aa6 0x40558e6f07fe)) (q (w 0x31a055c0ab194e 0xddc2d583ff194e 0x2bc16640c78002 0x2be0008c250002) (w 0xffc15e808d0aa1 0x2aa046c0011cde 0x2ac2fb808d1d8a 0x2ae31c8cba811b))) (q (q (w 0x32641a8bc91149 0x51473c81f708f9 0x301c00040cd917a 0x1e7426f80c281a3) (w 0x40708b350442 0x444785811481a7 0x1a4206ac5bf06ba 0x1f3c2aa8493078a)) (q (w 0x1a0c06980d51092 0x2343cd879f0982 0x2743d080010056 0x2f4166402b8706) (w 0x644076c0010222 0x27426086830056 0x34c3cf402b8706 0x2a7c3e740d38322))))))) (q (q (q (q (q (q (w 0x1e9c081c49f1036 0x2e7424941218322 0x34c09088550fa6 0x1e6c04e879f016a) (w 0xae0158383011a 0x19cc1ae80b108ed 0x212466c84df08f6 0x34e22d871b104a)) (q (w 0xb3400041038206 0xac094c0b10243 0x4d2015c383013a 0x10bc6868b670052) (w 0x32a40a18b81122e 0x3a1443140298002 0x3413c826a825b 0x245c60f80c10cd2))) (q (q (w 0x155c2ac8111022a 0x16fc29f87e70f9e 0x130435a86830f2a 0x4b2006c4c90e7e) (w 0x1a0c006813186ba 0x30f2006cb810982 0x343d0413586ba 0x943a081910052)) (q (w 0x50c0b8802b0eca 0x23414d86c319d2 0x360008ca90706 0x20d441b81310b7d) (w 0x1d940128b81001a 0xe0c04684c10d06 0x3600081910056 0x155402c81350a7d)))) (q (q (q (w 0x1a0c06a8849022a 0x96264873f0982 0x1e7c3d081910162 0x20da014c00d011a) (w 0x127c0a040c98192 0xa43d0879f0766 0x644015808d001a 0xa611b8000801b)) (q (w 0x206ac2390001 0x39bc00041319d1e 0x5260b58000826b 0x2071c0e30001) (w 0xb1c00040e181c2 0x37606e80008297 0x206cc0d90001 0xb3c000414d8592))) (q (q (w 0x58e165800082a7 0x20b2c23f0001 0x59c000416b9952 0x5d6120800082cf) (w 0x20bdc23d0001 0x261c00041898352 0x65652a80008327 0x20cbcb3b0001)) (q (w 0x3094000419b89ee 0x6ee39180008353 0x20d5c1ab0001 0x6c400041ad835a) (w 0x71630e80008363 0x20e3cb790001 0x2540d141cf9922 0x6de0db80008347))))) (q (q (q (q (w 0x35a0eac09505d9 0x2eac00040d7812a 0x78e471800083c3 0x20f2c5190001) (w 0x180c00041eb83d6 0x7ce0ff800083df 0x20fccd910001 0x18b400041ff9e46)) (q (w 0x81e31780008407 0x2108c54f0001 0x2df400040818102 0x8261048000843b) (w 0x2106c20d0001 0x8a4000421f9a26 0x8ae11580008453 0x2116caaf0001))) (q (q (w 0xe3400040898112 0x8de24a80008463 0x211ccadf0001 0xa14000423d966a) (w 0x90604a86ca847f 0x2122c5c70001 0x1d4c000424d9ca6 0x98e149800084a3)) (q (w 0x2132c71f0001 0x1e0c00042839c5e 0xa1e3c38000850b 0x2144c2bb0001) (w 0x7c40004293857a 0x7600e800083e3 0x214cc2c50001 0x694000429b9242)))) (q (q (q (w 0xa7616e8000834b 0x214fc6fd0001 0x278c00042a996ee 0xabe04a85e88557) (w 0x2159ca290001 0x151c00042b58fb6 0xbe04a802e8003 0x2ea0bcc09502f1)) (q (w 0x2540b440bb812a 0x5a6046879e812b 0x162409d82790c61 0x163c36f88050fc2) (w 0x11ec21a843119b2 0x50c0b884eb067e 0x155c2ac835d19d2 0x137c45286730aa6))) (q (q (w 0x1e740c8845b0e36 0x1d040b4816b0056 0x25e215dc00d0706 0xc9405e842d07d6) (w 0xaec41a88190222 0x1c1c26086830f42 0x340b3808d098e 0xd7423d81f88577)) (q (w 0x1554455853f19b2 0x116c38d810301a6 0x93a069c4c90e7e 0x11ec117858f01ae) (w 0x3c407081f90186 0x130434181e708ae 0x40e339836706ba 0x2ebc5218bf70071)))))) (q (q (q (q (q (w 0x157408187d31e0a 0x210c42a805d114a 0x34c3f5880f103e 0x32422d87770d9a) (w 0xac04681690576 0x502006c00d0322 0x16fc24f835d0556 0x1e843cf8b810766)) (q (w 0xac0468191001a 0xe60cc8142801b 0x340688b810251 0x9c4320400d8056) (w 0x129c4808c291a5a 0x902015c0e1047a 0x1f5c60f80fb1d7e 0x13044a289171026))) (q (q (w 0x1564077845b0d9a 0x4b41ae853f0aae 0x2d431189010a8a 0x132439f84c10d06) (w 0x34e05e81108193 0xac0c8879f0192 0x1f32064c4c10d06 0x1f94404891f0482)) (q (w 0x3bc06487a081df 0x34260802b016a 0x3a3414840c9811a 0x3840f7828503e6) (w 0x52412b824481df 0x50c7af82910536 0x34c0b3816b050a 0x21347b7885a81f7)))) (q (q (q (w 0x132439f89450207 0x5a60bc8110825b 0x210c42988551a82 0x130434187eb101e) (w 0x247c0b4883e82f3 0x4b43f288351012 0x1cfc26086830206 0x34c61e41698992)) (q (w 0x3b8c0bc816906ba 0x1a0c07d822b0012 0x3404684e70982 0x3b1406481670322) (w 0x251437640c9801a 0x34064879b08ae 0x326094800d1d8a 0x2d44a6802b01a1))) (q (q (w 0x34e0778eda8057 0xecc3d086b10281 0x1e4406980ef9a72 0x234064800d0056) (w 0x35bc3eb402b8f36 0x10a47af8d05086e 0x25e414283eb0286 0x34e3cd816702d6)) (q (w 0x1e6c06980e11db5 0x2343cd811f1226 0x31ec00680c90056 0x1ac43e7400d8192) (w 0x47c1d58d330fae 0x31ec3cd80b501a2 0x360648791001a 0x34015c09d18f5))))) (q (q (q (q (w 0x38c0b1400d8192 0x59c00e829b0552 0x3262d38274813b 0x1ccc41b870f1069) (w 0x20f440c8ca70992 0x1e84046809d0822 0x38c0a9409d801a 0xfc00e82a90012)) (q (w 0x13043418d7e81a7 0x20da094c37101f7 0x20f441a88190e1e 0x1e8426487330822) (w 0x3404e80d3194e 0x3600685f7011a 0xa42046c0e30011 0x3f64411409d9fce))) (q (q (w 0x34e2148437108e 0xc620a9c4c70e0e 0x3b8c4d589df157e 0x1e6c004815302d3) (w 0x9141f582570476 0x139c1c18167001a 0x30a0a9c0b1026a 0x1e6a061c83712a2)) (q (w 0x25e41f5891301a6 0xe0c0a481f3013a 0x4d40b381530296 0x44044153801a) (w 0x9840dd4199923e 0x35340ae80090092 0x5d439e81431cf2 0x54c1c1814d0262)))) (q (q (q (w 0x31ea024c00d034a 0x54e00681318412 0x5d608c851718f5 0x1882024c00d0092) (w 0x80c0a6863904a6 0x54c16d821101c6 0x3b1409a80c71cfe 0xf020a9c049001a)) (q (w 0x5a44d58dcf18c6 0x240406d8c130e96 0x3fc14a40db9352 0x96406180b7026e) (w 0x7c00a81630442 0xed4738823f02de 0x50c1e28b830c32 0x69468e85a10b3e))) (q (q (w 0x5676281210322 0x10e458989470f5d 0x4dc07f84231e0e 0x88412c80c3016e) (w 0x3184010801702c6 0x18842cd83c10636 0x373c4c481930bce 0x540fb8fd71fce)) (q (w 0xc5c609857f00aa 0x64406d8003062a 0x3b140a981a50242 0x2c40068049007e) (w 0x58a001c0490056 0x6ac20a89790122 0xc024800d9d8a 0x12401580b102a6)))))))) (q (q (q (q (q (q (q (w 0x56328879a8007 0xe00185f7009d 0x59c1c081cf0829 0x56c13a40178946) (w 0x164a00fc97512e2 0x3e84161402181aa 0x15541ac40499dc6 0x2de06688291092)) (q (w 0x25bc18d84370845 0x4d4144829d1dc6 0x2d463d40c38f4a 0xc061879a819b) (w 0x1152061c1210706 0x2014403880b0466 0x116c38d84c10d06 0xb7a07fc4c70de6))) (q (q (w 0x3fc0ae84c11d36 0x2d4311829d03e6 0x30c1c180030f42 0x208c119883081ff) (w 0x1bcc07f88531aca 0x116c26386830e36 0x3fe06180030982 0xecc5d986af0e19)) (q (w 0x2d407f879f1736 0x1e6c09a80c30006 0x12414e40c38242 0x3fe14281431ebe) (w 0x4d40b582890006 0x15dc4f087e2826f 0x1e940a9c43718e2 0x30c1c1813702f2)))) (q (q (q (w 0x4d407f41378006 0x4dc3c880ef02d6 0xa2406183830006 0x2132077c1210f36) (w 0x3fe0818823089e 0x30c22d871b0059 0x1e32016c0ef0006 0x1b2081cf5f1ade)) (q (w 0x1b63c88ea114ba 0x5ac14281030285 0xecc5da8b9a826f 0x1b409b81410f42) (w 0xb408f86bf086e 0x116c263876b0e0e 0x30c1c18003026a 0x3422016c12101de))) (q (q (w 0x1e6a061c191026a 0x10dc15b402d805a 0xa24089805912de 0x131c38384c10d06) (w 0xc6c02c89a081df 0x10dc09a8423022e 0x2f43d284c10d06 0x6b208bc02d0006)) (q (w 0x81a09bc207049a 0x4dc10f81419402 0x3bc1ff82930aa2 0x1e9401680bd0006) (w 0x3ec01c40ef822e 0x3ee05e8287027a 0x1e84290864d178d 0x3b8c01183c1078a))))) (q (q (q (q (w 0x6a40fb81490546 0x116c3a6821f029a 0x3bc07d87a50512 0x3e82011c02d022e) (w 0x6a40a482a31dc6 0x3bc01180fb829a 0x8e08b82890006 0x1e82077c91b1765)) (q (w 0x13243a68733016e 0x2d4149879f08b6 0x1e9421b83ff01de 0x3b8c0f1874e816f) (w 0x51428589f081df 0x7c40e283b30e1a 0x33414984dd01de 0x33400180fa819b))) (q (q (w 0x45c3d28023016e 0x8e01680030512 0xb205bc9af0361 0x24fc41640cd8162) (w 0xfd405b80ef902e 0x40c036411787fe 0x4f414387a50286 0x1dac63d811f026a)) (q (w 0x1c1c069811708b6 0x1b62648733098e 0x1ac441483a51035 0x1c4c21186c51a8a) (w 0x207a069c437098e 0x1afc0698843138e 0x31ec05a80bd00da 0xc01180cd0f22)))) (q (q (q (w 0x842011c79b005a 0x17b4416402d8162 0xc6c0fb845107ea 0x1c4b7800b0092) (w 0x5b402c8033086a 0x1304341845b022a 0xce11081628017 0xb426882890015)) (q (w 0x6ac0d8400b9d8a 0x3364e2806d816e 0x137c0b181f50ce5 0x644261875b103a) (w 0x20a2069c1211036 0x40e40b882d0a66 0x34c05989331085 0x44421a84310206))) (q (q (w 0x1c6c3798707067e 0x130422d84c70d06 0x8c762800b019a 0x22aa005c0b10006) (w 0xac00540b39d76 0x2f4019400b8046 0x209c76281111a1e 0x2e005879a8047)) (q (w 0x50c01c8dc51195 0x4d42b58229043a 0x7c46e285a28057 0x123c03e40399fae) (w 0x247443b82fb0432 0x1b3c36882e905ca 0x172c140823101ea 0x1f8c4148833100e)))))) (q (q (q (q (q (w 0x336140800080fb 0x10dc38e40f5902a 0x3d43f741038b96 0xb6c01c807d0206) (w 0xffc2a585510aa6 0x4d43d281a50056 0x824066880680fb 0x6d440a40cd8fc6)) (q (w 0xacc33c871b142a 0x6940158209086e 0x1f40668121017a 0xc00581350f4a) (w 0x18840ca823880fb 0x413b8c3f088e 0x2122000c135100e 0x10d424087111986))) (q (q (w 0x10b423080cb019e 0x41fa8fe5178a 0x19ec33e892f0e06 0x27142a8835d0566) (w 0xb6c01c8791026a 0x3b144e28e7f0aa2 0xac09a8e0f00fa 0x6001800b034a)) (q (w 0x1b6201cc2090331 0x33c24384850682 0x11846b0842d0196 0x19f449787031fca) (w 0xd7415983f50cf6 0xe476289c50aa2 0x441a8827107e 0x2c0d2802b026a)))) (q (q (q (w 0x600581310006 0x614023804d0101 0x26dc2b5822907fe 0xffc036402b826a) (w 0x61410780808073 0x7c4698801b04c6 0xac09a8fd705de 0x31ec016401b8072)) (q (w 0x2c00180010036 0x1c04e81f28003 0xf642688059017a 0x414480030706) (w 0x10bc0b6401b8016 0x6c1d187d51d8a 0x1ce200dc00b0006 0x752015cfd712e2))) (q (q (w 0x1642e582550cde 0x142466b81710432 0x7dc0e1889f12ea 0x1e541408d9d0736) (w 0x116c3b584c10daa 0xac3d281a50f32 0x400d800b034a 0xaa016c7910006)) (q (w 0x400d800b034a 0x11e21b8c708057 0x1240f789a30d65 0x1c6c0238d9d03ee) (w 0xa2401587a508b6 0xb400180010036 0x299439c402b8f22 0xd741fa8a3a805b))))) (q (q (q (q (w 0x11c05083be808f 0x1e643d38857078a 0xac762801b0006 0x6e00581750f36) (w 0x1cda015c79b0bc6 0x177401781770182 0x4540f3832509be 0x1c1c40b88291056)) (q (w 0x1a0c08884c90e66 0x199a023c4c70982 0x18542148c1f03ce 0xfd406580cf01a6) (w 0x1c1c22d871b008e 0x13043418111017a 0x8c41b4047898e 0x18042c18047106a))) (q (q (w 0x130c3ad84c10d06 0x2c001802b1d8a 0x2c0ba80010036 0x89c154814c8003) (w 0x17dc02780008007 0x7b40a140018002 0x50c7468a2a8017 0x8e26584168037)) (q (w 0x134a00dc2850035 0x2032015c4771eea 0x127c41540479122 0x3a32024c8291066) (w 0x60c738404d8542 0x20b2027c89f12ea 0xe0c14e40498092 0x1b4050801a80db)))) (q (q (q (w 0x9a200dc16b0706 0x1ad43c887a51eae 0x48400d80330982 0x1e7c24f879c8037) (w 0x1faa036c7a70f42 0x1fb43f487ef0686 0x20c258863c80fb 0x20e0d4814d01d2)) (q (w 0x6a04ecead000d 0x2d4034401b8162 0x9b4110814c80d3 0x1ad402c81c5028a) (w 0x2f409a84c10d8a 0x25ba060c2110f22 0x992065c42d0636 0x6c1fb80cd8232))) (q (q (w 0x3d4a069c3830002 0x3a670b80e11c32 0x30cc6e781fb0139 0x408c80e90616) (w 0x411b80e901f6 0xa241c180d307ee 0x276060801b0002 0x2122069c1191221)) (q (w 0x3844a640e98ca6 0x1e7408584d481eb 0x3ee08c87971076 0x27400d8001019a) (w 0x1347a940cd8706 0x13607081190616 0x3d4c50f808f0081 0xc24150825f04ba))))))) (q (q (q (q (q (q (w 0x4640b5814b1866 0xa1c746830a811f 0x6c08c8001011e 0x3341c180c109ce) (w 0x6c04e838301f6 0x2c74005401b8002 0xb4036400b82d6 0x6c0c8816b016a)) (q (w 0x6c76281210422 0x2bc149408f8162 0x20609a80810aa2 0x2763a0849b1c4d) (w 0x6443d080250f3d 0x20470b8a07013a 0x1a04076800107fe 0x10a2012c01b098e))) (q (q (w 0x126c036409d885e 0x27401581210322 0x131c383897907d6 0x941ff80810356) (w 0x36c09040258002 0x400d80c702ae 0xac108800c8057 0x36058801b004a)) (q (w 0xa4c1bd80830421 0x409a85510072 0xc5c713402587fe 0x23ec2158b97085e) (w 0x2844b78d1b0636 0x131c38380010036 0xae144800d004a 0xfd41ec80590195)))) (q (q (q (w 0xa2426387070092 0x2060c8812080db 0x34012802b00da 0x58c1058cba8057) (w 0x414c800d004a 0x24cc074884080db 0x204024c0490166 0xac03684c70e0e)) (q (w 0x96058800d004a 0x281c30b86130021 0x149c37781d28023 0x12c447d84a9099e) (w 0x4438087050c7a 0x9404780010036 0x2a1402b8a528023 0x363430b8bb68057))) (q (q (w 0xf7c0158e2913de 0x400d8011001a 0x12ac0f2402b804a 0x110c1088c7d13de) (w 0xac09a855118d2 0xffc000801b07be 0xae0088025001a 0x15e3c880330245)) (q (w 0x72c2f38c5900e5 0x3f9c2cd81870286 0x4840c8804700ae 0x1c1c4eb81a50f22) (w 0x2e4c00d84c1098e 0x34047802b0072 0x15e00080251436 0x1e9c3ce8947005d))))) (q (q (q (q (w 0x16845ff81f7021a 0x134c0238a4918ce 0x69409080570322 0x23c5c989d7125e) (w 0x1d421784c70e0e 0x4401c83d909a2 0x400d800d004a 0x3b1426880bd0056)) (q (w 0x2d6c7a9400d8036 0x23dc03f829301a6 0xa0c4cd84d909aa 0x11347a940118232) (w 0x4608c82830022 0x3d4c21085310265 0xf7c50983db03da 0x135426c83f70a5a))) (q (q (w 0x400d800d0232 0x2e0058120804b 0x1e9c55b82f7092d 0xb5c3d080a90f3e) (w 0x20aa015c4c90e7e 0x18947bd882d1f22 0xac05a800b017a 0x135423d84d9078a)) (q (w 0x1d3426387130232 0xb450c400b88b6 0x9401c800b034a 0x6c00683ff0022) (w 0x24f4211400b8002 0x442178a0700ea 0x400d83ff0016 0x6c762800d0232)))) (q (q (q (w 0x1f1c04f88148017 0x364068805100e 0x6465383ff0005 0xe09a800b0002) (w 0x2c000801903c1 0xffc65340118422 0xc0058011016e 0x740f540038422)) (q (w 0x17dc00540118016 0x6e0f5800a8033 0x329a012c2831299 0x59c00d8005082a) (w 0x48400180110016 0xa42c981648037 0x5ac001800b02c6 0x131c38380488057))) (q (q (w 0x58c1108538805b 0xac65384c30eb6 0x17dc090801b0016 0x1654029401b8016) (w 0x4c254818f0c7a 0x9cc72a84b90496 0x1cf40e382a904de 0x329c15681630052)) (q (w 0x5ac00580010036 0x64c13a401382ce 0x7c0c38fe70286 0x25e420a808b02f6) (w 0x59c0b5800b194e 0x2104145882a803f 0xf142d08553115a 0x13c02c86d70ade)))))) (q (q (q (q (q (w 0x58c11080290e7a 0x6440b58013003e 0x6c65384c30eb6 0x48400180110016) (w 0x329a008c00b0bee 0x2c6bc857d073e 0x4e000816b0006 0x21c00381730191)) (q (w 0xc005801d0536 0x440a5816702d6 0x10bc44a401b8026 0x22b4543884d1082) (w 0x18fa00fc5530afa 0x6c077801f033e 0x64405e84c90e66 0xc65d85c90f42))) (q (q (w 0x4c000801102d6 0x1342009c00b194e 0x4405e80a701ea 0x2534089401b8016) (w 0x1c14d805901b2 0xc00580a7003a 0xb40b38011017a 0x64426386810036)) (q (w 0x2c65380130006 0x29c50c80b0800f 0x2c0088001000e 0x164a009c14d000f) (w 0x1c0a6801b8052 0x400582510006 0xaa2000c00b194e 0x4c008801d051a)))) (q (q (q (w 0x9cc094401f8016 0x4c0088007017a 0x267467f402b8016 0x1b5c08b8fe503d2) (w 0x7c01580f501de 0x1ccc3ad80130442 0x131c26484c30e26 0x4405e800b014e)) (q (w 0x2c65380010006 0x5ec39e80848003 0x1c00080130052 0x600c80110016) (w 0xe3cd823d1db5 0x1c1c21582471161 0xe6c4184007898e 0x2e03e80511582))) (q (q (w 0x20ca008cac1100d 0x2c00882eb1582 0x335c29a400b8f1a 0x3b8c1e0850706a6) (w 0x201a008c1590666 0x20344028815035e 0x6644c8c3a8027 0x35414d833312ce)) (q (w 0xc1c6e78f5f1d1a 0x105c1368277028a 0x58c11084c10d6a 0x6200fc1350002) (w 0xccc7718967027e 0x414d818d02b2 0x11d43f14019826a 0x267423d83eb07ea))))) (q (q (q (q (w 0x1fac3f487ef0a1a 0x7c3bb875b0fda 0x58c110845b0986 0x14e200fc135016a) (w 0x58c0b38221082a 0x7c261875b016a 0x1c47384029826a 0x3540a1815f1ebe)) (q (w 0x5ac00f8029000a 0x1b6c000816302ce 0x4d42c940058002 0x5ac0b1801901aa) (w 0xa646487e4803f 0x73c3d0835d0259 0x25740a98d408057 0xc6c61d85090f4a))) (q (q (w 0x1dac014802b000e 0x644260845b0d6a 0x149461d402b826a 0x1dbc23a402d865a) (w 0x1e445138022805f 0x1a04016802f0016 0x4d426086d5098e 0x57c00f802b0122)) (q (w 0x640b580d50286 0x40b18221000a 0x4d40b580aa8017 0x6609a816b0042) (w 0x6343c88a010245 0x7e0b18221000a 0x4c07f87150f21 0x7c04887a112f2)))) (q (q (q (w 0x132435a873f0032 0x644110800b0982 0x4d4002816302ce 0x6600c81628017) (w 0x1e8407f82810025 0x59c0c8841504d2 0x132439f84c10d6a 0x1c54009401f826a)) (q (w 0x2443d0897901fe 0x132435a873f003e 0x1e4400c800f0982 0x4d40c882210016) (w 0x1b6c002816302ce 0x201a002c1210002 0x7440b1400b818a 0x405a8f2d0286))) (q (q (w 0x3e09a816b000a 0x3b8c28381a10781 0x58a009c1590666 0x50c009829b01aa) (w 0x5ac0028001054e 0x3caa009c13502fe 0x59c20a40199fce 0x1a2c3f0401f826a)) (q (w 0x2c00640218fde 0x31404f400b8f8e 0x1fbc3f087e30f86 0x191c41f400d8fd2) (w 0x194c40240239066 0x26a015c80d100e 0x21ec1f08a1b00aa 0x132c3d385cb0056))))))))) (q (q (q (q (q (q (q (q (w 0xcc2016ca1117fa 0x31438c402f8a3e 0x254a01cc7c7100e 0xb7c73d87250d66) (w 0x1f8a01cc0390502 0xe43d240479172 0xbc47d82d1008e 0x11ec14d855302b2)) (q (w 0x2cac46e80d50c76 0x411180170286 0x5fc0b58191000a 0x884009800f026a) (w 0xa0420b401782c6 0x8c01580210073 0x41c1d0857e8043 0x59c0108bfd005a))) (q (q (w 0xbc12c8221001e 0x7c14d859902b2 0x5fc00c814301aa 0x58c0b58001000a) (w 0x8609a8013002e 0x8400580390019 0x50c06a801f0b32 0x58c11080170032)) (q (w 0x14000800f0026 0x28f2005c13502d6 0x3e08c800d8a2e 0x1609080050016) (w 0x1b6a005c2810eb9 0x1892002c001000a 0x2c400240138912 0x2d40348b80802f)))) (q (q (q (w 0x4640b5817c8033 0x333c0098e22803f 0x36400c878d003e 0x4008829b01c6) (w 0x4609a817f017a 0x464070841d1701 0x10bc18289928027 0x4c38c8125037a)) (q (w 0xa009c0bd016a 0x3844a6814b009a 0x6610d87988007 0x23fc428832f05c1) (w 0xc2c18481871ebe 0x5fc0b580190186 0x1e6200cc1350232 0x135423d879716a6))) (q (q (w 0x174c092842f0186 0xc36280190e32 0x130c38387130026 0x4643c88011098e) (w 0x1405e8001002e 0x3c00b4003826a 0xe00086db0006 0x46411b81b70611)) (q (w 0x3640a08084801f 0x14007894d001e 0x46400680170006 0x17f400086db002e) (w 0x600085f50002 0x9b2001c277084d 0x325c485400583b6 0x1a5c0d1400d990a))))) (q (q (q (q (w 0x9e4133400f8382 0x1e8c1354011844a 0x53c019826c8027 0x1dea00bc4c30cd6) (w 0x661e083c51a2e 0x1e443ce80170001 0x9f40078d4a802f 0x3e1008bed1152)) (q (w 0xc6c1e283bd0ce5 0x22f45458b9903b6 0x7e02c84c90e66 0x86264890303bd) (w 0x5a015c1930611 0x5543d2402d8162 0x1cd409c813a805f 0x67460181dc8067))) (q (q (w 0x46135801104fa 0x390400881d908dd 0x130435a86a300c2 0x463ca80010bea) (w 0x4403c8e9b082d 0x4626885f50f2a 0x1e044cb81d904d5 0x1b3435a85f50022)) (q (w 0xb4000845b0982 0x463c883d9016a 0xe60008c6b07b1 0x10a2023c5f50059) (w 0x39041fc8b611d56 0x1c1c3a680330dca 0x131c22d827d04f2 0x128403087ab17da)))) (q (q (q (w 0x13b400083d900ca 0x11c01c83a3005a 0x2d410b40338172 0x4400080470066) (w 0x38c7b040118f22 0x1c5a019cd371362 0x1e943cc80bf13b2 0x134434080bd1a6e)) (q (w 0x1643d384ed098e 0x4008803907b2 0x12601685f50a6e 0xc0c1e281d70d21) (w 0x116c3a685551606 0x884002853e809b 0x461e816306ba 0x275c26086b500b2))) (q (q (w 0x12144914005898a 0x143428a80eb0cb2 0x1e942c28799045e 0x1342aa80050a72) (w 0x116c3bb806100b6 0x17d405e84c30eb6 0xf6402484d10f3e 0xb400880390f4e)) (q (w 0xd82002c7a10002 0x4ac78180091262 0x1d545e2404d807e 0x365c3e0404f9066) (w 0xca028c83310b6 0xa3c41f4033807e 0x8bc0aa40538eaa 0x1e944a288090052)))))) (q (q (q (q (q (w 0xf6403084c10d6a 0x14e2fa80530002 0x10bc2098b071219 0x1dbc18c831b13de) (w 0xf7c5a885bb0782 0x14e1ec805900a6 0xbe3cc8875005d 0x18402987a70f2a)) (q (w 0x4400285f507b2 0x401680390092 0x1e944a2879a80a7 0x13ec0dc83d880ab) (w 0x1541ef85bb1592 0xe402480110bea 0x1560028001005a 0x1c6c02c831b0031))) (q (q (w 0x17d422d83d9000e 0xd7402287988033 0xf6402c825b0f1a 0x14c02a8019012e) (w 0x4400080050092 0x2ec2002c02d0072 0x143c84011878a 0x1200ccf27000b)) (q (w 0x17f400240458bee 0x1ec03c899c8093 0x13441ec806102aa 0x58a029c4c30eb6) (w 0xfc046803f0552 0x15e1bd81fe80ab 0x64400480890069 0x1e841548001029a)))) (q (q (q (w 0x15c26086a31e4e 0x7a01ac01d07fe 0x20f44a883d90402 0x19641a8839106e) (w 0x6e128801b0419 0x216c42784df003d 0x7c030802e803f 0x6c1ec82010f3a)) (q (w 0xd402a841100ca 0x2fc42a401f8002 0x7c429882d00ba 0x15400c80650036) (w 0x12401a80010822 0x740028039008a 0x216a00cc0050072 0x1bc32d401b8046))) (q (q (w 0x15c00e800106ee 0x1f5c0628fe4803f 0x254c7f240239062 0x8c328805f104e) (w 0x23441ae8009056a 0x7402b80a70002 0x1143d2402387fe 0xbc02987a6805f)) (q (w 0x400f8f270046 0x131c38983ff0032 0x1401c80450092 0x8842c8820c803f) (w 0x213442388311a1e 0x5600a84c30eb6 0x19444a880bf104d 0x5600a801b02a2))))) (q (q (q (q (w 0x8140d48b6b0241 0x27bc0e68ac90962 0x318c712859d0626 0xf7c6af8c610676) (w 0x7c00e8055002a 0x1400080190092 0x35a002c0450072 0xec193870b00ee)) (q (w 0xf3463f88d906ba 0x115c5c0880901e2 0x3840184015817a 0x2d45c08ce70033) (w 0xa0c093401b8232 0x1408c80b50806 0x203c00a8972803b 0x1bcc3408805190a))) (q (q (w 0x3a4c0684015898e 0x8e08c801f847a 0x20f440c80f312e5 0x8c699878d023e) (w 0x1a042fa801b002a 0x1422d8777098e 0x440fc40158002 0x1f1c467849d09b6)) (q (w 0x25cc06f80f30f5e 0x20146428813102a 0x1bcc34081190002 0x1422d8777098e) (w 0x3cc4aa4011803a 0x6e3c687a70f4a 0x13f400e80110046 0x1e4422d8777002a)))) (q (q (q (w 0x462fa8001000a 0x2b3200ac0eb1599 0x33c08784510792 0x25cc21983f501fa) (w 0x204c40785d3100e 0x1c1c3408805190a 0x8e26184c70e26 0x10cc56683c9021d)) (q (w 0x3f4033845101f2 0x216c41283f51236 0x1c1c340883310aa 0x482017c4c70e26) (w 0x2f4018c1631d26 0xc4441140358232 0x8c01a8973102e 0x1e4400884c70d02))) (q (q (w 0x17d400084ed000a 0x2e0400c8ea68023 0x660028119003a 0x247c100829f0315) (w 0x49417887910f42 0x38469184c10d6a 0x17d400081190f1a 0x760028011023a)) (q (w 0x51c01081c103a9 0x9ac10080a3044a 0x247c41c8ddf0052 0xbc43c88623060a) (w 0x1ad436a811d024a 0x33c00a40298982 0x172c219897301fa 0x1c5cd87a11766))))))) (q (q (q (q (q (q (w 0x1c1c34082f11f8a 0xa401784c70e26 0x1e4426181bd085e 0xebc23d8ace802b) (w 0xd0419385cf08c2 0x1e641fa80fd08a2 0x1bcc340811900ce 0x426387130e0e)) (q (w 0xd626181bd085e 0x8940a38bf10c35 0x9ac07582190866 0x183c40b8823082e) (w 0xd44768c81103e 0x10bc014802f002a 0x130c35a876b037a 0xbc400e84c108b6))) (q (q (w 0x143c885f50022 0x392008c00109da 0x38406884150312 0x1e5405a801b045a) (w 0x4422d87770bea 0x371a00dc001000a 0x80a00ec74f1a52 0x105c110820d0392)) (q (w 0x8c185830904ee 0x1e4408c801b0bea 0x6e0088001000a 0x377c07080810041) (w 0x1e8410080251702 0x6c09282f10232 0x186a010c001000a 0x207c40b8ebb01d6)))) (q (q (q (w 0x9ac0a380351902 0x166401782810b96 0x6f400a842f060a 0x6c17880210bea) (w 0x4426084c30d6a 0x13b400287910002 0x5651e80048023 0x7c3a789991ea5)) (q (w 0x560028119002a 0x6e0028a3d0021 0x219c7a9803d1d39 0x2f410940218232) (w 0x2ff446f842f0056 0x1e6412e804108f6 0x258418482150562 0x294010830b1422))) (q (q (w 0x5400d88670bea 0x4600880050232 0x5c05e89550001 0x562fe80118022) (w 0x1c2c2528a770459 0x19c14b835d08ee 0xecc5c08b9b01c2 0x4200dc3ff014e)) (q (w 0x6c14180050b52 0x29c00281190032 0x6600080150022 0x1e7200dc94d0009) (w 0x1e5c00a801903fa 0x440538005147a 0x5663d80048023 0x4400288590035))))) (q (q (q (q (w 0x143200dc0150033 0xcc3cf834301ee 0x1ddc07986c500b2 0x34cc08f845b107a) (w 0x1405a87a10f1a 0x7c00d80110bea 0x8600d80050232 0x27b400f81051ea5)) (q (w 0x6c00881190042 0x39c765401f800a 0x41408d87b70f7e 0x4244f682a50f1a) (w 0x130c35a87310e9e 0x5c04c80e10982 0x2d43c8801f07fe 0x464000801b014e))) (q (q (w 0xf0a00fc011000a 0x1b14233805906ba 0x1892010c4c70e26 0xd243a8878d018a) (w 0x9608c80308047 0xda428a848f07dd 0x22c4418827b0852 0xd747f2882d104e)) (q (w 0x1844b383c3078a 0x1b14004805900b6 0x65c01280bd01b2 0x13c46b87130002) (w 0x29c3c884c70e0e 0x3741244025816a 0xc2c18480310406 0x464003831b004a)))) (q (q (q (w 0x7401180a70022 0x4002801f016a 0x6600c8015802a 0x314228831b0041) (w 0x582010c79907ea 0x10bc0288277146a 0x1e346158a270612 0x131c38385f50042)) (q (w 0x44034801f0232 0x560028019002a 0x20b441386b11061 0x314408040199052) (w 0x121c1b6883510d2 0x86c3bf8341081a 0x6448d83d71fca 0x1c1c00e8007009e))) (q (q (w 0x16c05a84c70e26 0x1e05387910d8a 0x1e6448d8ccd07ad 0x29c00b80bd000e) (w 0x5426387130036 0x1408c8001003e 0x3d4a003c0110746 0x150c5cf40159d3a)) (q (w 0x17d415c8bdf13d2 0xd5c1a58243014e 0x23541ef84d717fa 0x2f400b40198232) (w 0x543cc82130032 0x854217847b00d6 0x90c1ef88d509ae 0x6c0538867014a)))))) (q (q (q (q (q (w 0x1408c8011000e 0x329a003cec5000b 0x1436d4011800a 0x5e04a84c0802b) (w 0x329c00087df1016 0x1eda00cc015000a 0x16c11a401b802e 0xf64268841700c2)) (q (w 0x14000827f1136 0x6e00280010036 0x1400080950f39 0x6c3c8401f8982) (w 0x5400c8005194e 0x4ac62840198c56 0x1c6c026401b9b96 0x2010c0e10cf2))) (q (q (w 0x7a00bc005002e 0x640538791002a 0xc24001814c803f 0x7c3c8811912fa) (w 0xb02001c019014e 0xc240fb819104ee 0x464002830b050e 0x29c00f8791029e)) (q (w 0x106c3ce80010032 0x7c08c80050db6 0x2562001c0030032 0x31446ef88390402) (w 0x27341f440199012 0x21cc4d6401f920a 0x35f46f28843022a 0x341f581a68047)))) (q (q (q (w 0x360008c85100a 0x13940df8279170d 0x12c33b8de11dc2 0x207c7a78023022a) (w 0x4002880f1afa 0xa046e58de08047 0x34100801f11da 0x14dc01180010032)) (q (w 0x363c88007002a 0x240c3668279001d 0x2f433f86791bd2 0x18c056881310a6) (w 0x6629b80010256 0x6c00c891f0c85 0x381417340198002 0x1fac3f380090a16))) (q (q (w 0x1f7c3f287ed1232 0xddc01f819b0032 0x540028001001a 0x840564009800e) (w 0x141bb819b00c6 0x2401c80270f36 0x260028ca7000e 0x1ab4006c0bb0221)) (q (w 0x6600280010cf2 0x1a8433586810019 0x3c00280010d3a 0x256413c80190d9a) (w 0x24c3f1400d920a 0x3441e400f8fca 0x410088471b96 0x1c00a85370942))))) (q (q (q (q (w 0x1e843c880010f2a 0x202a006c005194e 0x6600a87df002e 0x235c13581b318a1) (w 0xec436686d30d5a 0x1e943c8856b0502 0x1c00a80010032 0x1984424400d801a)) (q (w 0x5c42388351052 0x340048015001e 0x2aaa004c011000e 0x2c3d2400d8476) (w 0x4635879d029e 0x284c01b400b8f22 0xddc01f819b001a 0x1400a87950016))) (q (q (w 0x1e32005c0070012 0x1e646dc87a30302 0x402187a0801b 0x32007c0070f2a) (w 0xc000800f1422 0x1400586db000e 0x1465387910012 0x3b3a005cc7b0013)) (q (w 0x1e5c033885d078a 0x41fb85f51c76 0x440058a110232 0x26004894d0006) (w 0x2e00286db0f39 0x53c261866b0025 0x443c880010016 0xa0442340098012)))) (q (q (q (w 0x1e5426082af012a 0x1c00a8001000a 0x31ec008800b8f22 0x136c1c288ce801b) (w 0x15540a383c50c36 0x1e943d3826b13f6 0x20ec42e87a30f3e 0x1d3433587950f42)) (q (w 0x2614003845b0986 0x144a68a110232 0x24000800d0006 0x1e008800b0f22) (w 0x2b6c0014009816a 0x1ac43ce400b800e 0x1f3c04a87c2801b 0x1c05380050002))) (q (q (w 0x1c0538046800b 0x1e9c47587a4801f 0x131c26088d7000a 0x2400780150f36) (w 0x1c053802c800b 0x343d0400f802a 0x1e9c3d280150f36 0x29c0078791003a)) (q (w 0x12004c009000e 0x2c3a780090016 0x2b9c13540058012 0x1e4400a879d029e) (w 0x29c00084c10d6a 0x1c0018005025e 0x0 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h8 h11 h31 h43 h55 h59 h61 h72 h79 h94 h95 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4063,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1191,Z2109,Z3071⟩,⟨(R u65 Z437 65),Z1401,Z2332,Z3465⟩,⟨Z719,(R Z1631 u31 31),(R u123 Z2634 123),Z3718⟩,⟨(R u82 Z998 82),(R Z1901 u97 97),(R Z2805 u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4111,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨(R Z510 u66 66),Z1432,Z2362,Z3542⟩,⟨(R u15 Z783 15),Z1753,Z2680,Z3762⟩,⟨(R Z1046 u17 17),(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4153,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1280,Z2240,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u15 Z620 15),(R (R Z1470 u31 31) u61 61),(R Z2456 u47 47),Z3593⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3809⟩,⟨(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),(R u123 Z2953 123),Z3939⟩⟩,⟨⟨(R u15 Z317 15),(R Z1337 u94 94),(R (R Z2297 u47 47) u61 61),Z3323⟩,⟨Z654,Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3641⟩,⟨Z951,Z1860,Z2768,Z3842⟩,⟨(R (R Z1154 u31 31) u55 55),Z2051,Z2998,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4070,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1210,(R u34 Z2122 34),(R Z3092 u59 59)⟩,⟨(R u65 Z446 65),Z1407,Z2339,Z3491⟩,⟨(R Z723 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2647,Z3724⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2875,Z3886⟩⟩,⟨⟨⟨Z187,Z4127,Z187,Z187⟩,Z1245,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3195⟩,⟨(R (R Z561 u79 79) u107 107),Z1438,Z2367,Z3560⟩,⟨Z815,(R u43 Z1766 43),Z2691,Z3771⟩,⟨Z1057,Z1971,Z2920,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4157,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1288,Z2266,(R u63 Z3267 63)⟩,⟨(R u15 Z630 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2460 u47 47),Z3603⟩,⟨Z924,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3817⟩,⟨(R u82 Z1103 82),Z2014,Z2965,Z3949⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2307,Z3328⟩,⟨(R Z666 u79 79),Z1515,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3665⟩,⟨(R Z964 u81 81),Z1872,(R Z2779 u50 50),Z3854⟩,⟨Z1161,(R Z2063 u72 72),Z3010,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,(R u34 Z2134 34),(R u123 Z3099 123)⟩,⟨(R u65 Z452 65),Z1418,Z2344,Z3498⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3738⟩,⟨Z1023,(R u34 Z1922 34),(R Z2883 u55 55),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4131,Z194,Z194⟩,Z1254,(R u43 Z2224 43),(R Z3200 u61 61)⟩,⟨Z605,Z1444,Z2371,Z3575⟩,⟨(R (R Z824 u72 72) u79 79),Z1782,(R Z2696 u114 114),Z3787⟩,⟨Z1065,(R (R Z1983 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨Z244,Z4162,Z244,Z244⟩,(R u18 Z1299 18),(R Z2272 u107 107),(R u63 Z3271 63)⟩,⟨(R u15 Z634 15),(R (R Z1499 u95 95) u125 125),Z2479,Z3616⟩,⟨Z936,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3829⟩,⟨(R Z1126 u94 94),Z2028,Z2972,Z3956⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u123 Z1376 123),(R (R Z2323 u111 111) u125 125),Z3339⟩,⟨Z671,Z1606,Z2598,Z3684⟩,⟨Z970,Z1880,Z2787,Z3864⟩,⟨(R (R Z1179 u95 95) u119 119),Z2070,(R Z3016 u114 114),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4105,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1231 u72 72),(R u98 Z2152 98),(R u123 Z3106 123)⟩,⟨Z498,Z1425,Z2357,Z3521⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50),Z3756⟩,⟨Z1037,(R u98 Z1938 98),Z2901,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4137,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1267,(R u43 Z2230 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z616,Z1453,Z2380,Z3582⟩,⟨(R u18 Z890 18),(R Z1795 u97 97),Z2719,Z3801⟩,⟨(R Z1072 u81 81),Z1997,(R u123 Z2941 123),Z3935⟩⟩,⟨⟨⟨Z300,Z4166,Z300,Z300⟩,(R u82 Z1322 82),Z2281,Z3317⟩,⟨Z650,Z1504,(R (R Z2486 u111 111) u128 128),Z3632⟩,⟨(R Z941 u17 17),(R u98 Z1840 98),Z2757,Z3835⟩,⟨Z1135,Z2040,(R Z2990 u50 50),Z3960⟩⟩,⟨⟨(R u1 Z423 1),Z1395,(R (R Z2328 u111 111) u125 125),Z3460⟩,⟨Z701,Z1623,(R (R Z2620 u55 55) u59 59),Z3692⟩,⟨(R u18 Z981 18),Z1893,Z2795,Z3874⟩,⟨Z1184,(R u43 Z2080 43),(R u127 (R u123 Z3055 123) 127),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1197,(R (R Z2112 u97 97) u107 107),Z3086⟩,⟨(R u65 Z440 65),Z1403,Z2333,Z3467⟩,⟨(R Z720 u94 94),Z1649,(R u123 Z2635 123),Z3719⟩,⟨(R u82 Z1000 82),(R Z1903 u97 97),Z2859,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1236,(R u98 Z2161 98),Z3177⟩,⟨(R Z511 u66 66),Z1433,Z2363,Z3543⟩,⟨(R u15 Z784 15),(R u43 Z1754 43),Z2681,Z3763⟩,⟨(R Z1048 u17 17),Z1958,(R (R Z2910 u119 119) u128 128),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4154,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1283 u81 81),Z2261,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z621 15),(R (R Z1471 u31 31) u61 61),(R Z2457 u47 47),Z3595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z2732,Z3810⟩,⟨(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R u123 Z2954 123),Z3944⟩⟩,⟨⟨(R u15 Z318 15),Z1341,(R (R Z2299 u47 47) u61 61),Z3324⟩,⟨Z663,Z1512,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3644⟩,⟨Z960,Z1866,Z2769,Z3847⟩,⟨(R (R Z1155 u31 31) u55 55),Z2054,Z3003,Z4040⟩⟩⟩,⟨⟨⟨⟨Z88,Z4073,Z88,Z88⟩,Z1212,(R u34 Z2125 34),(R Z3093 u59 59)⟩,⟨(R u65 Z447 65),Z1411,Z2341,Z3493⟩,⟨(R u15 Z726 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2652,Z3733⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2878,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4128,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1247,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3196⟩,⟨(R (R Z563 u79 79) u107 107),Z1439,Z2368,Z3561⟩,⟨Z816,(R Z1769 u33 33),Z2692,Z3773⟩,⟨Z1058,(R (R Z1979 u47 47) u55 55),Z2922,Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1290 18),Z2267,(R u63 Z3268 63)⟩,⟨(R u15 Z631 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2472,Z3613⟩,⟨Z926,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3823⟩,⟨(R u82 Z1109 82),Z2016,Z2966,Z3951⟩⟩,⟨⟨Z342,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2309,Z3333⟩,⟨(R Z667 u79 79),Z1516,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3670⟩,⟨(R Z965 u81 81),(R Z1874 u33 33),Z2781,Z3858⟩,⟨Z1167,Z2064,(R Z3012 u114 114),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1223,(R u98 Z2145 98),(R u123 Z3100 123)⟩,⟨Z455,Z1420,Z2345,Z3500⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1735 98),Z2656,Z3739⟩,⟨Z1025,(R u98 Z1932 98),(R Z2884 u55 55),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1256 u17 17),(R u43 Z2226 43),(R Z3201 u61 61)⟩,⟨Z612,Z1446,Z2374,Z3578⟩,⟨(R (R Z825 u72 72) u79 79),Z1791,(R Z2697 u114 114),Z3789⟩,⟨Z1069,(R (R Z1984 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4163,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,(R u18 Z1303 18),(R Z2273 u107 107),(R u63 Z3272 63)⟩,⟨Z637,Z1501,(R (R Z2482 u111 111) u128 128),Z3618⟩,⟨Z937,(R u98 Z1837 98),Z2753,Z3830⟩,⟨Z1129,(R Z2033 u8 8),Z2977,Z3957⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u123 Z1382 123),(R Z2324 u111 111),Z3341⟩,⟨Z674,Z1617,(R (R Z2615 u55 55) u59 59),Z3686⟩,⟨(R u18 Z971 18),Z1881,Z2788,Z3866⟩,⟨(R (R Z1180 u95 95) u119 119),Z2074,(R u127 (R u123 Z3045 123) 127),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1232 u72 72),(R u98 Z2154 98),(R u123 Z3107 123)⟩,⟨Z504,Z1426,Z2358,Z3538⟩,⟨(R u15 Z778 15),Z1746,(R Z2673 u50 50),Z3758⟩,⟨Z1038,(R u98 Z1942 98),Z2904,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4138,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,(R u43 Z2231 43),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z617,Z1455,Z2435,Z3586⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1796 u97 97) u107 107),(R (R Z2721 u55 55) u61 61),Z3803⟩,⟨(R Z1074 u81 81),(R (R Z2005 u111 111) u119 119),(R u123 Z2942 123),Z3936⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4167,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1323 82),Z2283,Z3318⟩,⟨Z651,Z1506,(R Z2487 u128 128),Z3633⟩,⟨Z948,Z1850,Z2761,Z3837⟩,⟨Z1141,Z2042,(R Z2991 u50 50),Z4032⟩⟩,⟨⟨(R u1 Z424 1),Z1398,Z2329,Z3462⟩,⟨Z704,(R Z1628 u31 31),(R u123 Z2628 123),Z3703⟩,⟨(R u18 Z983 18),Z1894,Z2799,Z3875⟩,⟨Z1186,Z2083,(R u127 (R u123 Z3057 123) 127),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,(R (R Z2114 u97 97) u107 107),Z3087⟩,⟨(R u65 Z441 65),Z1404,Z2335,Z3488⟩,⟨(R Z721 u94 94),(R (R Z1653 u94 94) u95 95),(R u123 Z2640 123),Z3721⟩,⟨(R u82 Z1007 82),Z1905,Z2870,Z3884⟩⟩,⟨⟨⟨Z139,Z4113,Z139,Z139⟩,Z1239,(R u43 Z2172 43),Z3193⟩,⟨Z546,Z1436,Z2364,Z3546⟩,⟨(R u15 Z787 15),(R u43 Z1763 43),Z2683,Z3764⟩,⟨Z1051,Z1962,(R Z2911 u128 128),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4155,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1285 u81 81),Z2262,(R u63 Z3265 63)⟩,⟨(R u15 Z622 15),(R (R Z1473 u31 31) u61 61),(R Z2458 u47 47),Z3596⟩,⟨Z917,(R u34 Z1810 34),Z2733,Z3813⟩,⟨(R u18 Z1089 18),Z2011,Z2958,Z3945⟩⟩,⟨⟨Z319,Z1343,(R (R Z2300 u47 47) u61 61),Z3325⟩,⟨Z664,Z1513,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3649⟩,⟨Z961,Z1867,(R Z2776 u50 50),Z3848⟩,⟨Z1156,(R Z2059 u72 72),Z3004,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1213,(R u34 Z2128 34),(R Z3094 u59 59)⟩,⟨(R u65 Z449 65),Z1412,Z2342,Z3495⟩,⟨(R (R u15 (R Z745 u11 11) 15) u31 31),(R (R Z1657 u95 95) u128 128),Z2653,Z3735⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R Z2880 u55 55),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4129,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1248,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),(R Z3198 u61 61)⟩,⟨(R (R Z564 u79 79) u107 107),Z1440,Z2369,Z3572⟩,⟨Z819,Z1778,(R Z2694 u114 114),Z3774⟩,⟨Z1063,(R Z1980 u47 47),Z2932,Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),Z2268,(R u63 Z3269 63)⟩,⟨(R u15 Z632 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2474,Z3614⟩,⟨Z934,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3826⟩,⟨(R u82 Z1115 82),Z2019,Z2969,Z3952⟩⟩,⟨⟨Z345,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2311,Z3335⟩,⟨(R Z668 u79 79),Z1525,Z2594,Z3680⟩,⟨(R Z966 u81 81),(R Z1875 u33 33),Z2782,Z3860⟩,⟨(R Z1176 u95 95),(R u43 Z2065 43),(R Z3013 u114 114),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1226,(R u98 Z2148 98),(R u123 Z3101 123)⟩,⟨Z486,Z1421,Z2354,Z3505⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R u98 Z1736 98),Z2664,Z3741⟩,⟨Z1027,(R u98 Z1936 98),Z2897,(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4135,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1260 u17 17),(R u43 Z2228 43),(R Z3202 u61 61)⟩,⟨Z613,Z1447,Z2375,Z3579⟩,⟨(R (R Z827 u72 72) u79 79),(R (R Z1793 u97 97) u107 107),(R Z2699 u114 114),Z3799⟩,⟨(R Z1070 u81 81),Z1988,(R (R Z2938 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4164,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u18 Z1306 18),(R Z2274 u107 107),(R u63 Z3273 63)⟩,⟨Z638,Z1502,(R (R Z2484 u111 111) u128 128),Z3619⟩,⟨(R Z938 u17 17),(R u98 Z1838 98),Z2755,Z3831⟩,⟨Z1130,(R Z2034 u8 8),Z2978,Z3958⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3385⟩,⟨Z675,Z1618,(R (R Z2616 u55 55) u59 59),Z3688⟩,⟨(R u18 Z972 18),Z1886,Z2793,Z3868⟩,⟨(R (R Z1181 u95 95) u119 119),(R u43 Z2076 43),(R u127 (R u123 Z3049 123) 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4109,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1233 u72 72),(R u98 Z2157 98),Z3111⟩,⟨(R Z507 u66 66),Z1427,Z2359,Z3539⟩,⟨(R u15 Z780 15),(R u43 Z1751 43),Z2678,Z3759⟩,⟨Z1039,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4139,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,(R u43 Z2233 43),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z618,Z1464,Z2448,Z3589⟩,⟨(R u82 Z906 82),Z1799,(R (R Z2722 u55 55) u61 61),Z3805⟩,⟨Z1076,(R Z2006 u111 111),Z2947,Z3937⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1328 82),Z2285,Z3319⟩,⟨Z652,Z1507,Z2488,Z3635⟩,⟨Z949,Z1852,Z2762,Z3839⟩,⟨(R (R Z1151 u31 31) u55 55),Z2043,Z2992,Z4034⟩⟩,⟨⟨(R u1 Z426 1),Z1399,Z2330,Z3463⟩,⟨Z712,(R Z1629 u31 31),(R u123 Z2629 123),Z3706⟩,⟨(R u18 Z985 18),Z1898,(R Z2802 u114 114),Z3880⟩,⟨Z1187,(R Z2089 u33 33),(R u127 (R u123 Z3062 123) 127),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4069,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1205 u8 8),(R u34 Z2119 34),Z3091⟩,⟨(R u65 Z443 65),Z1406,Z2337,Z3489⟩,⟨(R Z722 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2643 u119 119),Z3722⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z2872,Z3885⟩⟩,⟨⟨⟨Z176,Z4124,Z176,Z176⟩,Z1242,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3194⟩,⟨(R (R Z560 u79 79) u107 107),Z1437,Z2365,Z3559⟩,⟨Z789,(R u43 Z1764 43),Z2690,Z3765⟩,⟨Z1053,Z1965,Z2912,(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1286 u81 81),Z2265,(R u63 Z3266 63)⟩,⟨Z628,Z1490,(R Z2459 u47 47),Z3602⟩,⟨Z922,(R u34 Z1811 34),Z2736,Z3816⟩,⟨(R u18 Z1094 18),Z2013,(R Z2963 u125 125),Z3946⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1363 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3327⟩,⟨(R Z665 u79 79),Z1514,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3661⟩,⟨Z962,Z1868,(R Z2778 u50 50),Z3849⟩,⟨Z1158,(R Z2060 u72 72),Z3007,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1215,(R u34 Z2131 34),(R Z3096 u59 59)⟩,⟨(R u65 Z450 65),Z1413,Z2343,Z3496⟩,⟨(R (R u15 (R Z746 u11 11) 15) u47 47),(R u34 Z1719 34),Z2654,Z3737⟩,⟨Z1021,(R u34 Z1917 34),(R Z2881 u55 55),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4130,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1251,Z2223,(R Z3199 u61 61)⟩,⟨Z565,Z1441,Z2370,Z3574⟩,⟨Z822,Z1779,(R Z2695 u114 114),Z3786⟩,⟨Z1064,(R (R Z1982 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),Z2269,(R u63 Z3270 63)⟩,⟨(R u15 Z633 15),(R (R Z1498 u94 94) u125 125),Z2476,Z3615⟩,⟨Z935,(R u98 Z1829 98),(R Z2751 u125 125),Z3828⟩,⟨(R u82 Z1121 82),Z2025,Z2971,Z3955⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u123 Z1371 123),Z2320,Z3337⟩,⟨(R Z670 u79 79),Z1526,Z2597,Z3683⟩,⟨(R Z967 u81 81),(R Z1877 u33 33),Z2783,Z3861⟩,⟨(R (R Z1177 u95 95) u119 119),(R u43 Z2067 43),(R Z3015 u114 114),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1229 u72 72),(R u98 Z2151 98),(R u123 Z3105 123)⟩,⟨Z497,Z1423,Z2356,Z3517⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u98 Z1739 98),Z2665,Z3745⟩,⟨Z1032,(R u98 Z1937 98),Z2898,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1262,(R u43 Z2229 43),Z3220⟩,⟨Z615,Z1452,Z2377,Z3581⟩,⟨(R (R Z828 u72 72) u79 79),(R (R Z1794 u97 97) u107 107),Z2700,Z3800⟩,⟨(R Z1071 u81 81),Z1991,(R u123 Z2940 123),Z3934⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4165,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R u82 Z1316 82),Z2276,(R u63 Z3274 63)⟩,⟨Z643,Z1503,(R (R Z2485 u111 111) u128 128),Z3620⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),Z2756,Z3832⟩,⟨Z1132,Z2039,(R Z2989 u50 50),Z3959⟩⟩,⟨⟨Z406,Z1394,(R (R Z2326 u111 111) u125 125),Z3445⟩,⟨Z687,Z1620,(R (R Z2619 u55 55) u59 59),Z3691⟩,⟨(R u18 Z974 18),Z1892,Z2794,Z3873⟩,⟨Z1182,(R u43 Z2077 43),(R u127 (R u123 Z3051 123) 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4110,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1234 u72 72),(R u98 Z2158 98),Z3112⟩,⟨(R Z509 u66 66),Z1428,Z2361,Z3540⟩,⟨(R u15 Z781 15),Z1752,Z2679,Z3760⟩,⟨Z1043,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1274,Z2235,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z619 15),(R (R Z1469 u31 31) u61 61),Z2450,Z3591⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3806⟩,⟨(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z2948,Z3938⟩⟩,⟨⟨Z316,(R u82 Z1329 82),Z2294,Z3321⟩,⟨Z653,Z1509,Z2499,Z3639⟩,⟨Z950,Z1854,Z2767,Z3840⟩,⟨(R (R Z1153 u31 31) u55 55),Z2045,Z2997,Z4035⟩⟩,⟨⟨(R u65 Z434 65),Z1400,Z2331,Z3464⟩,⟨(R Z718 u94 94),(R Z1630 u31 31),Z2630,Z3716⟩,⟨(R u82 Z997 82),(R Z1900 u97 97),(R Z2804 u114 114),Z3881⟩,⟨Z1189,Z2096,(R u123 (R Z3068 u107 107) 123),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
