import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1712209) (lf 1138823) (lf 1138823)) (node (lf 12550627475) (lf 129758144512202) (lf 12550627475) (lf 12550627475)) (node (lf 97318524510351) (lf 4722911483302723125304) (lf 97318524510351) (lf 97318524510351)) (node (lf 102816283967642) (lf 131953073193006) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13624369291) (lf 64877092290582) (lf 13624369291) (lf 13624369291)) (node (lf 35736342732825) (lf 7584211051) (lf 35736342732825) (lf 35736342732825)) (node (lf 16174817457) (lf 1007675) (lf 16174817457) (lf 16174817457)) (node (lf 4362592303) (lf 136351925076026) (lf 4362592303) (lf 4362592303))) (node (node (lf 88520417992845) (lf 139103053652125) (lf 88520417992845) (lf 88520417992845)) (node (lf 127005338427527) (lf 132506990543024) (lf 127005338427527) (lf 127005338427527)) (node (lf 4353710855362368028694) (lf 1007679) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 178126521466952) (lf 131957099724906) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12282175639) (lf 127558852821158) (lf 12282175639) (lf 12282175639)) (node (lf 1450155) (lf 139104933028053) (lf 1450155) (lf 1450155)) (node (lf 136902151184567) (lf 105563317338136) (lf 136902151184567) (lf 136902151184567)) (lf 15638012041))) (node (node (node (lf 11208302727) (lf 114912656949392) (lf 11208302727) (lf 11208302727)) (node (lf 8117288054694580748428) (lf 1941613) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96768768655502) (lf 136905574121656) (lf 96768768655502) (lf 96768768655502)) (node (lf 68723839311901) (lf 126456051843126) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 9731940491) (lf 5973286937) (lf 9731940491) (lf 9731940491)) (node (lf 10805813393) (lf 7449960551) (lf 10805813393) (lf 10805813393)) (node (lf 63225878470707) (lf 139104664527069) (lf 63225878470707) (lf 63225878470707)) (node (lf 4722659250934311747632) (lf 133053792796736) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 12013723795) (lf 63229100089443) (lf 12013723795) (lf 12013723795)) (node (lf 126456052375686) (lf 4501537042520552914994) (lf 126456052375686) (lf 126456052375686)) (node (lf 100617327796375) (lf 8658067577) (lf 100617327796375) (lf 100617327796375)) (node (lf 14228750536) (lf 138554706460786) (lf 14228750536) (lf 14228750536))) (node (node (lf 1253401) (lf 66528037642343) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 138555110105300) (lf 1548465) (lf 1548465)) (node (lf 136352328261814) (lf 136349643374616) (lf 136352328261814) (lf 136352328261814)) (lf 13691871370))) (node (node (node (lf 11208417415) (lf 14832804051) (lf 11208417415) (lf 11208417415)) (node (lf 10805764239) (lf 16175177963) (lf 10805764239) (lf 10805764239)) (node (lf 62126769446959) (lf 8389615723) (lf 62126769446959) (lf 62126769446959)) (node (lf 16980091067) (lf 136351656640566) (lf 16980091067) (lf 16980091067))) (node (node (lf 1171471) (lf 136354006204616) (lf 1171471) (lf 1171471)) (node (lf 12953329809) (lf 7449927727) (lf 12953329809) (lf 12953329809)) (node (lf 133603213598867) (lf 139104597409980) (lf 133603213598867) (lf 133603213598867)) (node (lf 4722659249834531618848) (lf 1982578) (lf 4722659249834531618848) (lf 4722659249834531618848))) (node (node (lf 7748434236364146507923) (lf 16242262243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452171) (lf 134156727894194) (lf 11745452171) (lf 11745452171)) (node (lf 100617260679318) (lf 8658034753) (lf 100617260679318) (lf 100617260679318)) (lf 14027399367)) (node (node (lf 6789122479188201341064) (lf 131957033582792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1941693) (lf 8121147447) (lf 1941693) (lf 1941693)) (node (lf 4501284810151336230954) (lf 126454307012636) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 15906480331))) (node (node (node (lf 10403045515) (lf 14564368533) (lf 10403045515) (lf 10403045515)) (node (lf 1269903) (lf 16980517101) (lf 1269903) (lf 1269903)) (node (lf 16174686383) (lf 1007731) (lf 16174686383) (lf 16174686383)) (node (lf 139101174472861) (lf 126456320278586) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 96216999387271) (lf 67076383916058) (lf 96216999387271) (lf 96216999387271)) (node (lf 1368103) (lf 4722875450107657584688) (lf 1368103) (lf 1368103)) (node (lf 133053390676114) (lf 1056887) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115490054320) (lf 131956831289446) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 3691192343) (lf 4353927054535982366758) (lf 3691192343) (lf 3691192343)) (node (lf 102816082649227) (lf 68727597867123) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524279136281) (lf 3318163) (lf 66524279136281) (lf 66524279136281)) (lf 15638077641)) (node (node (lf 3959660571) (lf 4501501009324950700074) (lf 3959660571) (lf 3959660571)) (node (lf 4058562945784431853606) (lf 974951) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 102816351084699) (lf 100067235512366) (lf 102816351084699) (lf 102816351084699)) (lf 14832738445)))) (node (node (node (node (lf 1204359) (lf 7583965201) (lf 1204359) (lf 1204359)) (node (lf 12550627467) (lf 129758144512170) (lf 12550627467) (lf 12550627467)) (node (lf 96218744414351) (lf 136905641238713) (lf 96218744414351) (lf 96218744414351)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349))) (node (node (lf 13624500363) (lf 64877092192278) (lf 13624500363) (lf 13624500363)) (node (lf 35736342732817) (lf 7584211047) (lf 35736342732817) (lf 35736342732817)) (node (lf 16174686353) (lf 2072701) (lf 16174686353) (lf 16174686353)) (node (lf 4228341815) (lf 138550948364346) (lf 4228341815) (lf 4228341815))) (node (node (lf 6493974569610265067656) (lf 138553297895628) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 127005875298439) (lf 132506722107568) (lf 127005875298439) (lf 127005875298439)) (node (lf 4353710854812276670486) (lf 974911) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 1679561) (lf 133056611369066) (lf 1679561) (lf 1679561))) (node (node (lf 100615582834823) (lf 127558852591782) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 138555110105330) (lf 1548459) (lf 1548459)) (node (lf 136901614297241) (lf 1245208) (lf 136901614297241) (lf 136901614297241)) (lf 1663051))) (node (node (node (lf 10134610055) (lf 942163) (lf 10134610055) (lf 10134610055)) (node (lf 8117414155484147122316) (lf 68727060930667) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96218677297294) (lf 136905573990584) (lf 96218677297294) (lf 96218677297294)) (node (lf 12953559227) (lf 128655075131446) (lf 12953559227) (lf 12953559227))) (node (node (lf 10537246859) (lf 8120901657) (lf 10537246859) (lf 10537246859)) (node (lf 12953329821) (lf 909419) (lf 12953329821) (lf 12953329821)) (node (lf 102816619585683) (lf 139104664527037) (lf 102816619585683) (lf 102816619585683)) (node (lf 4722659250934311747616) (lf 1884262) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 12013756563) (lf 133606435250403) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 4501537041969656250418) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 8658067569) (lf 101167352135846) (lf 101167352135846)) (lf 1630279)) (node (node (lf 48932092911641) (lf 136905372803303) (lf 48932092911641) (lf 48932092911641)) (node (lf 1450125) (lf 8121147507) (lf 1450125) (lf 1450125)) (node (lf 136351858475160) (lf 100066027552796) (lf 136351858475160) (lf 136351858475160)) (lf 1679437))) (node (node (node (lf 13356032135) (lf 16443416787) (lf 13356032135) (lf 13356032135)) (node (lf 1319063) (lf 16980484331) (lf 1319063) (lf 1319063)) (node (lf 62125695688721) (lf 1024123) (lf 62125695688721) (lf 62125695688721)) (node (lf 139100906021021) (lf 138550679928886) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 3154255887) (lf 119311240331416) (lf 3154255887) (lf 3154255887)) (node (lf 106113677893785) (lf 909359) (lf 106113677893785) (lf 106113677893785)) (node (lf 102266796662930) (lf 139104597278908) (lf 102266796662930) (lf 102266796662930)) (node (lf 106115557171377) (lf 2031736) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 86321931657363) (lf 1892455) (lf 86321931657363) (lf 86321931657363)) (node (lf 15772016811) (lf 134156727763122) (lf 15772016811) (lf 15772016811)) (node (lf 1515577) (lf 8657969217) (lf 1515577) (lf 1515577)) (lf 14564270279)) (node (node (lf 7969822190145161576596) (lf 136355080093896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1941645) (lf 7986896999) (lf 1941645) (lf 1941645)) (node (lf 4501284810151336230938) (lf 128653330300956) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 14832771277))) (node (node (node (lf 11476787339) (lf 16443482325) (lf 11476787339) (lf 11476787339)) (node (lf 1237135) (lf 16175177933) (lf 1237135) (lf 1237135)) (node (lf 132504104607919) (lf 8255332411) (lf 132504104607919) (lf 132504104607919)) (node (lf 16980091037) (lf 128655343566906) (lf 16980091037) (lf 16980091037))) (node (node (lf 11745239183) (lf 1810525) (lf 11745239183) (lf 11745239183)) (node (lf 56628540203047) (lf 132506789224625) (lf 56628540203047) (lf 56628540203047)) (node (lf 1499191) (lf 1056879) (lf 1499191) (lf 1499191)) (node (lf 106115490054304) (lf 133056342933606) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 10268893331) (lf 4353927053985891008550) (lf 10268893331) (lf 10268893331)) (node (lf 129205167055019) (lf 139104933028083) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953542169) (lf 1179664) (lf 35737953542169) (lf 35737953542169)) (lf 14027399305)) (node (node (lf 10537361555) (lf 4501501008774590709802) (lf 10537361555) (lf 10537361555)) (node (lf 4058562945784431853582) (lf 7986798647) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 103366643826858) (lf 102266258800686) (lf 103366643826858) (lf 103366643826858)) (lf 60478508843078)))) (node (node (node (node (lf 1204363) (lf 132505178579089) (lf 1204363) (lf 1204363)) (node (lf 121506840682637) (lf 129758144315562) (lf 121506840682637) (lf 121506840682637)) (node (lf 96768768688294) (lf 136904835801273) (lf 96768768688294) (lf 96768768688294)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7453250302387237781643) (lf 1777753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35736342700049) (lf 925807) (lf 35736342700049) (lf 35736342700049)) (node (lf 132504104607889) (lf 4722929499901061201980) (lf 132504104607889) (lf 132504104607889)) (node (lf 4228341807) (lf 1572928) (lf 4228341807) (lf 4228341807))) (node (node (lf 7674638256168252850316) (lf 121510263619740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100067236438150) (lf 1990771) (lf 100067236438150) (lf 100067236438150)) (node (lf 101717107957927) (lf 909375) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 138554169589866) (lf 1745097) (lf 1745097))) (node (node (lf 12282159251) (lf 127008761233574) (lf 12282159251) (lf 12282159251)) (node (lf 1400973) (lf 136355885498580) (lf 1400973) (lf 1400973)) (node (lf 136902151184537) (lf 128653061865496) (lf 136902151184537) (lf 136902151184537)) (lf 876619))) (node (node (node (lf 11208351879) (lf 14228807826) (lf 11208351879) (lf 11208351879)) (node (lf 8117414157133615890572) (lf 139104396091627) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450033) (lf 136904768684216) (lf 1450033) (lf 1450033)) (node (lf 139101174472891) (lf 131953610063926) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10537279629) (lf 136903762026649) (lf 10537279629) (lf 10537279629)) (node (lf 10805780625) (lf 7449960495) (lf 10805780625) (lf 10805780625)) (node (lf 133603213631667) (lf 139104664395965) (lf 133603213631667) (lf 133603213631667)) (node (lf 4722659250934311682080) (lf 1917034) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 14161240211) (lf 15705358563) (lf 14161240211) (lf 14161240211)) (node (lf 58827831894059) (lf 134706483716275) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 8658067521) (lf 101167352135830) (lf 101167352135830)) (lf 843847)) (node (node (lf 101715094462613) (lf 136904835915977) (lf 101715094462613) (lf 101715094462613)) (node (lf 1941681) (lf 8121147495) (lf 1941681) (lf 1941681)) (node (lf 136352328261784) (lf 102265050841116) (lf 136352328261784) (lf 136352328261784)) (lf 14027432139))) (node (node (node (lf 109960827576454) (lf 14832836821) (lf 109960827576454) (lf 109960827576454)) (node (lf 1319055) (lf 15906726093) (lf 1319055) (lf 1319055)) (node (lf 12953460911) (lf 8389615675) (lf 12953460911) (lf 12953460911)) (node (lf 12953559197) (lf 105565599039546) (lf 12953559197) (lf 12953559197))) (node (node (lf 9731956875) (lf 67076383981642) (lf 9731956875) (lf 9731956875)) (node (lf 864779649611399312) (lf 4722875450107926216752) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 133053390700723) (lf 139104060407996) (lf 133053390700723) (lf 133053390700723)) (node (lf 106115557171361) (lf 2064508) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 116558434312338) (lf 4353927054535982596166) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550758539) (lf 133605831098546) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558553) (lf 3309861) (lf 35737953558553) (lf 35737953558553)) (lf 15638012103)) (node (node (lf 7969822190145161576584) (lf 136355549880520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1062952877965000844) (lf 974963) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 4501284809600976371738) (lf 131951865233436) (lf 4501284809600976371738) (lf 4501284809600976371738)) (lf 15906513101))) (node (node (node (lf 13624270987) (lf 16443416725) (lf 13624270987) (lf 13624270987)) (node (lf 87971266216078) (lf 16980484301) (lf 87971266216078) (lf 87971266216078)) (node (lf 132503030849681) (lf 1007723) (lf 132503030849681) (lf 132503030849681)) (node (lf 4362592315) (lf 131953878499386) (lf 4362592315) (lf 4362592315))) (node (node (lf 11745222795) (lf 8389369885) (lf 11745222795) (lf 11745222795)) (node (lf 100617059360903) (lf 132506990739664) (lf 100617059360903) (lf 100617059360903)) (node (lf 4353710855362368127014) (lf 1056831) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 106115489988768) (lf 136354877866086) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 100615582834835) (lf 128108608643239) (lf 100615582834835) (lf 100615582834835)) (node (lf 129204361715851) (lf 136905641320661) (lf 129204361715851) (lf 129204361715851)) (node (lf 35737953443865) (lf 126453501706256) (lf 35737953443865) (lf 35737953443865)) (lf 15638143177)) (node (node (lf 10537361547) (lf 130307900334283) (lf 10537361547) (lf 10537361547)) (node (lf 4058562945784431820814) (lf 974903) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 103366643826842) (lf 105564793733166) (lf 103366643826842) (lf 103366643826842)) (lf 60478508843022)))) (node (node (node (node (lf 9799024774) (lf 132505178546321) (lf 9799024774) (lf 9799024774)) (node (lf 6936696433977169445004) (lf 129207784521898) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96768768688270) (lf 136905574121688) (lf 96768768688270) (lf 96768768688270)) (node (lf 68723839311931) (lf 1490998) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 86321394720907) (lf 5973385241) (lf 86321394720907) (lf 86321394720907)) (node (lf 10805813401) (lf 7584210991) (lf 10805813401) (lf 10805813401)) (node (lf 1466419) (lf 4722929499900524331068) (lf 1466419) (lf 1466419)) (node (lf 4228309039) (lf 131954281152576) (lf 4228309039) (lf 4228309039))) (node (node (lf 12013707411) (lf 1859683) (lf 12013707411) (lf 12013707411)) (node (lf 126455515504774) (lf 4501537042520553046098) (lf 126455515504774) (lf 126455515504774)) (node (lf 101717107957911) (lf 576527830432464958) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745101) (lf 136355683172466) (lf 1745101) (lf 1745101))) (node (node (lf 12282159239) (lf 1908841) (lf 12282159239) (lf 12282159239)) (node (lf 1941675) (lf 138554908754132) (lf 1941675) (lf 1941675)) (node (lf 105565532897432) (lf 131951596797976) (lf 105565532897432) (lf 105565532897432)) (lf 15705145547))) (node (node (node (lf 13355835527) (lf 14564368595) (lf 13355835527) (lf 13355835527)) (node (lf 1319067) (lf 132507057873101) (lf 1319067) (lf 1319067)) (node (lf 35737416622097) (lf 8389615731) (lf 35737416622097) (lf 35737416622097)) (node (lf 12685107357) (lf 133053121708086) (lf 12685107357) (lf 12685107357))) (node (node (lf 918820095555379338) (lf 136903761928345) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12953329817) (lf 909415) (lf 12953329817) (lf 12953329817)) (node (lf 133602945163411) (lf 139104597410012) (lf 133602945163411) (lf 133602945163411)) (node (lf 4722659250934043246624) (lf 1966192) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 14161436819) (lf 16242229475) (lf 14161436819) (lf 14161436819)) (node (lf 12550791339) (lf 134156727894226) (lf 12550791339) (lf 12550791339)) (node (lf 101167352037526) (lf 8658034801) (lf 101167352037526) (lf 101167352037526)) (lf 13423403142)) (node (node (lf 101715094462601) (lf 136905372803273) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548429) (lf 991351) (lf 1548429) (lf 1548429)) (node (lf 1531963) (lf 1277980) (lf 1531963) (lf 1531963)) (lf 14832738507))) (node (node (node (lf 109961364447366) (lf 16443449557) (lf 109961364447366) (lf 109961364447366)) (node (lf 1269911) (lf 139104396091597) (lf 1269911) (lf 1269911)) (node (lf 11879702673) (lf 8255332459) (lf 11879702673) (lf 11879702673)) (node (lf 16980123837) (lf 1523770) (lf 16980123837) (lf 16980123837))) (node (node (lf 96216999387275) (lf 67076383981594) (lf 96216999387275) (lf 96216999387275)) (node (lf 19596214312) (lf 4722875450107926020144) (lf 19596214312) (lf 19596214312)) (node (lf 133053122240658) (lf 1056891) (lf 133053122240658) (lf 133053122240658)) (node (lf 106115288670369) (lf 128658296356966) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 116558702747794) (lf 4353927054535982596134) (lf 116558702747794) (lf 116558702747794)) (node (lf 15772115115) (lf 2007157) (lf 15772115115) (lf 15772115115)) (node (lf 66524816023607) (lf 3293509) (lf 66524816023607) (lf 66524816023607)) (lf 14564335817)) (node (node (lf 1269787) (lf 4501501009324950700106) (lf 1269787) (lf 1269787)) (node (lf 1433647) (lf 7986896951) (lf 1433647) (lf 1433647)) (node (lf 103916399583387) (lf 138548935098396) (lf 103916399583387) (lf 103916399583387)) (lf 15906611405))) (node (node (node (lf 11476885643) (lf 64877092290630) (lf 11476885643) (lf 11476885643)) (node (lf 1318945) (lf 1135039063399416012) (lf 1318945) (lf 1318945)) (node (lf 12953460881) (lf 8255266875) (lf 12953460881) (lf 12953460881)) (node (lf 4362592311) (lf 133053390143546) (lf 4362592311) (lf 4362592311))) (node (node (lf 11745222791) (lf 139103053717661) (lf 11745222791) (lf 11745222791)) (node (lf 127005875364007) (lf 132506990739632) (lf 127005875364007) (lf 127005875364007)) (node (lf 4353710855362368126998) (lf 1007735) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 106115221553312) (lf 138553901154406) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 10268893319) (lf 127558852821190) (lf 10268893319) (lf 10268893319)) (node (lf 129205167022219) (lf 139104664576213) (lf 129205167022219) (lf 129205167022219)) (node (lf 106115288719513) (lf 136349106503696) (lf 106115288719513) (lf 106115288719513)) (lf 14564270217)) (node (node (lf 12550643867) (lf 129207851638955) (lf 12550643867) (lf 12550643867)) (node (lf 4058562945234340462606) (lf 4722911483303528431672) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 103366643761306) (lf 1425454) (lf 103366643761306) (lf 103366643761306)) (lf 60478508810254)))))
set_option maxRecDepth 65536 in
private def p2076594 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e1ad811306fd 0x6ba1e5c1d70391 0x2ec12d43cd821e 0xeac13483b284b7) (w 0x6840cf8378879f 0xf4e190834687a3 0x42a151c2a3068d 0x2ec07c43d581b6)) (q (w 0xdd60c2837487af 0xe0a1ecc1a506f9 0xef21edc19d033e 0xe421eec2ef05f2) (w 0x3ea1c8c2ef05fa 0x6741bd43df819a 0x9a418043e18342 0x41c00e828484d3))) (q (q (w 0x38c07383308603 0xf9614682bc87c7 0x1a169c2db05a5 0x6b21f3c379007a) (w 0xc4c1d143e9833a 0xfb61a683b487d7 0xfbe0dd80e9037d 0x65c19a80ed0379)) (q (w 0xfce05f810487e3 0x6f21fac2fd0709 0xfe60cb83f7822a 0xeca1fdc0bf02a1) (w 0xff61c383a502ae 0xdea1ffc2ef0765 0xdee1c181a7022a 0x6f2192c30f0649)))) (q (q (q (w 0x640854401832e 0x101616d830a8807 0x101e1d2819f070d 0xa0a1d4c2f50751) (w 0xb6c18344098496 0x10361a483b28817 0xb021a7c34f0765 0xd441d9440f852e)) (q (w 0x4840de4411874a 0xc841cd4413832e 0x2fc1314415863a 0x105e05f810a84c7) (w 0xdde0c3818506ed 0x5fa20cc30f068d 0x9ca201c0d90806 0x106e16082bf03b2))) (q (q (w 0x5321a7c34f075d 0x17602e841d8256 0x107e0eb81dd0585 0x1086010828504a1) (w 0x108e1b7823d0769 0x109607180f10509 0xbfa213c2d905fd 0x4a40b942ff8456)) (q (w 0x3fe06680fe8853 0x52215c21900ad 0x77e038807303be 0x502193c28b064d) (w 0x2bc1b1442d8172 0xecc09d83fd02b2 0x6c00e82868277 0x55e0ab81ae885f))))) (q (q (q (q (w 0x6aa0d7c28d0505 0x86c1224431830a 0x10d6094813c8867 0x10de07180e9020d) (w 0x4fa21cc21b0669 0x33407c443b80b2 0xade14582b681f3 0xc1a21ec2730579)) (q (w 0x4a4164443f85ce 0x110613883068593 0x6ea221c0dd0215 0x4b40a8444582d6) (w 0x11260968180888f 0xb3a225c18b02fd 0x6141f4444d8436 0x113e09682d487d3))) (q (q (w 0xd1a228c0f1065d 0xa2c13b445386a6 0xb0a13bc3110542 0x2cc0dd428b84d6) (w 0xb0c07682bc8167 0x115e0f2827a88ab 0x116606080d1000d 0x88a22dc2b3068d)) (q (w 0x2b404e422380b2 0x88e115822288bb 0xd1a22fc2af068d 0x6640594461862a) (w 0x118e18983468167 0x31a232c1cd03f5 0x119e0a5814d0022 0xcca10fc1cd043d)))) (q (q (q (w 0x4c0e7445188a2 0xc1a234c25f04c2 0xb6c197446b84d6 0x11be138830c88db) (w 0xb020e0c3570381 0x1e411c4357840a 0x8c0f444718642 0xaf2011c2830502)) (q (w 0x440a5447384d6 0x11c02b4475829a 0x110e01e844280af 0x50a1bdc15f06f5) (w 0xbf41a341438346 0x2de1aa80b688ef 0x10820e0c3590381 0x13c106401f803e))) (q (q (w 0xaa40f2846486ab 0xd6618e83468553 0xb02210c1e50469 0x38c0be446583ee) (w 0x84422644798302 0xb4410982d4889b 0x9de0f2827688f7 0x11aa23ec2ab06b1)) (q (w 0x194003447f85ba 0x53a241c0670903 0xbc41a344858186 0x4bc032814c890f) (w 0x115613584548913 0x8da245c311068d 0xc641a3423780f2 0x123e1528346891b)))))) (q (q (q (q (q (w 0x109a248c00d000d 0xb5c16342eb85d6 0x87e105821e884f 0x6f2249c317068d) (w 0x125e09084958316 0xafa163c20b058d 0xc6411a44998522 0x8fc12081c8846b)) (q (w 0x8c60e38230847f 0x126e16081d9057d 0x98224ec24b0501 0x8a0eac26503aa) (w 0x127e125849d03de 0x602250c2cd0661 0x35c0bf44a3826e 0x52a253c18b094b))) (q (q (w 0x7940fe44a9825a 0x12ae0b081b883fb 0x98412f80130189 0x30c09c81508027) (w 0x9bc0e440c580ce 0x97c0e98468895b 0x8bc11681c8895f 0x12c60b281be845b)) (q (w 0xf2e10a81f30795 0x10fe0e2826f087d 0xcd2259c1650619 0x4da25ac2930322) (w 0x5ec09bc17f0096 0x12e60958150896f 0x1a25dc25d029d 0xc1425d44bd8256)))) (q (q (q (w 0x12ee03b809c860b 0x121210fc2f3043d 0xa64198448580c6 0xb3c1aa82d0897f) (w 0x13060c581b886ab 0x11060e282e10881 0xcc2261c26b018d 0x48c16044c58526)) (q (w 0xc340b18012898f 0xc9616c83248993 0x6ea265c1c50489 0x84423644cd82c2) (w 0x8c60e18230899f 0x602268c0ab0379 0x9ac26441318262 0x88610582208993))) (q (q (w 0x134e19783cb060d 0xb9a26ac0ed0661 0x136618484d7842e 0x52c0a780650271) (w 0x137605581ba89b7 0x5fa26fc24704ad 0x1ec00344e181b2 0x139606d818089c7)) (q (w 0x138a273c24b050d 0x37c0c044e380fa 0xc9e188832689d3 0x103a275c1110359) (w 0x83c167440f840a 0xe408444ed842e 0x13be08e81068073 0xaee12e82bb0211))))) (q (q (q (q (w 0x832278c119020d 0x384085420f841e 0x47408444f38212 0x13d60408006823b) (w 0x7c40f444f78106 0x6fa27cc2870506 0x12c0bd44fb8162 0x3a416044fd82fe)) (q (w 0x88617a822089ff 0x9e2280c1e50471 0x2e407e4279819a 0x10b621682648a07) (w 0x106a282c0e7020d 0x7b410445078232 0x12602480068a13 0x53a285c0d90945))) (q (q (w 0x39c15f450d817e 0x144606683ac8a1f 0xfa61b780a307d1 0x912288c511072d) (w 0x144e199833103ee 0x130228ac0bb04b1 0xcc07e45178242 0xcb619682e68a33)) (q (w 0x146e006800f04c9 0x53c0a580670091 0x147e05d83aa8a3b 0xaf2290c29d0669) (w 0xb6c1aa42bd84de 0x14960c883308a47 0xb3c02781330526 0xa1a293c2db05a2)))) (q (q (q (w 0x11820f8c28303e2 0x147c1c344618696 0x14a614882828a3f 0xe1c1da82fd08c5) (w 0x5fc01081e88a57 0x7c414180f1050e 0xb44027813301ae 0xd0411c4021859e)) (q (w 0x36401e81068473 0x41400c8490850f 0x2bc0de4019820e 0x57c1c343418316) (w 0x12440d183968923 0x4541bc43418682 0xde60af81a3034a 0xe4a248c1150681))) (q (q (w 0x8f611d823d066a 0x78c0f282850715 0xdac11e81a70472 0x3b40bf807700fe) (w 0x12441bf81a701c2 0xd040d9837906f6 0x20c0bf423982be 0x5fc27e8018847b)) (q (w 0xb921b5c0cf0683 0x5421bcc3310436 0xba21bdc0bd00c6 0x1a174c2d108f6) (w 0x124601e8393807e 0x41408480d10725 0x1244279452d8232 0x14c611c83a48a5f))))))) (q (q (q (q (q (q (w 0x73a1ecc3d90729 0x99400781cf83aa 0xa4c1bc84b4801f 0x6440bd812d0322) (w 0x33c085437981ae 0x14d60c884b68a67 0xe5a21cc43905c9 0x544298819d0256)) (q (w 0x14c423c83e08a6f 0x60229cc537028a 0xa64283453b819e 0x34c14982828a0f) (w 0x14c40ce83968a7b 0x14dc0a285390a76 0x14e601f84f28a6f 0x14ee067843702fd))) (q (q (w 0x6741cb853f8922 0xdfa29bc5370a62 0x150e29885418342 0x33c0bf45378a6e) (w 0x67c29b83868a8b 0xf9c29d45378a62 0x17c02d83d10706 0x6840ce853700c2)) (q (w 0x101a02fc531033e 0x10e417142398472 0x8e405e810a85c7 0xf9e27b839687a3) (w 0x17c298819d07a2 0xf4404c805e87a3 0x33c2a143d18a86 0xfc084443987a2)))) (q (q (q (w 0x38421c83e1017a 0xf9c1e885310472 0x17e298819d00be 0x7fa11cc3e107b1) (w 0x68c1c243d18406 0xafa1c2c3db072a 0xfc06443d9851a 0x6f21edc107020a)) (q (w 0x69c1c3417782ee 0x3840de43e186fe 0x14c616d83308873 0x10ae03a842b00e1) (w 0x41a29bc115037d 0x8c40394543819e 0x42c004842a8463 0x151e041853a8857))) (q (q (w 0x12522a4c18b0375 0x14ec1f04495822a 0x14fe29f83e08a97 0x4060de810102fd) (w 0x101a2a6c1150211 0x622a7c3e1022a 0x101c29f854f02ee 0x2042a5401987c2)) (q (w 0x20408041778032 0x5dc20380190316 0x44084401987c2 0x912024c0490016) (w 0x86c11f810183e6 0x39c19a83e302ef 0x34c294453f81c6 0xc2c0ee82708a97))))) (q (q (q (q (w 0x714237454f8612 0x11be2a782e7042e 0x82215cc2a70571 0x3b4082454f838e) (w 0xb34127455181ce 0xcc40bb8334859b 0x154e13582be82ef 0x72211bc321046d)) (q (w 0xbcc12a4555840e 0x15660b084c08aaf 0xe92206c40d0769 0x68c1c343ed87da) (w 0x156e0b083ee8347 0xecc2aec22b06c5 0xe940d1855b0abf 0x73412c4561833a))) (q (q (w 0x158e0ce83a484b3 0x6e22b2c1610abd 0x6e22b3c115032e 0x159404a8115086e) (w 0x15862b185610346 0x106a00dc01b0209 0x15841bf4565817e 0x2bc1f74561834a)) (q (w 0x15ae02f82390ad3 0xe9402f80af0a6d 0x15840ce816f0ad6 0xc0606e8300833b) (w 0x107200dc01b0211 0x23c29d441d80ca 0x14dc27b809c8a6f 0xf7e15683de8a6f)))) (q (q (q (w 0xcb22b0c1c70465 0xd24192432d8436 0xc9e1a58326864b 0xbaa13cc31f04f1) (w 0xc06242eb8692 0xd260d080fa818b 0x9e2216c2f10859 0x142854279855a)) (q (w 0x15ae15584568a17 0xb022b6c16b0371 0x39c08245058a0a 0x15c60f681e88adf) (w 0x82212bc26704ad 0x12ac20d45618ac2 0x2fc08380e7086e 0x15ce2b181a30212))) (q (q (w 0x15cc0d2c1a506fd 0x4e400180c68ae7 0x58404a81be818f 0xafc24d80bf04e6) (w 0x68c07180f1020a 0xefa139c5630ae6 0x2540de4575839a 0x6942b9856304e6)) (q (w 0x15ce005814e84e7 0xf422bbc04d05a9 0x4bc0a843d1839a 0x424248857980ca) (w 0x38c08381a48af7 0x2542b181a30956 0x68c2b18161037e 0x9840ea82748957)))))) (q (q (q (q (q (w 0x944097839283ab 0x9cc0a881d501a6 0x6c08281a30956 0x2c240412f8212) (w 0x68c084801b025e 0x4be2bd81a28017 0x6741a1833d04d1 0xd7a0a8c3ab02a6)) (q (w 0xd140a883bd07a2 0xec1d780310956 0x136c084800b04e6 0x2e0d1816f025e) (w 0xebc1e782590755 0x12ac13983450686 0x68c00580bf0172 0x4be101835a8017))) (q (q (w 0x6920a8c44d06a9 0x9ac184400b8016 0x147405e8006833b 0x73e0e782648347) (w 0x69400581150ac5 0x69611083b08017 0x5a12cc0d30209 0x4842ac426583c2)) (q (w 0xb0416f810084d3 0xa6417184be8203 0x9d6073817a84e7 0xb2a16fc1150981) (w 0x36c1a043438492 0xd7e096817a868b 0x4b425480110299 0xb8e17183308023)))) (q (q (q (w 0xc32006c00d0ae5 0xb9a0ebc1d903ae 0x3a400d42e7825a 0xf4607682e2877b) (w 0xbaa254c0ed0505 0x135c186422b8456 0x33c27e42eb8612 0x156603c81748957)) (q (w 0x158e15882ad076d 0x6e22b9c26b0025 0xc222bdc1970242 0x1640a1457d85b6) (w 0x2c0d383828287 0x10a618d84288aff 0x12fa2c0c18d02f5 0x4842bd82bf0606))) (q (q (w 0xe6a2c1c299032e 0xeea2c2c31b062e 0xbdc09f42fb85f6 0xbdc21a413f8252) (w 0x2c23044358016 0x161e05881bc88c3 0x5ca193c187064d 0x4440d445898016)) (q (w 0x1636159837e8b17 0xe922c7c45b06fd 0xfa605780a707d2 0x4ca164c20b0591) (w 0x5140824591800a 0x10740d1459382f6 0x13ba143c2870347 0xabc0ff441d8076))))) (q (q (q (q (w 0x80c15b41ff839a 0x2fc2a842038696 0x3cc0768044856f 0x165e05f81d48b2b) (w 0x118206ec0dd020d 0x2c0d542a18542 0x154a1a6c187069a 0x2c1a3446181ce)) (q (w 0xb5423d820c8b33 0x16c03d809c841b 0x3c42a983da80f7 0x8b423f81c885ab) (w 0x81e1458205040e 0x8fa0cac19507ed 0xfde14c83350936 0x7860f081db0585))) (q (q (w 0x166223dc00b07a5 0x864046431b8636 0x10a60058428811b 0x11b22cdc2db0665) (w 0x4a42c4459d81e2 0x107c0fb81c88b3f 0x2c0b845a18582 0x149a2d1c12902e3)) (q (w 0x13c09945278496 0x4ce14682c0809f 0xa122d0c2150b41 0x12b22d2c0e101da) (w 0xb0e16082c30536 0xb0c102c2050aa9 0x126c2848284895b 0x34c148841d0582)))) (q (q (q (w 0x52c00d80488aab 0x12ea00dc0bf0a1a 0x2c07e81730062 0x3f624d81768093) (w 0x4642aa414b8582 0x9b4117830c82e7 0xcc1a444bb82c6 0xbbc17a83c68693)) (q (w 0x55e0878156878f 0x3c42aac0e702fd 0xa5614a82848b4f 0x16a617e82f5071d) (w 0xdfa12dc1cd04b5 0xd1c15985ab8a76 0x3c407485528b5b 0x16c609684788b5f))) (q (q (w 0xa522d9c3190791 0x23c2d6429581ae 0xbf420383ed012a 0x16b61da8313070e) (w 0xec41bf82f508b5 0x25404785b10a76 0xed418985ad07da 0x25404785aa8b5b)) (q (w 0x16ae1d285ad0342 0x130626080e10895 0x4b42d6c3130b65 0x16ae05785aa8b67) (w 0xeba2dac21b05cd 0x77411945b78696 0xc261858309042a 0x16e60678117020d)))))))) (q (q (q (q (q (q (q (w 0xc322ddc0d70a51 0xc741e145bd84d6 0x17061a385bf8632 0xeb213ac19104e9) (w 0x39c09b45c3863a 0x12960c884a4826f 0xd222aac1910aa9 0x11f41d64349821e)) (q (w 0xbf4252c4a50b8b 0x171e2d5808f070e 0x38417080fd0585 0x6442aa817f097e) (w 0x23c1d28353075e 0xd6a2e3c5c70b56 0x2b41d283fd079a 0x171c208837f013e))) (q (q (w 0x172617a848c8b8f 0xacc28cc10f0a31 0x2e41bf83a506b6 0x58c04980ad029e) (w 0x155417145cb8b8e 0x15560c8817d025a 0x172c2e385ab011e 0x15062a083a48b57)) (q (w 0x55c1d945ab8b56 0x16ce2d9834682af 0xe8c17e82b308c5 0xacc23b45c78706) (w 0xed41c383150b97 0xfa22e3c3ed0b8e 0xdfc1cb835b021e 0x73428a43e98b56)))) (q (q (q (w 0x11cc13383ab0a2b 0xec21f2c28d07ca 0x7fc1d585270852 0xf7c1d683e50402) (w 0xcc087818500f2 0xe1c1ad83af06de 0xcec1cb8353014e 0xdfc2e383e90672)) (q (w 0xf9605685ab0472 0xe1c04f815706b5 0x10442d5823906fe 0x55e1d280ad07ca) (w 0xacc1f2c0b90a31 0x24c056814f06b6 0x16ac11c837f02c6 0xacc1e943e982ae))) (q (q (w 0xdfc1f483ff072e 0x131a1e9c5ab0472 0xf941ad43e98532 0x58c04980ad029e) (w 0xdfc1e9833b0822 0x2b60ab85ab0472 0xa14099849b0a11 0x2b41d24157851a)) (q (w 0xf4e281814e815b 0x1a09bc13704e9 0x3540bf40118022 0x86402b43e58322) (w 0x53c004807500e2 0xb02004c06308ea 0x126202bc49b0a12 0x9bc18640638246))))) (q (q (q (q (w 0x148203ac22d0392 0x14c2120c19b0482 0xd1a214c2930336 0x10441a3447587fe) (w 0xebc103835a898f 0x81e0868111021e 0xa12281c2e70615 0x121c1d9451983d2)) (q (w 0xa6407e83e8890f 0xfa60f283ac81fb 0x14c2257c4af0991 0xacc1ac44c98526) (w 0x20c00480068a43 0xd5a2d5c05d00fe 0xbf412d428f851e 0xa340ec817684b7))) (q (q (w 0x1ca099c3d90266 0x8b403a830b043a 0x16cc0a6407382c6 0xbe417a83ba80eb) (w 0x4a410582ca86af 0x11cc25d81768597 0xf6607882be8777 0xa0a25dc24704b5)) (q (w 0x13c16845b381c6 0x83c167404f859e 0x15f42028489060a 0x83e030816305b6) (w 0xec2168c1f10391 0x844093812905a6 0xb8403c832f0b12 0x60c0cd84ad06de)))) (q (q (q (w 0xebc19080fd0532 0xdfc087835b0222 0x15042638387021a 0x3f61bf83210566) (w 0x3f40308073098d 0x43c1d7835b081e 0x1504056810d0222 0x3f6190837f0566)) (q (w 0xacc12d8247009d 0xc842c7410f85b6 0x3e615980f8860b 0x103e14081ef0669) (w 0xeb414685b30046 0xeac12780bb01f2 0x9ac25745c786fe 0x12bc12382ca895f))) (q (q (w 0x171e19083b10b8e 0x43e1c3816f021d 0x8b414b84d308e5 0x43c1d5826b08d6) (w 0xd4c1d785c705b6 0x131c1c3837f060a 0xc841bf82b30a82 0x3e41d6410f81fa)) (q (w 0x16cc20740f986fe 0xeee2d783ba881f 0xa5c07c824f081d 0x130c11f800881f3) (w 0xeec07c857d08da 0x1cc05c81c3052e 0xd4c0b183af029e 0x43c03083050822)))))) (q (q (q (q (q (w 0x262a080ad01fa 0xe1c1d5820f0761 0xffc17e82f905ea 0x15041a340098012) (w 0xfb4190837f0566 0x2e402440738012 0x81c0a6814f024e 0xeac1d8806102c6)) (q (w 0xbf417c82f5070e 0xed40c3807307fe 0xacc05683210012 0x12341d8400986fe) (w 0xe1c17e80498566 0x3e617e852080e7 0x149c01084bb0755 0x1cc16d80f9075a))) (q (q (w 0x11ca039c3870566 0xa6c14a80630a12 0x9ac235822f045a 0x3e623183b480c7) (w 0xbf41bf82b300e6 0x92412d4073870e 0xa6426740fd8566 0xec416d82cf06aa)) (q (w 0xeb41d5824d01fa 0xb6c14c852481fb 0xdfc07e84af04a2 0x43e06b81ae81fb) (w 0x18a103c1910991 0xec4127820b084e 0x3f40878247040e 0xcdc1f68353075e)))) (q (q (q (w 0x241cb854100e6 0xeb2031c38705fa 0xbf4039c2b306b2 0x43e250817a81fb) (w 0x3f61c3841101f9 0xa040e181ed0879 0xf3c1d7828d0046 0xed412d8515048e)) (q (w 0xacc1d585cb0626 0x172c1c3402385fa 0x127c25a420786fe 0x81c18c83b10526) (w 0xdfc1cb83870046 0x18c20880fd01f2 0xacc2a0838705fa 0xd0a011c00906fe))) (q (q (w 0x129403a406385ea 0x12141d783e706a6 0x94403183ab095e 0x49c1bf82b3075a) (w 0xec4105831905ea 0x1840b1814d025a 0x169c1424063872e 0x3400380df003a)) (q (w 0x17403185ab013a 0x36030839702c6 0xffc208807306fd 0x15040048023001a) (w 0xc4c23a405d815a 0x104402e8379076a 0x241cb8023001a 0x2b41bf85410566))))) (q (q (q (q (w 0x9f40874009874a 0x2bc0dd400d84fe 0xbdc17983888047 0x17417d838e80bb) (w 0xf0a031c58f00bb 0x1ce2c2839f063e 0x8a03ac5bf00c5 0x115a011c397031a)) (q (w 0xeac01180cd0492 0x1d419b83ad0762 0x8e1bf82b30012 0x1741598073068d) (w 0x63409b82e280eb 0x3e60cb8272815b 0x2b403a80fd869e 0xdfc004802302ca))) (q (q (w 0x1d626c84b28047 0x2b618783170789 0x43e1e1848b0791 0x43c01180ad00c5) (w 0x8c02e837f0566 0x2b60c5817c80c7 0x2ec124825700e9 0xeb41c383b10756)) (q (w 0x8c031840d02ca 0xdfc159800900ba 0x16a4039858e8047 0x6ec0b283d080bb) (w 0x18e057818d037a 0x106202ec05d0012 0xacc1c583c505ee 0xdfc159805d0926)))) (q (q (q (w 0xbf42e0405d8b52 0xdfc159805d071e 0x33419b855880bb 0x4a40b280b306de) (w 0x1d60cc827280e7 0x33403a855906dd 0x4a419b8073069e 0x12bc1d740738762)) (q (w 0x1d61da840d0696 0xeb41c3839700e6 0x8c128837f0012 0x18c03a407380ba) (w 0x944011805d00e6 0xc541cd40238012 0xc7c18883a280bb 0xe7406683c080c7))) (q (q (w 0x2bc24b800880e7 0x103424340758012 0xf7a059c3870962 0x434092835b0066) (w 0xe5c18f84130166 0xd3c178845a8167 0x65c07685310766 0xe5c057831f0802)) (q (w 0xbf4150410f875a 0x2cc1d7810f076a 0xacc0048397015e 0xe1c1d6802306fe) (w 0x4bc01981fc8047 0x104c1d7811f06b6 0x80c1ad40b38802 0x62c0de810d023e))))))) (q (q (q (q (q (q (w 0x2cc1da8497075e 0xeb41bf82b30012 0x8e00480af0046 0x8c059c15f0ad1) (w 0x15fc1bf40238012 0x2bc09bc019021f 0x8c02f856882bf 0xfbc00440238012)) (q (w 0x80e19083ea8333 0x15c2124207868e 0x2bc0cc40578522 0x1bc04e41998012) (w 0x92c01a801f0086 0x1094294841b03d2 0xa3c14880e301de 0x2bc0b281250b0e))) (q (q (w 0x48402b81bc803f 0x8c0cc80af003e 0x65c103401f8012 0xacc0578391037a) (w 0x7c1a7815f06fe 0x15e004819902ca 0x74043806d0139 0x904103406d80fa)) (q (w 0xdfc159806d03d2 0x6dc00f834f02be 0x3ac0b283910366 0x15c00481990b4a) (w 0x7bc219406d8046 0x1b410383f10662 0x8c1c880ed0b4a 0xd3c0af837f0566)))) (q (q (q (w 0x6cc0db8165003e 0x7e004819900ae 0x2bc2a4405780ea 0x14aa036c01f0012) (w 0x12dc2d284f9001a 0x129c06b81bd0106 0xd3c15980af0316 0xdfc011806d02ca)) (q (w 0x15c00f800902be 0xcca004c0090166 0xc841cf400d8612 0xc74280401f8632) (w 0x15e08083348047 0x1272036c11f0b0d 0xc92037c4e701ce 0x1fc0bf40758846))) (q (q (w 0x40604784c08167 0x18c02e41258376 0x131202ec063078a 0x31c26d4063832e) (w 0xbe41db40c788ce 0x1c061851c82bf 0xa7c0fa85948333 0x4841ec81bc8367)) (q (w 0x1140ed80168377 0x2c0ba40178086 0x1ee053807a808b 0x15aa07cc58301f1) (w 0xbbc17f4175863a 0x7d60d083cc83b7 0xd22103c3190591 0xc64165420f8566))))) (q (q (q (q (w 0x3ee15980fa845f 0x3fa12bc1a10351 0x2c09f40ff855a 0x81e17e8206827f) (w 0x12b2117c2fd045d 0x66c1fb425b8246 0xa060e2854e84e7 0xe62036c18b00d9)) (q (w 0x1d41da428d839a 0xd1a03ac3b30762 0x10e41af428f803e 0x1e41b84295831a) (w 0xa9415783b8852f 0xa7e15783aa8537 0x6e200ac1e10029 0xcc07d41e1822a))) (q (q (w 0x6f414a83d081f7 0x33c0824295831a 0xdc06e42a1828a 0x41c0728016806f) (w 0x39625e817c81bb 0x22a0bec3210741 0x1384072408b843a 0xab615583b681cb)) (q (w 0xa362ba83150519 0x15da156c2af0559 0x3640c042c98096 0xb2e124855681b3) (w 0x6fa167c0b90869 0x16409f42f182d6 0xaac15283c0827f 0xbde005846285e7)))) (q (q (q (w 0x90a107c0cd041d 0xd6a121c1c3038a 0x1192052c363014a 0x8c1d642fb83e6) (w 0xdbc0f284708047 0xaac1d641e5875a 0x70e0e184ca85ff 0x5d2052c0a50749)) (q (w 0xdd41d340cd819a 0xc160d084ea82eb 0xed201cc0c10071 0xc74210430f8b6e) (w 0xc5e1de84028623 0x26414382a10301 0x4841614287820e 0x7ee0f181fa8543))) (q (q (w 0xd402142c38676 0x43400d837e8087 0x6b418281ab02a6 0x73c06982508037) (w 0x6b608b8039020a 0x11aa18cc29909fd 0xa442a9431d85c2 0xd0e01e84f0864b)) (q (w 0x2221a4c08309d1 0x114a013c02700fa 0x12f203ec2a70342 0xd2e0a7814d017a) (w 0x14da0edc2d903b5 0x23c00c42d98182 0xfb418c833086ab 0xc661d28353075e)))))) (q (q (q (q (q (w 0x7c41d68249058d 0x72412783b101c2 0xc6416b82e105b6 0xb0423982bd0756) (w 0xfb42088339066e 0x7c61d28353075e 0x7340f282c30509 0xf8c1cb83ab0402)) (q (w 0x5dc18e82e10322 0xfb420881c3048a 0xf2c0f98353075e 0x8d20f9c1f1074a) (w 0xc441d6828503c6 0xb6c1d880e10416 0x76624d81d909a6 0x93c0d782a90759))) (q (q (w 0x14fc1d581f308da 0x5dc10085af0336 0x10441a983af03b2 0x5de0f883a507da) (w 0x99c0e682cb0759 0x38c15f83ab02ae 0xb8410280e90b5e 0x11b419a832f0762)) (q (w 0x104419d81770476 0x7c41a983af07da 0xa641d74157874a 0x55c1f683a506a6) (w 0x5de10f83aa82af 0x13c20d7c1ef03d1 0xdfa0ecc1190a1e 0x8dc1cd41e384f2)))) (q (q (q (w 0x7ce135846883e3 0xd1a10fc08307c9 0x10c41b7423585f2 0x8de0ab83a5072e) (w 0x97a124c11906d5 0x4120e8c46903a2 0x4541a0425f84ba 0x8ca13cc0cf0316)) (q (w 0x59c18642a98012 0x9262d78248857b 0xb0e202822d0611 0xb1e07880ed0689) (w 0x12da165c22d0809 0x384188c0ed0a62 0xc7616c810a8633 0x16f2197c2d90211))) (q (q (w 0xf6a1a0c19d09ae 0xf5a1a2c119019e 0x641c142b18562 0x32408543598016) (w 0xdc612584f88193 0xdd607480e3050d 0x13dc1ba80bd01c9 0xc5e18b80e5817a)) (q (w 0x12e4003803f0a65 0x362072c31701ca 0x194033800709ee 0x68c072814701ca) (w 0x101c1a34065862e 0x3f4206406782ae 0x62c2c940d982ae 0x39616f8115019e))))) (q (q (q (q (w 0x16fc2d684b5003d 0x9140c980b281fb 0xcc4142821b03de 0x7c0c880d70526) (w 0x7e07e85bf0b5a 0x8f2059c01d0ae1 0x85428940df81be 0x64e1e585a081fb)) (q (w 0x9c40e281dd0a05 0xec20d1c12d05d6 0x86e1a381dd85ea 0x22e2da808b05cd) (w 0x244012c1e70049 0x10c14082c08123 0x3c407480910087 0x99404181c7047a))) (q (q (w 0x354294800100c2 0xd0412782eb0906 0xe92048c12d028e 0x79e1a381a18342) (w 0x8cc04880ef02fd 0x354137808300c2 0x4b40a382eb0906 0x3ac07982c08123)) (q (w 0x354074823c81e7 0x3c4021423d8906 0xa04079823d02fe 0x1841328083016a) (w 0x120c06a82690002 0xc2c173812d05d6 0x22a021c1470122 0x92015c18f0056)))) (q (q (q (w 0x35404180350052 0xb9c0e3802b0086 0x35429480910616 0x51c0968341049e) (w 0x120c10f84830106 0xae0ab81e6804b 0x68a01ac357003e 0x5240a3821f039e)) (q (w 0x94424180250002 0x79c1c04043825a 0x77403e408b82ae 0xaa03ec37f003e) (w 0x1f41d4837d054e 0xacc045407d803e 0x7c03e838103ba 0x4b40218443094e))) (q (q (w 0x120c04180250292 0x10e09783ae804b 0xdfc0ee82b30055 0x3540bf80e9050e) (w 0x112c096801f0106 0xdfa03ec08301aa 0x14a4156834b0056 0x7c12781a306ae)) (q (w 0x664012812d00fa 0xeba012c12b00fa 0x60c2d781a90222 0xac1ab845a8057) (w 0x4141bf83a50342 0x3a40128153028a 0x55c096801f02fe 0xae1568034804b))))))))) (q (q (q (q (q (q (q (q (w 0x42c278814508dd 0x13e4015837f025a 0x26403e812d049e 0x684024402b804a) (w 0x123201ac1dd06fe 0x1261d882b303ba 0x26401584170069 0x960ab812d004a)) (q (w 0x6841d681dd08f9 0x33c06b837f02ae 0x156a012c12d004a 0x9601281610202) (w 0xd8a015c18b0249 0xecc1d883b503b6 0xac0a98161081a 0xae0728009025a))) (q (q (w 0xd62aa808f0529 0xd40b081010999 0xa0a015c18b0056 0x23c21c403581b6) (w 0xac056818b02f6 0x6e404a84368057 0x962045c115037e 0x5840454091817e)) (q (w 0x41c07385648117 0xbb415140ad8a9a 0x41418a80bf0756 0x4540cb80e3076a) (w 0xecc01583970016 0x2d61d7808b069e 0xeac17683210545 0x3561d983970016)))) (q (q (q (w 0x35405f80950a99 0xd3c1d780b5037a 0x2d6045802b022a 0xbfa056c1150159) (w 0x12fa048c29f0122 0x65c139829900ae 0xeb202bc40d01b2 0x804069809103fa)) (q (w 0x4542b282c1020a 0x22c05a80ad0062 0x2c0488346815b 0x2d402b802b072e) (w 0x2b202bc1150116 0x15c17683ab056e 0xe5c190808b0766 0xc541df40578056))) (q (q (w 0x47c27d408b8732 0x24c01983d28123 0x2441f7835b0226 0xa9c1cb800b02c2) (w 0xac02b837f075e 0x2e407f83ac815b 0xd6c0a78033084a 0xdfc04880930a12)) (q (w 0xac1cb800b00ae 0x6e4078849b0582 0x5840568121037e 0xffc15982f68123) (w 0xdfc2068397076a 0x822056c02b00ae 0x126c160833505f6 0x4842c380ad0532))))) (q (q (q (q (w 0x2d40cb80ac816b 0xffc23d40ad8122 0x2b4159834f072e 0x244015805706fe) (w 0x15e0f283968057 0x2fc0e7851b09e5 0x85c20f82328123 0x1352056c19d0b7a)) (q (w 0xd4c18240b585b6 0x366068834281ab 0xac2013c0a9004d 0x2c07f40e5834e) (w 0xd6163803481e7 0xc6207fc2f908bd 0xd4c00d410181d2 0x47e0b7828e8037))) (q (q (w 0x151a092c351068d 0x45c06e4145807a 0x47e005811e81bb 0xcca06ac0d506fd) (w 0x1e41b741478322 0x47e152811e8293 0x53e1da82f7072d 0xbe41cc820f06b9)) (q (w 0x158c102834702be 0xb7429483a500ba 0xb040718157059a 0xdfc11c80f101d2) (w 0xac2d78467018e 0x57e27682a880bb 0x58615982350755 0xcfc045828d04a9)))) (q (q (q (w 0x57c12382b302c2 0xdfc015823902ae 0xc2c2d780c704ce 0x119c012826f00ba) (w 0x3c407482bf0b5e 0x10140c9846c804b 0x3a40128191018e 0x1a012c0f10b5e)) (q (w 0x41406c80bd0912 0x176074802501c6 0x36408280bd0901 0x22e01280e901c6) (w 0x534095807d000d 0x38c08280bd0116 0x162203ec0e9004a 0x2240ff8399052e))) (q (q (w 0x107404a820905f6 0x126c07785af0306 0x80407184f10062 0x3c407480250582) (w 0x4e4023804b024e 0x1742df814d00fa 0x17605982848063 0xc405e803d0901)) (q (w 0x3c427882c100ba 0x3a40718025020a 0x27c0d583a4804b 0x15c41048001002e) (w 0x71c0e2802b02ae 0x54c07781830166 0x2cc278837f0342 0x3c414280e90582)))))) (q (q (q (q (q (w 0xac012816301c6 0xdc42c882e88003 0x165c06980350a7a 0x41a00bc24b0a96) (w 0xf6a012c42f0952 0x9427c403181a6 0xd618785c4804b 0xda01ec59d0b35)) (q (w 0x6241d14037822e 0xd6a02ec37706da 0x1f61b783a50146 0x105414984250a61) (w 0x22044c01f0406 0x58c074808b87b6 0x92c13f81ef0596 0x54420a827d0a62))) (q (q (w 0x7c101808905b6 0x59c00084408147 0x92c0cd8197048a 0x912000c2db0612) (w 0x28c00082150852 0x7bc20a827d0a62 0x80c16d81510112 0x7c101803d003e)) (q (w 0x6ba044c17d0003 0x91c11740a3803a 0x2f6162843e8167 0xb0a050c0a106dd) (w 0x1402a40c785b6 0x83402685b0800b 0xa12026c12d089e 0x3040ea40558522)))) (q (q (q (w 0x3c604a853a81df 0x36c04a80930639 0x53612880908273 0x2420afc539000d) (w 0x2c1cb41618496 0x626032835482fb 0x1940c480f10031 0x1962a0800b072e)) (q (w 0x3c6032802b07c1 0x5f20c4c0e305a9 0x19603280f104f2 0x3c6067824907b5) (w 0xb7c07880af02d5 0x15a078c02b092e 0x3c419180ab0846 0x9ac1ed81890872))) (q (q (w 0xfc08540578056 0x46c07841898182 0x115413581d081e3 0x676030850c8327) (w 0x2fc08280e902f5 0xf5409584908347 0x68e06d81a3017e 0x41408c811f074d)) (q (w 0xe5405f815701a6 0xdf401583a90346 0xac1be81610056 0x58601583a4823f) (w 0x157a079c0bb01e5 0x9a0d1c225057a 0x86400241a7800a 0x6341b54005804e))))) (q (q (q (q (w 0xf840244027822a 0x44c07d41ab86fe 0x3ee1bf835b075e 0x9c03681ab067a) (w 0xac29a80cb01f2 0x38416d856c80db 0x3e60c6802b07c6 0xac0de81010889)) (q (w 0x9c0044101831a 0x112c0478100804f 0x9e036802701f2 0x1b61b380590719) (w 0x3e61b180590349 0x55a036c06d0441 0xc440de4101892e 0x404187834f031a))) (q (q (w 0x32c0ab802b0a22 0x55c013830e8203 0x23c22581568227 0x40608085110196) (w 0xe1a0c5c18b02ad 0x55a0c6c1570056 0x6ae18781a58242 0x55c01580e1096d)) (q (w 0xd3c05a8135016a 0x6ac0d281570056 0x2bc21d8362834b 0x54c1c3833d0672) (w 0x6f409381570056 0x6960d281570372 0x10320b8c171072d 0xcdc0b841af8b5e)))) (q (q (q (w 0x6940c58183024e 0xcc07941718202 0xd6c1cb818d075a 0xce0c581570162) (w 0xf62079c3370b45 0x55c015804f0606 0x94c126840d037e 0xe5c01980f30762)) (q (w 0x6340ab81830316 0xeaa019c0e90202 0x9ea019c033035e 0xeb419d833707d2) (w 0x50402c818c81e7 0x6e4057815306c6 0xce405d8121037a 0xcc0ab818d067a))) (q (q (w 0x15cc12380f28067 0x3dc01580330756 0xce0ab840d0202 0x3ce0ab80af0825) (w 0x55a0c5c19702ad 0x3cc0b541a5804e 0xcc2c1802b0af6 0x3842c0403382ae)) (q (w 0x5ae05a83b081e7 0x13540ab830309b9 0x3cc1cb807906de 0x4c022815702e2) (w 0xe5c09480e50756 0x434080802b066e 0x3cc05a82510762 0x2d60ab80f702e2))))))) (q (q (q (q (q (q (w 0x144a022c0790089 0xb6c169859b0422 0x55c055813f0762 0x5941b181a5072e) (w 0x2d40de81b902a6 0xac1c3817102ae 0xd3c0ab819702ae 0xce019830f0066)) (q (w 0x145c1d88207072d 0x9bc18181c905ba 0x1e60ab82d7031a 0x2d60ab81210931) (w 0x6e203cc03300f2 0xa8418181ed084a 0x71c0ab8121016a 0xd8a03cc03300f2))) (q (q (w 0x4a4185822d0286 0xac19c80210762 0x6341d580bb00f2 0xa140f68517072e) (w 0xb042a981b901c6 0x55c09080330522 0x99c19d833909be 0x154c1d580bb016a)) (q (w 0x63401982910242 0xce426f40e582ae 0x10d41d840f38676 0x3cc2dd8021072e) (w 0xeac05d80e502a6 0xa4405a855304ce 0xac0c680790242 0xec203cc03302ae)))) (q (q (q (w 0x18c16b82db040e 0xe5c0158033070e 0x1e40ab830f004e 0x62c090813280f3) (w 0x10340ab8033069e 0x46c0a5403380f2 0x55c019837f069e 0x134203cc34f0532)) (q (w 0x55c019837f022a 0xe1c1678104816b 0x454015856702a6 0xec40ab803306fe) (w 0x97c12640bb872e 0xdfc015804f0816 0x3f416d81570066 0x2d405d82db0b36))) (q (q (w 0xcc1bf811500f2 0xcdc022404f82ae 0xe1c09480b506de 0x14c41d881570056) (w 0xe5c02780cb01ce 0x1e42c1811300f2 0x7bc017404582ae 0xa1419a80850082)) (q (w 0xa4c08380f50602 0x1141fc811501a6 0x65c0ab803306fe 0x106206802f82ae) (w 0xc3a022c02f0355 0xb540de404f805e 0x11402081570056 0x254019837f009e))))) (q (q (q (q (w 0xcc1bf8045020e 0xafc02b83b4808b 0x13c08d80e701a6 0xbc019837f02ae) (w 0xd1c017c0450082 0x10609883b08067 0xfd2022c02f08c5 0xbc22d404f82c2)) (q (w 0x1e6069802480af 0x21616d81510079 0xdac063800902cd 0x51c19880ed053a) (w 0x11da05ac0270322 0xbc2c540bb805e 0x154c14882508197 0xbc24740e583e6))) (q (q (w 0x3f608c825881e7 0xc6a080c4090761 0x92c1d84113805e 0x4c616282e48253) (w 0x6c209fc2c504a1 0xbc0d44143805e 0x52e16d83b0828f 0xec20abc02f0569)) (q (w 0xb1409a412d825a 0x5c616e83b0826b 0xec20c5c4470761 0xbc23e418d88fe) (w 0x6a624483b0834b 0xec20d5c02f0b31 0xb1406241af889a 0x8601083b0818b)))) (q (q (q (w 0xcb20d8c2c50a15 0xbc15c41bd858a 0x7160178256837f 0xec20e3c35f0761) (w 0xb1417141db8a62 0x79e2cd83b083bb 0xec20f6c02f08f5 0xbc0fa40118022)) (q (w 0x7d616283c683e7 0xec20fec2c5096d 0xb1403a406f80de 0x7fe16483b080eb) (w 0x1722100c02f05ed 0x11241d84205805e 0x82629183b0840f 0x3fa0d6c2c50359))) (q (q (w 0xbc10d40ff805e 0x5441d8420d858a 0x7e162801e82a3 0x128a107c5b10761) (w 0xbc0244211858a 0xbc0a74049858a 0xf601e83b0829f 0xec200bc0170761)) (q (w 0xb140a640c7818e 0x13602683b0829b 0xec2017c02f0919 0xb1407c42178af2) (w 0x21604283b081f3 0x39205ac0b50761 0x741c940e5858a 0x34c0858551050a)))))) (q (q (q (q (q (w 0x1f40a1401d817e 0x11c04a808700ba 0x3ac00e84ab0096 0x414086811701d2) (w 0x2fc01580d30216 0x14340a980f7023e 0x12e0ba839c803b 0x90414980d30a31)) (q (w 0x20427285c280bb 0xeaa043c0010256 0x4ac23c40eb85f2 0x3de001839707ce) (w 0x3ac05f82f5042d 0x2fc07e83ae81d7 0x6ac14f82a505fe 0x21e04380f701d6))) (q (q (w 0x53a075c1a50759 0xe9207bc3af054a 0x116408340fd833e 0x4ae17a81a4823f) (w 0x4ac00580cf0705 0x6142cf41438716 0x44e17a8112829f 0xdfa0bac2ff0065)) (q (w 0xff411b419f80ae 0x866024837e8357 0x2861b180a10749 0x15a079c0f3075d) (w 0x19401a4057803e 0x86e1798204806b 0x86210fc30908a1 0x39c0838221821e)))) (q (q (q (w 0x87c0db81b50662 0x882116c0270056 0x7e409f80f501a6 0x70c194824508d2) (w 0x4c149813e83f3 0x7e419a80e7020e 0xac0db81b50606 0x6d611682e1004e)) (q (w 0x6de19580ed0371 0x65e0db81970669 0xa140df807301f5 0x384133810f06fe) (w 0x7bc186810d022a 0x6f412282330372 0x6d40db81970386 0x160c021822d05c2))) (q (q (w 0x25405780b10056 0x67a021c0270156 0x45408f4073821e 0x87402880730a9a) (w 0xbd400f81310426 0x10c049808f012a 0x10e0158027026a 0x41a028c0f9070d)) (q (w 0x10c039811507c6 0x25401582f5003e 0x8ac1d94043804e 0xe1c1da813b06c6) (w 0x10e02180af0056 0x34c0be85530435 0x4542a1810701ce 0x3da021c0950086))))) (q (q (q (q (w 0x484072407385ea 0x19402440ab817a 0xbc2021c04306fe 0x1b2058c02b0236) (w 0xacc1bf80b1054a 0x10c015855f040a 0x2c6015805080db 0x894055827900e5)) (q (w 0x1b603682190162 0xdca039c01902f9 0x1254105812b03e2 0x1cc211806d0012) (w 0x22055c02b0086 0x2ac07b80b182e6 0xbd40368009092a 0x654015804300e6))) (q (q (w 0x7c17a819f0086 0x1b6015804300e6 0x1b415983f906fd 0xbd400f80330086) (w 0x1cc1fc813680e7 0x10e015804300da 0x4fa036c173075d 0x2fc1fd81cf003a)) (q (w 0x18600480c500c2 0xe1c06980b30049 0x6940048061075a 0xbfa012c00b05ea) (w 0xd8a030c2a500da 0xd9a012c397004a 0xa941bf836502e6 0x742039c2b30556)))) (q (q (q (w 0x9ac099828b027e 0x7c03980328157 0x172059c00b05ea 0xbcc02582930602) (w 0x34c09f404b854a 0x3e0848105001e 0x10c00f804b0065 0x12e004800b05ea)) (q (w 0x44c15284350719 0x28c2d2813e80bb 0x17405c810b04c2 0x3b419883350606) (w 0x58c02580e10012 0xe9a025c18302a6 0x43408982a5028e 0x3a02ec00b0086))) (q (q (w 0xcc152838d059e 0x54c00f804b00ba 0x58c004800b05ea 0x4642d780aa8097) (w 0xe5c05980090096 0x3a40ee404b804a 0x240218169056e 0x2ae05f800e80bb)) (q (w 0x174004804302d2 0x1cc092836880bb 0x7c025805d06c2 0xe5c00582f50086) (w 0x5e420b4025804a 0x3a40fe404b87f6 0x26402580cf020e 0xe1a025c009012e)))))))) (q (q (q (q (q (q (q (w 0x3a400780b9027a 0x49c0bf805f02a6 0xbd402580090302 0x17607483f2801f) (w 0x12c004817f001e 0x152007c009019e 0x4fc06f80d70ae2 0x12e22a81930b5e)) (q (w 0x19402ac2a50419 0x3c0b6804b06ce 0x3e021801f004a 0x19a012c04b075d) (w 0x67417a8043003e 0x9601282a50012 0x14b2025c0830361 0x1c2001c0030182))) (q (q (w 0x26c23c8211008e 0x13c400a8099012a 0xc0678119083a 0x4fa00ac009033a) (w 0xfc07780c107aa 0x7a404a8230807f 0x60402384250a76 0x1c040805b09fa)) (q (w 0x1d2023c00901b6 0x13f40c781830322 0x16c29b80090206 0x11c09f81d5000e) (w 0x12c0128015007e 0x3c1b18009033a 0xcc0308008802b 0x6741c282f5003e)))) (q (q (q (w 0x240348015001e 0xec22e400f8086 0xe1c0a7836e802b 0xe5c0a483a5072e) (w 0x9ac0d14025803e 0xfe02880f30abe 0x15a023c0ab06fd 0x11c025c2f50342)) (q (w 0x24c19740478086 0xfc1c28019012a 0xbd4021800f003e 0x5540f94019808e) (w 0xe941b1838706b6 0x11c00c837f014a 0x12200cc043001e 0xeba01fc37f0a82))) (q (q (w 0x6400f811900aa 0xcd2023c04906fe 0x3a42d2801d0146 0xfec0708417056e) (w 0x53405f84430906 0x10c02385410032 0xb640a1810a8033 0xd6404a80930272)) (q (w 0x68400c837f070a 0x66021804701fa 0x16e4012401d822e 0x138c04e40258076) (w 0xe4012803b0152 0x9600c8043003a 0x24c00e803901b9 0x64007803b004a))))) (q (q (q (q (w 0x2b2007c043007e 0x10c025401d8246 0x6405f81ac804b 0x941bf400f801e) (w 0x2c0ba400f801e 0xac00cc38705fa 0xe1a012c415072e 0x9201cc02b05fa)) (q (w 0xd601c803501e2 0x9601a80270049 0x2ec1c3826303c5 0x8240e4824703a6) (w 0xeb40a58307042a 0x7dc144800b0b86 0x35201ac1e703b6 0xe94050856f030a))) (q (q (w 0xdbc1cb802b02c6 0xfc05d8386807f 0x72406381af04ba 0x9b41d7816b047e) (w 0x2c2e1803504d6 0x79c0ed81f7072e 0xc7c00c400b85fe 0x35c0804019875a)) (q (w 0xd613381570512 0xe5a01fc1290a95 0xd24126404383da 0x6a4026812d0022) (w 0x9b406b82d08023 0x4a4010801302e2 0x3c10b852e8027 0x19407f4021817e)))) (q (q (q (w 0x1260328032808f 0x4a403c404b855a 0x169409781fa80a3 0x73414f8031022e) (w 0x1b402ac0510756 0x17e08c850480af 0xe1c17e805701d5 0xa7c019405780ca)) (q (w 0x116032804480c3 0x15c007801f00c1 0x7e032838705fa 0x55417e851f0281) (w 0xe1c1b18059074a 0xd42e1406180ca 0xcc13583af0112 0xaf413583af0222))) (q (q (w 0xe9417e8061001e 0xdfc1598225070e 0x7c004855f0aba 0x1fc2a2401f80ca) (w 0xd60f581c88067 0x2ea030c0bf042d 0x194102406780ca 0x1b6032842c80d3)) (q (w 0xba00dc0650035 0x194065402f80ca 0x19603281aa80e3 0x88a039c2f30091) (w 0x3c028407585de 0x1e6000804880a3 0xdc01481b301e9 0xa606880d9022e)))))) (q (q (q (q (q (w 0xde07080e902fd 0x15441f1805d0661 0x72c03a405d817e 0x22607381c68107) (w 0x24e0c88331016a 0x3341bf409b8296 0xeac09483ad00ba 0x52c0a8824705f2)) (q (w 0x176034855f007a 0x157c1cb80010092 0x5c401a81c0813b 0xc3418580b704da) (w 0xd340a9815d02b6 0x89c11482f90756 0xac1d28225072e 0xed42af836300d2))) (q (q (w 0x157c0008049013a 0x52c0318018806b 0x6410083b48033 0xe1c17e81ec8033) (w 0x76a01ac397006a 0x62a031c19104ea 0x2761f380970186 0x11e40b782f90756)) (q (w 0x1140348035025a 0x1a40968063076a 0xed2031c0350abe 0xbf404d8045808a) (w 0x157c01a8063070e 0xa40af403580d2 0x21c24880bf086e 0xebc0c6825a8053)))) (q (q (q (w 0xa41bf81c50222 0x1741d583b5030e 0xd8c035809f05f2 0x89405283a5072e) (w 0xd4015855f00d2 0x1762af80010092 0xe1c17e8019003d 0x157c034839700ba)) (q (w 0x28403f84788033 0xe1a00fc02b025a 0xc4c00f805d80ce 0x157c00c809b076a) (w 0xa7a00cc03500d2 0x464192401f801e 0xebc1bf83ab075a 0xa9415982af0556))) (q (q (w 0xba00cc0190abe 0x3c0bb402f83ea 0x7c01740198032 0x4a40b68010805f) (w 0x752008c04d0056 0xd605f8129007e 0xbc00883ff0085 0x442e180488023)) (q (w 0xd42c6401187fe 0x44017829f05fe 0xd603f820e8023 0xeaa01fc12900d9) (w 0x1d40e5803f039a 0x18e02c81590b86 0x12414f8083007d 0xe1c0ac805900c6))))) (q (q (q (q (w 0xe1c031804905fe 0x441c8802f0766 0x75c2b0401186c6 0x4422a801d0b7a) (w 0x7e00f8068803b 0x79200dc1870035 0x4a41cb800b0336 0xf4042823b0126)) (q (w 0xeba005c0110296 0x1340c983970036 0x154a017c3b50252 0x4b4044817b01c2) (w 0x16bc0a9834d072e 0xe5a01ec011003a 0x27423c401b8036 0xebc00d816f025a))) (q (q (w 0x7c00583b5007a 0x52c10f403f809e 0xfc1c3404f8022 0x91c026403f85fa) (w 0xf41d7801b04ee 0x2c1da802f075a 0x11200dc01102c2 0xfc00d8167009e)) (q (w 0x2442c6401b803e 0xbc09482fe805f 0xacc028837e805f 0x7401fc2f3007b) (w 0x7c00d802f02ce 0x52c04980788037 0x1141d582f90022 0x7c00ec3ab05f2)))) (q (q (q (w 0x6e00d829f0036 0x16bc0c682150119 0x722016c02d04b6 0xbe12181af03de) (w 0xc2c0cc8171034d 0x662027c0110352 0x160d4804f000a 0x16002815300e1)) (q (w 0xe5c1bf8187005e 0x4a4037804d0122 0xebc00583b502c2 0x27c05280a1005a) (w 0xc9c1cb402f8022 0x12026c3b502c2 0x1340c3837f0476 0xeb401a83970052))) (q (q (w 0xed401683af005e 0x4404f81610016 0x1600d80a1014a 0x440a5819b0019) (w 0xe1c17e8167008a 0x6c03480a1000a 0x1401e82fe800b 0x2e00c801d000b)) (q (w 0x2a006c0470755 0x4a002c005053e 0x3c2e1800100a2 0xac00880390092) (w 0xed2005c00d000a 0x2c00080270626 0xdfa005c0050022 0x118404a82b309e2))))))) (q (q (q (q (w 0xfc13581210376 0x3e00580050022 0xacc1bf81150061 0x2c002802b055a) (w 0x5940f04005801e 0x22c07380e30836 0x14004811b0056 0x2fc030852c8017)) (q (w 0x24032800f803e 0x7fc00a4011800a 0x76422c82bb00b6 0xec277811d00be) (w 0x14004801100fa 0xec0ef4011803e 0x1c02d807b00a6 0x29c0b4800301b2))) (q (q (w 0x14004800f0022 0x4620a80728007 0x44009c01f002d 0x2400180210722) (w 0x2c40024003800a 0x4600183dd0096 0x2400885070405 0x10a008c003000a)) (q (w 0xc1ee80110536 0x2400980248007 0x3da008c0050006 0xe44008800b07f2) (w 0x24001802b015e 0x3c02b4003800a 0x2e00f80050012 0x172007c1630339)))) (q (q (q (w 0x2c007805105e6 0xc00080050012 0x60018001001a 0x62400380810081) (w 0x240a2801f019e 0x26a001c001000a 0x63c0194007803e 0xdec27a82068017)) (q (w 0x3600f8005025a 0x25c047842b0191 0xf6c01b80810132 0x14067800d02d2) (w 0x154011400f828a 0xdc21183af00ee 0x341ed8007068a 0x51400f800f019e))) (w 0x1400480010006 0x400280090016 0x14004800104f2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076594 : (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) p2076594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h79 h84 h86 h90 h95 h109 h111 h123 h128 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2011,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z656 79),(R (R Z2747 u119 119) u125 125),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1158,(R Z3096 u188 188),Z1158,Z1158⟩,⟨(R (R Z1499 u95 95) u125 125),Z4030,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u43 Z2193 43) u47 47) u171 171),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z789,(R u63 Z2808 63),Z789,Z789⟩,⟨(R u86 Z1223 86),(R u63 (R u45 Z3140 45) 63),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u63 Z1562 63),Z4063,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z381,Z2375,Z381,Z381⟩,⟨Z962,(R (R Z2909 u119 119) u128 128),Z962,Z962⟩,⟨(R Z1366 u155 155),(R u63 Z3240 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4158,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2642 u119 119) u123 123),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z3003,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1427,Z3925,Z1427,Z1427⟩,(R u98 Z1841 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2059 u103 103) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z719,Z2753,Z719,Z719⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3119 u123 123) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1516,Z4044,Z1516,Z1516⟩⟩,⟨⟨(R u86 Z276 86),(R u43 Z2232 43),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u79 Z805 79),(R u63 Z2817 63),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1248,Z3220,Z1248,Z1248⟩,⟨(R Z1628 u160 160),Z4076,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨(R u65 Z446 65),Z2499,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2935 u185 185),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1381,(R u63 Z3265 63),Z1381,Z1381⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4166,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z565,Z2652,Z565,Z565⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z3017 u90 90) u114 114),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3938,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2148 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z755 79),(R u86 Z2783 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1191,(R u63 Z3126 63),Z1191,Z1191⟩,⟨(R u86 Z1535 86),Z4048,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨Z300,(R (R Z2270 u107 107) u112 112),Z300,Z300⟩,⟨(R u79 Z811 79),(R u63 Z2824 63),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1280,(R (R Z3225 u125 125) u128 128),Z1280,Z1280⟩,⟨(R Z1632 u160 160),(R (R Z4138 u48 48) u112 112),(R Z1632 u160 160),(R Z1632 u160 160)⟩⟩,⟨⟨Z455,(R (R (R Z2539 u81 81) u97 97) u114 114),Z455,Z455⟩,⟨(R u86 Z1052 86),(R (R Z2960 u123 123) u125 125),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3271 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u98 Z1826 98)⟩,⟨⟨Z612,(R (R Z2696 u84 84) u114 114),Z612,Z612⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u63 Z3025 63),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z1469 u157 157),Z3955,(R Z1469 u157 157),(R Z1469 u157 157)⟩,(R u98 Z1937 98)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z2158 98),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u86 Z2794 86),(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u86 Z1212 86),(R u63 (R u45 Z3136 45) 63),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z1542,Z4059,Z1542,Z1542⟩⟩,⟨⟨Z332,(R (R (R u45 Z2300 45) u47 47) u173 173),Z332,Z332⟩,⟨Z917,(R Z2884 u184 184),Z917,Z917⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 Z3233 63),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4154,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z2619 u179 179),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1063,Z2966,Z1063,Z1063⟩,⟨Z1404,Z3756,Z1404,Z1404⟩,(R u98 Z1837 98)⟩,⟨⟨(R u45 Z628 45),(R Z2722 u181 181),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1151 u151 151),(R u63 (R u43 Z3035 43) 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1490,Z4017,Z1490,Z1490⟩,(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u39 Z2021 39),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z658 79),(R (R Z2748 u119 119) u125 125),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1167,Z3112,Z1167,Z1167⟩,⟨Z1500,Z4034,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u43 Z2195 43) u47 47) u171 171),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z791,(R u63 Z2811 63),Z791,Z791⟩,⟨(R u86 Z1224 86),Z3177,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u63 Z1566 63),Z4064,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z400,(R (R Z2376 u109 109) u112 112),Z400,Z400⟩,⟨Z963,(R (R Z2910 u119 119) u128 128),Z963,Z963⟩,⟨(R Z1367 u155 155),(R u63 Z3243 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R u98 Z1735 98),Z4159,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z546,(R (R Z2645 u119 119) u123 123),Z546,Z546⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z3013 u90 90) u114 114),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1430,(R (R Z3931 u48 48) u112 112),Z1430,Z1430⟩,Z1852⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 (R u43 Z2076 43) 45),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z722,Z2755,Z722,Z722⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3120 u123 123) u128 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u86 Z1528 86),Z4045,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u86 Z281 86),(R u43 Z2233 43),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u79 Z806 79),(R u63 (R u39 Z2820 39) 63),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1273,Z3221,Z1273,Z1273⟩,⟨(R Z1629 u160 160),(R (R Z4135 u48 48) u112 112),(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨(R u65 Z449 65),Z2525,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1023,(R Z2938 u185 185),Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3266 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z1746⟩,⟨⟨Z584,Z2678,Z584,Z584⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u63 Z3019 63),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3944,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z1905⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2151 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u86 Z2788 86),(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1192,(R u63 (R u45 Z3127 45) 63),Z1192,Z1192⟩,⟨Z1536,Z4049,Z1536,Z1536⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z2271 u107 107) u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z815,(R u63 (R u39 Z2826 39) 63),Z815,Z815⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3226 u125 125) u128 128),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1643,(R (R Z4139 u48 48) u112 112),Z1643,Z1643⟩⟩,⟨⟨Z486,Z2594,Z486,Z486⟩,⟨(R u86 Z1053 86),(R (R Z2961 u123 123) u125 125),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1394,(R u63 Z3273 63),Z1394,Z1394⟩,(R u98 Z1827 98)⟩,⟨⟨Z614,(R (R Z2697 u84 84) u114 114),Z614,Z614⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u63 Z3029 63),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z1470 u157 157),Z3956,(R Z1470 u157 157),(R Z1470 u157 157)⟩,(R u98 Z1942 98)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u98 Z2160 98),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u86 Z2795 86),(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1217,(R u63 Z3137 63),Z1217,Z1217⟩,⟨(R u86 Z1546 86),Z4060,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u79 Z334 79),Z2329,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z935,Z2904,Z935,Z935⟩,⟨Z1341,(R u63 Z3234 63),Z1341,Z1341⟩,⟨(R (R Z1655 u95 95) u128 128),Z4155,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z539 79),(R Z2620 u179 179),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1064,Z2992,Z1064,Z1064⟩,⟨Z1406,(R (R Z3909 u48 48) u112 112),Z1406,Z1406⟩,(R u98 Z1838 98)⟩,⟨⟨(R u79 Z645 79),(R Z2726 u181 181),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1153 u151 151),(R u63 Z3036 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4018,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R (R u39 Z1979 39) u47 47) u167 167)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2053,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z712,(R (R Z2750 u119 119) u125 125),Z712,Z712⟩,⟨(R (R Z1177 u95 95) u119 119),Z3117,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1503,Z4035,Z1503,Z1503⟩⟩,⟨⟨Z244,Z2223,Z244,Z244⟩,⟨Z794,(R u63 (R u39 Z2814 39) 63),Z794,Z794⟩,⟨Z1228,(R Z3200 u190 190),Z1228,Z1228⟩,⟨(R u63 Z1568 63),(R (R Z4070 u48 48) u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z403,(R (R Z2377 u109 109) u112 112),Z403,Z403⟩,⟨(R (R Z964 u81 81) u84 84),Z2912,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1369,(R u63 Z3245 63),Z1369,Z1369⟩,⟨(R u98 Z1736 98),Z4161,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2646 u119 119) u123 123),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z3015 u90 90) u114 114),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1439,Z3935,Z1439,Z1439⟩,(R u45 (R u39 Z1866 39) 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z723,Z2781,Z723,Z723⟩,⟨Z1182,(R (R Z3122 u123 123) u128 128),Z1182,Z1182⟩,⟨Z1530,Z4046,Z1530,Z1530⟩⟩,⟨⟨(R u86 Z287 86),Z2265,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u79 Z808 79),(R u63 Z2821 63),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1274,Z3222,Z1274,Z1274⟩,⟨(R Z1630 u160 160),(R (R Z4136 u48 48) u112 112),(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1038,Z2947,Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3268 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u43 (R u39 Z1763 39) 43)⟩,⟨⟨Z594,Z2681,Z594,Z594⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u63 Z3023 63),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3945,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u98 Z1932 98)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z2154 98),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u86 Z2789 86),(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨(R u86 Z1210 86),(R u63 Z3128 63),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u86 Z1540 86),Z4050,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R u45 Z2297 45) u47 47) u173 173),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z829 u112 112),(R Z2881 u184 184),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z3227 u125 125) u128 128),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z1644,(R (R Z4140 u48 48) u112 112),Z1644,Z1644⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z2615 u179 179),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u86 Z1057 86),(R (R Z2964 u123 123) u125 125),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1400,Z3495,Z1400,Z1400⟩,(R u98 Z1828 98)⟩,⟨⟨Z616,(R (R Z2699 u84 84) u114 114),Z616,Z616⟩,⟨(R u86 Z1126 86),(R u63 (R u43 Z3030 43) 63),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1473 u157 157),Z3957,(R Z1473 u157 157),(R Z1473 u157 157)⟩,(R u98 Z1943 98)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u98 Z2163 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R u86 Z2799 86),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1218,(R u63 (R u45 Z3138 45) 63),Z1218,Z1218⟩,⟨(R u63 Z1557 63),Z4061,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u79 Z340 79),(R u45 Z2339 45),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z960,(R (R Z2906 u119 119) u128 128),Z960,Z960⟩,⟨(R Z1363 u155 155),(R u63 Z3236 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4156,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z541,Z2624,Z541,Z541⟩,⟨Z1065,Z2994,Z1065,Z1065⟩,⟨Z1411,Z3912,Z1411,Z1411⟩,(R u98 Z1839 98)⟩,⟨⟨(R u79 Z646 79),Z2732,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1154 u151 151),(R u63 (R u43 Z3037 43) 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4019,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R u39 Z1982 39) u47 47) u167 167)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2056,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z718,(R (R Z2752 u119 119) u125 125),Z718,Z718⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z3118 u123 123) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1504,(R (R Z4041 u48 48) u112 112),Z1504,Z1504⟩⟩,⟨⟨Z275,(R u43 Z2227 43),Z275,Z275⟩,⟨(R u79 Z804 79),(R u63 Z2815 63),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1235,(R Z3201 u190 190),Z1235,Z1235⟩,⟨(R u63 Z1571 63),Z4075,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z440 65),Z2488,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2933 u185 185),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1370,(R (R u63 (R Z3247 u47 47) 63) u191 191),Z1370,Z1370⟩,⟨(R u98 Z1739 98),Z4165,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z555 79),Z2647,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z3016 u90 90) u114 114),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3936,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R (R Z1899 u97 97) u103 103) u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2145 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2782,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1190,(R u63 Z3125 63),Z1190,Z1190⟩,⟨(R u86 Z1534 86),Z4047,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R Z295 u66 66),Z2269,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u79 Z809 79),(R u63 (R u39 Z2823 39) 63),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1277,(R (R Z3224 u125 125) u128 128),Z1277,Z1277⟩,⟨(R Z1631 u160 160),(R (R Z4137 u48 48) u112 112),(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1051 86),(R (R Z2959 u123 123) u125 125),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3269 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R (R Z1794 u97 97) u103 103) u107 107)⟩,⟨⟨Z599,Z2690,Z599,Z599⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u63 (R u43 Z3024 43) 63),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1447,(R (R Z3952 u48 48) u112 112),Z1447,Z1447⟩,(R u98 Z1936 98)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z2157 98),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2793,(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u86 Z1211 86),(R u63 Z3135 63),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u86 Z1541 86),(R (R Z4056 u48 48) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨Z329,(R (R (R u45 Z2299 45) u47 47) u173 173),Z329,Z329⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R Z2883 u184 184),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u63 Z3232 63),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1649,Z4153,Z1649,Z1649⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z2616 u179 179),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1058 86),Z2965,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1401,Z3639,Z1401,Z1401⟩,(R u98 Z1836 98)⟩,⟨⟨Z618,(R Z2721 u181 181),Z618,Z618⟩,⟨Z1129,(R u63 Z3031 63),Z1129,Z1129⟩,⟨Z1481,Z3960,Z1481,Z1481⟩,(R u98 Z1948 98)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R u43 Z2191 43) u47 47) u171 171),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z777,(R Z2800 u114 114),Z777,Z777⟩,⟨(R u86 Z1222 86),(R u63 Z3139 63),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u63 Z1560 63),Z4062,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u79 Z343 79),Z2374,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z961,(R (R Z2907 u119 119) u128 128),Z961,Z961⟩,⟨(R Z1364 u155 155),(R u63 Z3237 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4157,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z2641 u119 119) u123 123),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1069,Z2997,Z1069,Z1069⟩,⟨Z1426,Z3916,Z1426,Z1426⟩,(R u98 Z1840 98)⟩,⟨⟨(R u79 Z647 79),Z2745,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1155 u151 151),(R Z3094 u188 188),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z4025 u48 48) u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R (R u39 Z1983 39) u47 47) u167 167)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076594 ok2076594)
