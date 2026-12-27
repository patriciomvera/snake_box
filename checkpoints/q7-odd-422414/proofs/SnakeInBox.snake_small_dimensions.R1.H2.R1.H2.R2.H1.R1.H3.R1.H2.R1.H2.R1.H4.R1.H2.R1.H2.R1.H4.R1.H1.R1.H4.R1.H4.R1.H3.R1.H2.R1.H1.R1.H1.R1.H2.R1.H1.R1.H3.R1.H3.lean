import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577541 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1876181) (lf 136904768684216) (lf 1138823)) (node (lf 14429905047) (lf 941365585509941392) (lf 131951059927056) (lf 14429905047)) (node (lf 15637749927) (lf 6376054863) (lf 131954281152576) (lf 15637749927)) (node (lf 531458844581478422) (lf 1925351) (lf 531458844581478422) (lf 531458844581478422))) (node (node (lf 756688309946753158) (lf 14564270279) (lf 16980541660) (lf 756688309946753158)) (node (lf 990879889489035404) (lf 16443449557) (lf 136349643374616) (lf 990879889489035404)) (node (lf 1417357) (lf 1908965) (lf 16913031292) (lf 1417357)) (node (lf 106115288719529) (lf 16174948529) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 13892722831) (lf 8634004080183119200394) (lf 1056893) (lf 13892722831)) (node (lf 12953329821) (lf 8120901719) (lf 105564793733166) (lf 12953329821)) (node (lf 62126769446959) (lf 136904835915945) (lf 15436914790) (lf 62126769446959)) (node (lf 68723570810909) (lf 136905641320629) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 954862087250813074) (lf 114912858300559) (lf 3162467) (lf 954862087250813074)) (node (lf 1876149) (lf 14765670602) (lf 113261912113206) (lf 1876149)) (node (lf 1482899) (lf 1941613) (lf 133057014022256) (lf 1482899)) (node (lf 581699) (lf 7986798647) (lf 581699) (lf 581699)))) (node (node (node (lf 1597579) (lf 118211393167559) (lf 2072701) (lf 1597579)) (node (lf 101715094462613) (lf 133605092925651) (lf 85772107743256) (lf 101715094462613)) (node (lf 15637881001) (lf 576512435524599840) (lf 13825065027) (lf 15637881001)) (node (lf 12282290327) (lf 1892527) (lf 12282290327) (lf 12282290327))) (node (node (lf 1155211) (lf 15638077641) (lf 1056887) (lf 1155211)) (node (lf 10738647182) (lf 4353854988144777773126) (lf 105563585773596) (lf 10738647182)) (node (lf 1433647) (lf 65427989127207) (lf 128656685744206) (lf 1433647)) (node (lf 136901614297257) (lf 4501537042520553046098) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13892706439) (lf 14027432139) (lf 1056881) (lf 13892706439)) (node (lf 88521223381137) (lf 5973286937) (lf 117659421818926) (lf 88521223381137)) (node (lf 106114751783081) (lf 136904835670185) (lf 16242221170) (lf 106114751783081)) (node (lf 4228309039) (lf 9298276040563618513076) (lf 4228309039) (lf 4228309039))) (node (node (lf 10268893331) (lf 936862535504150670) (lf 3187075) (lf 10268893331)) (node (lf 100617059377319) (lf 1810525) (lf 126456051843126) (lf 100617059377319)) (node (lf 1990803) (lf 139104127639757) (lf 138554706460786) (lf 1990803)) (node (lf 1630403) (lf 4722911483303528562776) (lf 1630403) (lf 1630403)))) (node (node (node (lf 10134610055) (lf 118211393151111) (lf 68727731888189) (lf 10134610055)) (node (lf 119309428007063) (lf 16309182611) (lf 13087473688) (lf 119309428007063)) (node (lf 1417355) (lf 63229100089443) (lf 15435874371) (lf 1417355)) (node (lf 66524816023607) (lf 576522881959002192) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 918828891648401546) (lf 1663051) (lf 1007711) (lf 918828891648401546)) (node (lf 2214830097) (lf 119311441748119) (lf 15369207836) (lf 2214830097)) (node (lf 34088014888974) (lf 128108608643271) (lf 138552290541646) (lf 34088014888974)) (node (lf 136901614280857) (lf 16309313747) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 97316511015053) (lf 15906513101) (lf 3309861) (lf 97316511015053)) (node (lf 864779649611399312) (lf 136903762043081) (lf 128654538260526) (lf 864779649611399312)) (node (lf 132503030833297) (lf 1925227) (lf 131956831289446) (lf 132503030833297)) (node (lf 4722659250934311747616) (lf 8121147507) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 12282175639) (lf 5436465169) (lf 100065222246416) (lf 12282175639)) (node (lf 127005875364007) (lf 16980353237) (lf 136351656640566) (lf 127005875364007)) (node (lf 1482901) (lf 132507057627309) (lf 1482901) (lf 1482901)) (node (lf 11953940565911115726914) (lf 136905641238745) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 13355901063) (lf 8486466157489704943750) (lf 4722929499900524331068) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 14564368595) (lf 126454038577176) (lf 7969822190145161576584)) (node (lf 1925259) (lf 827491) (lf 16107724912) (lf 1925259)) (node (lf 66524816023577) (lf 16175177961) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 113809185431691) (lf 13758980235) (lf 778303) (lf 113809185431691)) (node (lf 4362346521) (lf 118761685926038) (lf 136349911810076) (lf 4362346521)) (node (lf 11745419407) (lf 66528037642343) (lf 131955757547606) (lf 11745419407)) (node (lf 7084382990303170461848) (lf 68727597867093) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 14161191059) (lf 423382350740144198) (lf 3293509) (lf 14161191059)) (node (lf 1482921) (lf 136903761928345) (lf 138550143057966) (lf 1482921)) (node (lf 132504104607889) (lf 1941739) (lf 131957099724906) (lf 132504104607889)) (node (lf 12953518256) (lf 7986896999) (lf 12953518256) (lf 12953518256))) (node (node (lf 14429642899) (lf 7583965201) (lf 117657408552976) (lf 14429642899)) (node (lf 1035927981531652230) (lf 16980353181) (lf 117660629778496) (lf 1035927981531652230)) (node (lf 1499191) (lf 1974507) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 136905574121688) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1204359) (lf 1026937276964864194) (lf 8389615731) (lf 1204359)) (node (lf 118209782145159) (lf 1728595) (lf 133050571571216) (lf 118209782145159)) (node (lf 12416589993) (lf 576512435524665424) (lf 133053792796736) (lf 12416589993)) (node (lf 12416639143) (lf 1925327) (lf 12416639143) (lf 12416639143))) (node (node (lf 900812294652502150) (lf 15638012103) (lf 16980476124) (lf 900812294652502150)) (node (lf 10805764239) (lf 16443482325) (lf 138548666662936) (lf 10805764239)) (node (lf 1941677) (lf 1941733) (lf 117661569302606) (lf 1941677)) (node (lf 106115288719513) (lf 132507057856721) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11745222795) (lf 6241755211) (lf 8658034801) (lf 11745222795)) (node (lf 10805780625) (lf 5973401625) (lf 11677491246) (lf 10805780625)) (node (lf 62125695688721) (lf 136905372803273) (lf 15705350250) (lf 62125695688721)) (node (lf 68723570745373) (lf 139104664576213) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 954862087519248530) (lf 13893198023) (lf 3244397) (lf 954862087519248530)) (node (lf 125356406571176) (lf 1802450) (lf 117659958689846) (lf 125356406571176)) (node (lf 1990837) (lf 68727060930667) (lf 136355548954736) (lf 1990837)) (node (lf 614467) (lf 7986667575) (lf 614467) (lf 614467)))) (node (node (node (lf 1597587) (lf 127008023060679) (lf 68727732084829) (lf 1597587)) (node (lf 88520954929289) (lf 16309199059) (lf 95667712540696) (lf 88520954929289)) (node (lf 15637749897) (lf 576512435256164384) (lf 13826023502) (lf 15637749897)) (node (lf 101167352037526) (lf 1695919) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1171595) (lf 15638143177) (lf 1056863) (lf 1171595)) (node (lf 1228942) (lf 4353854988144777773078) (lf 13087506460) (lf 1228942)) (node (lf 34088082071590) (lf 531481937547378758) (lf 131955220676686) (lf 34088082071590)) (node (lf 136901614297241) (lf 549504033510809682) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13892968591) (lf 14832738507) (lf 8657969217) (lf 13892968591)) (node (lf 106113677893785) (lf 8120901657) (lf 11677769774) (lf 106113677893785)) (node (lf 106114751783057) (lf 8855486620552901755048) (lf 16644874360) (lf 106114751783057)) (node (lf 1432179870104207406) (lf 9150688575524852891828) (lf 1432179870104207406) (lf 1432179870104207406))) (node (node (lf 100615582834835) (lf 1712209) (lf 83572547584016) (lf 100615582834835)) (node (lf 100616656707719) (lf 8389369941) (lf 128655075131446) (lf 100616656707719)) (node (lf 133053122248850) (lf 139104127639725) (lf 138555109113976) (lf 133053122248850)) (node (lf 1663171) (lf 4722911483303528562744) (lf 1663171) (lf 1663171)))) (node (node (node (lf 11208351879) (lf 127008023044231) (lf 68726792364093) (lf 11208351879)) (node (lf 119309428007061) (lf 8929188018558074372242) (lf 113259898847256) (lf 119309428007061)) (node (lf 1925293) (lf 106994141352965631956762658) (lf 15436636262) (lf 1925293)) (node (lf 66524279136281) (lf 576522881959002160) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1171471) (lf 12175328511995280900106) (lf 1007679) (lf 1171471)) (node (lf 4362346525) (lf 119311441649815) (lf 128653330300956) (lf 4362346525)) (node (lf 11879702695) (lf 15638257831) (lf 15369683030) (lf 11879702695)) (node (lf 106115288604825) (lf 134156727894226) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 7674638247921714299016) (lf 15906611405) (lf 3162431) (lf 7674638247921714299016)) (node (lf 811043) (lf 119311441666201) (lf 131953073193006) (lf 811043)) (node (lf 106114751733905) (lf 67627280851043) (lf 133056342933606) (lf 106114751733905)) (node (lf 4722659250934311682080) (lf 8121147495) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 14429659287) (lf 62127843434513) (lf 105562780467216) (lf 14429659287)) (node (lf 127005875298439) (lf 14832803997) (lf 138550679928886) (lf 127005875298439)) (node (lf 2007221) (lf 139104127393965) (lf 2007221) (lf 2007221)) (node (lf 1646787) (lf 136905641238713) (lf 1646787) (lf 1646787)))) (node (node (node (lf 13356032135) (lf 5973352521) (lf 139104664527069) (lf 13356032135)) (node (lf 87971467526284) (lf 14832804051) (lf 128653061865496) (lf 87971467526284)) (node (lf 128654538801290) (lf 893029) (lf 16241279043) (lf 128654538801290)) (node (lf 66524279021593) (lf 16175177937) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 9731956871) (lf 15772278987) (lf 576527830432333886) (lf 9731956871)) (node (lf 4362346513) (lf 118761685827734) (lf 11677319203) (lf 4362346513)) (node (lf 1433743) (lf 62129454243913) (lf 133055269191766) (lf 1433743)) (node (lf 9150418326558640242840) (lf 112434528969722038816768052) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 1237139) (lf 423382350740144142) (lf 3162443) (lf 1237139)) (node (lf 1876137) (lf 977398781112287384) (lf 105565330604086) (lf 1876137)) (node (lf 8855234388183685070992) (lf 15906726091) (lf 133056611369066) (lf 8855234388183685070992)) (node (lf 12953518240) (lf 7986896983) (lf 12953518240) (lf 12953518240))) (node (node (lf 118209782145171) (lf 114912858284177) (lf 15369109520) (lf 118209782145171)) (node (lf 11879653543) (lf 1135028616360984732) (lf 15369502784) (lf 11879653543)) (node (lf 531458844648726566) (lf 1974503) (lf 531458844648726566) (lf 531458844648726566)) (node (lf 1876169) (lf 136905574121656) (lf 1876169) (lf 1876169))))) (node (node (node (node (lf 1597575) (lf 1630279) (lf 8389615723) (lf 1597575)) (node (lf 7896026202252887867526) (lf 12470512450370236071954) (lf 136349106503696) (lf 7896026202252887867526)) (node (lf 15637815465) (lf 423388948413939744) (lf 136352327729216) (lf 15637815465)) (node (lf 12416639127) (lf 1925295) (lf 12416639127) (lf 12416639127))) (node (node (lf 5033287691) (lf 13490512009) (lf 139104597410012) (lf 5033287691)) (node (lf 1310870) (lf 1761367) (lf 95667980976156) (lf 1310870)) (node (lf 11879686285) (lf 2007269) (lf 15369617486) (lf 11879686285)) (node (lf 136902151184567) (lf 1085497268139327664) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13892706443) (lf 6241787981) (lf 1056889) (lf 13892706443)) (node (lf 12953329817) (lf 66526426882073) (lf 13087653934) (lf 12953329817)) (node (lf 62126769446929) (lf 136905372803241) (lf 16108003440) (lf 62126769446929)) (node (lf 4362592311) (lf 139104933028053) (lf 4362592311) (lf 4362592311))) (node (node (lf 1237015) (lf 113813078204559) (lf 3309941) (lf 1237015)) (node (lf 1368103) (lf 1802442) (lf 12214640694) (lf 1368103)) (node (lf 1499283) (lf 110016824868412175078228012) (lf 138554572243056) (lf 1499283)) (node (lf 680003) (lf 2039929) (lf 680003) (lf 680003)))) (node (node (node (lf 106662426919046) (lf 118210990497927) (lf 68727732084797) (lf 106662426919046)) (node (lf 101715631349911) (lf 16309215443) (lf 100065759117336) (lf 101715631349911)) (node (lf 8560118009301034123400) (lf 576511335744536608) (lf 14362894422) (lf 8560118009301034123400)) (node (lf 1515577) (lf 1080992568866095278) (lf 1515577) (lf 1515577))) (node (node (lf 13624270987) (lf 15638012041) (lf 1056831) (lf 13624270987)) (node (lf 1318945) (lf 4353854988144777674774) (lf 113260167282716) (lf 1318945)) (node (lf 34088082071566) (lf 531481937547149350) (lf 133054732320846) (lf 34088082071566)) (node (lf 106115288703129) (lf 549504033443561554) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 7600842263877932630150) (lf 15906480331) (lf 1056833) (lf 7600842263877932630150)) (node (lf 106113677893777) (lf 136903762043093) (lf 15369355310) (lf 106113677893777)) (node (lf 106114751766673) (lf 9150634525732254580904) (lf 16913309820) (lf 106114751766673)) (node (lf 1581121) (lf 9298262528114529304756) (lf 1581121) (lf 1581121))) (node (node (lf 118207768879251) (lf 5436465225) (lf 85771570872336) (lf 118207768879251)) (node (lf 127005875314855) (lf 8389369933) (lf 131953610063926) (lf 127005875314855)) (node (lf 7852236853) (lf 139104396091597) (lf 7852236853) (lf 7852236853)) (node (lf 1728707) (lf 4722911483303528431672) (lf 1728707) (lf 1728707)))) (node (node (node (lf 13355835527) (lf 8486430125394151096454) (lf 4722929499901061333084) (lf 13355835527)) (node (lf 119309428072601) (lf 6241853525) (lf 117657945423896) (lf 119309428072601)) (node (lf 1433739) (lf 1053968771944571074) (lf 15705071722) (lf 1433739)) (node (lf 35737953542169) (lf 576522881958805552) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 43433863553039) (lf 13893214411) (lf 974943) (lf 43433863553039)) (node (lf 35736342700049) (lf 118211661586583) (lf 131951865233436) (lf 35736342700049)) (node (lf 11879702671) (lf 1044962122311188646) (lf 126458199326806) (lf 11879702671)) (node (lf 136902151184553) (lf 2007157) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 5570224147) (lf 14832738445) (lf 3178821) (lf 5570224147)) (node (lf 10773348927599370633250) (lf 136903762043033) (lf 133052584837166) (lf 10773348927599370633250)) (node (lf 132504104607913) (lf 549498535348551754) (lf 136354877866086) (lf 132504104607913)) (node (lf 4722659250934043246624) (lf 8121147479) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 118209782161559) (lf 7583965261) (lf 13087408144) (lf 118209782161559)) (node (lf 819750800968704134) (lf 16980353229) (lf 13087801408) (lf 819750800968704134)) (node (lf 12416622741) (lf 8855504637150434525356) (lf 12416622741) (lf 12416622741)) (node (lf 1679555) (lf 136905641107641) (lf 1679555) (lf 1679555)))) (node (node (node (lf 92919001391241) (lf 7047159881) (lf 139104597410012) (lf 92919001391241)) (node (lf 120957017759884) (lf 16443416787) (lf 131951596797976) (lf 120957017759884)) (node (lf 7315365933) (lf 958565) (lf 16241942642) (lf 7315365933)) (node (lf 106115288719541) (lf 16175177905) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 113809185431687) (lf 13893197963) (lf 8658067577) (lf 113809185431687)) (node (lf 10805813401) (lf 118211594469526) (lf 16241279011) (lf 10805813401)) (node (lf 1450033) (lf 136905372803303) (lf 136353804124246) (lf 1450033)) (node (lf 9150449853405299277976) (lf 139104933028083) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 14161207443) (lf 423382350740111374) (lf 3162451) (lf 14161207443)) (node (lf 1482925) (lf 1117012018828214424) (lf 12214362166) (lf 1482925)) (node (lf 1499317) (lf 15772442827) (lf 136355146301546) (lf 1499317)) (node (lf 12953452704) (lf 7986896951) (lf 12953452704) (lf 12953452704))) (node (node (lf 12282159239) (lf 132505178579089) (lf 126453501706256) (lf 12282159239)) (node (lf 12416524455) (lf 778327) (lf 126456722931776) (lf 12416524455)) (node (lf 531458844648726550) (lf 1974479) (lf 531458844648726550) (lf 531458844648726550)) (node (lf 1745101) (lf 136905573990584) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1204363) (lf 56630687948871) (lf 8255332459) (lf 1204363)) (node (lf 48932092846103) (lf 14430150867) (lf 138548129792016) (lf 48932092846103)) (node (lf 12416524425) (lf 576512435524665376) (lf 138551351017536) (lf 12416524425)) (node (lf 101717107859607) (lf 1892559) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 9597722763) (lf 14564335817) (lf 1056891) (lf 9597722763)) (node (lf 1310862) (lf 48934106488855) (lf 100066027552796) (lf 1310862)) (node (lf 15906250925) (lf 1892455) (lf 126457662455886) (lf 15906250925)) (node (lf 101717107875993) (lf 1990771) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 11745222791) (lf 7315628109) (lf 8658034753) (lf 11745222791)) (node (lf 12953329809) (lf 5973385241) (lf 113261375242286) (lf 12953329809)) (node (lf 106114751783085) (lf 132506789159081) (lf 16241279077) (lf 106114751783085)) (node (lf 4362592303) (lf 139104933028021) (lf 4362592303) (lf 4362592303))) (node (node (lf 47832447000599) (lf 13893197967) (lf 3252619) (lf 47832447000599)) (node (lf 56628540203047) (lf 1720522) (lf 15369420854) (lf 56628540203047)) (node (lf 1990839) (lf 139104396091627) (lf 136355683172466) (lf 1990839)) (node (lf 811075) (lf 66527500640313) (lf 811075) (lf 811075)))) (node (node (node (lf 10134560903) (lf 127008023109831) (lf 68727732019293) (lf 10134560903)) (node (lf 119307817394327) (lf 14430134419) (lf 105563317338136) (lf 119307817394327)) (node (lf 1433773) (lf 1859683) (lf 1876163) (lf 1433773)) (node (lf 35737953558553) (lf 1974385) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1663115) (lf 8560262142083443769480) (lf 1007735) (lf 1663115)) (node (lf 2214830105) (lf 4353854987594686316566) (lf 117658213859356) (lf 2214830105)) (node (lf 279249568330465294) (lf 531481387455791142) (lf 136353267253326) (lf 279249568330465294)) (node (lf 136902151184565) (lf 16443662547) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1187857) (lf 14832771277) (lf 3178789) (lf 1187857)) (node (lf 106113677861009) (lf 119311441764505) (lf 126455514972206) (lf 106113677861009)) (node (lf 132504104607917) (lf 9150666052578913616040) (lf 128658296356966) (lf 132504104607917)) (node (lf 35738222010417) (lf 9298276040562678857908) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 10268893319) (lf 7583965263) (lf 95667175669776) (lf 10268893319)) (node (lf 100617059360903) (lf 8389369885) (lf 133053121708086) (lf 100617059360903)) (node (lf 1515701) (lf 139104396091565) (lf 1515701) (lf 1515701)) (node (lf 1859779) (lf 4722911483302723125304) (lf 1859779) (lf 1859779)))) (node (node (node (lf 11208417415) (lf 8486466154191170060422) (lf 4722929499901061201980) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 7852466261) (lf 15369175064) (lf 7969822186296669536392)) (node (lf 1925295) (lf 1089999767986790594) (lf 16107044931) (lf 1925295)) (node (lf 35737953443865) (lf 576522881690370096) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 9731956875) (lf 15772262603) (lf 974911) (lf 9731956875)) (node (lf 2214797329) (lf 118761685926086) (lf 133051376877596) (lf 2214797329)) (node (lf 1450159) (lf 1908841) (lf 128657222615126) (lf 1450159)) (node (lf 136902151184537) (lf 68727597867123) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 1220755) (lf 1695823) (lf 3227973) (lf 1220755)) (node (lf 1417385) (lf 136903762026649) (lf 136351119769646) (lf 1417385)) (node (lf 132503030800529) (lf 67077457928290) (lf 138553901154406) (lf 132503030800529)) (node (lf 106115288670369) (lf 8121147447) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 12282159251) (lf 7583965257) (lf 113259361976336) (lf 12282159251)) (node (lf 1035923583082487942) (lf 14832738461) (lf 113262583201856) (lf 1035923583082487942)) (node (lf 16443187381) (lf 9298226494919463764140) (lf 16443187381) (lf 16443187381)) (node (lf 1679561) (lf 136904835801273) (lf 1679561) (lf 1679561)))) (node (node (node (lf 110512261243017) (lf 14027399367) (lf 16980541676) (lf 110512261243017)) (node (lf 120956816359564) (lf 14832836821) (lf 133051108442136) (lf 120956816359564)) (node (lf 1450157) (lf 1876195) (lf 16644595832) (lf 1450157)) (node (lf 136901614297269) (lf 16175145137) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 11745239183) (lf 15772246155) (lf 8658067569) (lf 11745239183)) (node (lf 10805813393) (lf 1777753) (lf 100067235512366) (lf 10805813393)) (node (lf 35737416622097) (lf 136904835915977) (lf 138552827412566) (lf 35737416622097)) (node (lf 68723839311901) (lf 136905641320661) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1728659) (lf 14027448523) (lf 3318163) (lf 1728659)) (node (lf 1876141) (lf 14832787659) (lf 13087719478) (lf 1876141)) (node (lf 16308953269) (lf 1925323) (lf 138554169589866) (lf 16308953269)) (node (lf 106115221553312) (lf 7986798679) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 14429642887) (lf 132505178546321) (lf 128652524994576) (lf 14429642887)) (node (lf 11342766217) (lf 778319) (lf 128655746220096) (lf 11342766217)) (node (lf 4353710855362368028694) (lf 1974447) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 1876173) (lf 1121530463204868280) (lf 1876173) (lf 1876173))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13022b6c28d056d 0x11ca2b7c143028a 0x15be2b7846f0282 0x15c613782ff04b1) (w 0xcaa2b9c2270405 0x4fc0ea457587a6 0xcbe073832e8aef 0x12722bcc2cb0931)) (q (w 0x15522bdc5630596 0x89c16e45798af2 0x15fe16982028afb 0x160619c83d307d1) (w 0x160e0e381c5097d 0x16162a8827908f9 0x161e0e2819102f5 0x118a2c4c2050551))) (q (q (w 0x7c41b2845708ce 0x115e073812a86cb 0xc2a231c14103a9 0x14d2233c279016e) (w 0x14f22c5c3d307aa 0x162e2c5855507be 0x163626b83d50991 0x163e1ea83e309e1)) (q (w 0x163c29e83d709c5 0xf4c1eb84e88b1f 0x13c41f085548b23 0xb0418545918b22) (w 0xc2c1f383968b27 0x5a400643e783aa 0x165e04080aa8b2b 0x166610f82270575)))) (q (q (q (w 0xf4c21e833907dd 0x1676091841e8b37 0x2922cfc1ad01c5 0x168e26485a180e6) (w 0x322d2c04b014d 0x12c27045a78a1a 0x10c00645a9897e 0x322d5c4bf09be)) (q (w 0x13d400645ad8a42 0x167e0d9859e8b5f 0x15fa2d8c23d09ed 0x11400642cf859e) (w 0x16ce17e84f88aff 0x10722dac2fd0991 0x322dbc323064a 0x64429e45b989be))) (q (q (w 0x13ca2ddc4f909c6 0xbd410145bd87c6 0x138c16084f08b7f 0x3402280a68b83) (w 0x105a2e1c4df09c2 0x14cc07145c58806 0x115622a81f08b8f 0xc8c2e4c325083d)) (q (w 0x38a2cfc59f0b97 0x6cc2cf85cd8a9a 0x10c05345cf835a 0x174e03480a48ba3) (w 0x16ba2eac3bd07f9 0x1142d745d78ba6 0x11402184c68bb3 0x177602180aa8bb7))))) (q (q (q (q (w 0xaf22ecc5d909ed 0x13022efc1e903da 0x136c02585e18392 0x7142d445e389ee) (w 0x2aa2f1c5e3038e 0xf5c28245e58096 0xf6c28145e789b6 0xef41fc45e989f2)) (q (w 0x113422285048bd7 0x17be22284f08bdb 0x85a2f8c14f03b9 0x6fc26c421783d2) (w 0x6fc2af45f3894a 0x131400645f58966 0x17e62ef800c8bef 0x18a2fdc50b0019))) (q (q (w 0x11142aa406382e2 0xc7c19283b282e3 0xf7c1ec853a8bfb 0x112422285628bff) (w 0xc8419283fa8c03 0x132416084d68c07 0x181e1db83ec8c0b 0x6ea304c06702fd)) (q (w 0x292305c0d701ba 0x183e039860d817a 0xfb2308c2830751 0xd8c20a46138596) (w 0x185e12782fa8c2b 0x186603f80790019 0x124a1bbc32306ed 0x13fa30dc4f7018a)))) (q (q (q (w 0x76230ec55d0322 0x64c309461f823e 0x18861b184188c27 0xbea311c19302fd) (w 0x64425046258536 0xbfc2964627831e 0x18ae17f84e08c53 0x14c2316c2ff0a5d)) (q (w 0x39c098462f85fe 0x18ce02480a88c63 0x75231ac2fd0a45 0x50c1cb46378322) (w 0x39c0bd463984f2 0x18f61da841c8c77 0x16fa31fc1430259 0xbfc28545bf85e2))) (q (q (w 0x18d617f86348a17 0x18c2320c28f05cd 0x39c09746318872 0xea41b0863c8c87) (w 0x82610485be8c7b 0x1252322c2ff0bf5 0x5e42dd8193018a 0x192614e82928c8f)) (q (w 0xc32325c1a103b1 0xa8c211464d84f2 0x7ac0f682e68c9f 0x194e17f85268ca3) (w 0x6440c982ff0c35 0x11a422e461b8c5a 0x116e234845a88bb 0x1956024804b0bed)))))) (q (q (q (q (q (w 0x120232bc23b05cd 0xfba32cc4d3027e 0x50432c465b858a 0x15bc32c465d8252) (w 0x197e0c985048cb3 0xb9a330c2ff09ed 0xd8c1ca4663851a 0x199e14f82028ccb)) (q (w 0x6e009801b04d1 0x176627b80490bb1 0xed41db83f90a09 0x19ae17f85b08cd3) (w 0x188a336c2110579 0x2aa311c439086a 0xa3c2ec466f84ce 0x19ce06b81bc8ce3))) (q (q (w 0x198233ac24b05c5 0x5dc1e646618cde 0xfaa33bc3f90802 0x19c41734679876e) (w 0x16cc17f86610156 0x19a430985048cc3 0x34417c85070cee 0x80c053822904f6)) (q (w 0xac414d8269049e 0x13ec21a842b056a 0x123c022808109b6 0xb94331850300e6) (w 0x13dc27a86190cd6 0x19ac173866105fe 0x198633084f50c32 0xd52334c23504d1)))) (q (q (q (w 0xcdc20043558c7a 0xce41c9463d831a 0x188e07386228cd7 0xfe41fe81090695) (w 0x19ee21583968ce3 0x16ca33ec23f05cd 0xd8c1c845b38cc2 0x19fe03b80a48cc3)) (q (w 0x6ea340c4910019 0x6ee0ee81db0206 0x4ba341c037014d 0x1a1e23c86858286) (w 0x602344c3bd0839 0x1a2e07384350872 0x14a218ac31f0629 0xbfc263468d85fe))) (q (q (w 0x110422685068d1f 0x1a4e13c830a8d23 0xb9234ac28d0571 0xeca34bc2f5046e) (w 0x1a6614582e30546 0x1a6e1fc810907f9 0x956127825500a5 0xb9a34ec2e9060d)) (q (w 0xf5c30946758cea 0x1a7e1e8843a8c27 0xf2a350c4410875 0x742351c173075e) (w 0x112c21d46a5888e 0x1aa6137825a8d4f 0xfba355c2710615 0xfba356c3390596))))) (q (q (q (q (w 0x30c05446af8332 0xcec13b83908d63 0x1ace03382ac8677 0xab235ac0370d61) (w 0xb2c18346b780ca 0x1aee10382ac8d73 0x134a35ec2ef060d 0xce42ba46bf8b02)) (q (w 0x2aa360c4cf09a6 0x4642ca46c3808a 0x1afe35f84ce8d8b 0xae2363c0ad014d) (w 0x762364c2b70032 0x85415b46cb82aa 0xed420a46cd8d92 0x1b46020846e8d9f))) (q (q (w 0xc0a369c26f0729 0xf7c21d46d5857e 0x94c12682e08daf 0x1b6e10382a88db3) (w 0x131a36ec2fd0551 0x40c0c546df8706 0x1b8e13783028dc3 0x1b52372c33d07f1)) (q (w 0x2e418546e784de 0x1bae17483028dd3 0x80a376c4c50c31 0x1bbe26684c50cea) (w 0xd2a378c5bf0d11 0x1bd620086f38202 0xf3a0f8c45903e1 0x15d21e7c3b302e6)))) (q (q (q (w 0x110c1f44459840e 0x1b421f4c33907a6 0x1b424545758176 0x1b615f82cb0572) (w 0xa94368c0ad0b45 0x19c414f82e08def 0x15c237cc37906ba 0x8c411d84c7040e)) (q (w 0xecc26686f88df7 0xcaa37cc6ef077e 0xde4269432b840e 0x132410385710dfb) (w 0x8c411d84c70d9a 0xa8426784c505c2 0xb8237fc6ef0546 0x1bbc14f83b306ba))) (q (q (w 0xce422c435d8dfe 0x131c36684d30992 0x133c262838306f2 0xecc18786f909ae) (w 0x160a1aec35d0dfe 0xba418444598102 0x1be637d82e68ddf 0x1b6a1aec38106b9)) (q (w 0x1afc26b46db87be 0x1bee102825c8d7f 0x133a37fc18f03a9 0x15c03146d78dae) (w 0x18e19283ca80af 0x8621e5c3250799 0x7b4149421983d2 0x8560f482148527))))))) (q (q (q (q (q (q (w 0xdd21e4c3250791 0x7ac12043758646 0xd2e190834a8483 0xd321a7c321069d) (w 0x73432c434d8642 0x19560228654879b 0x1a8a324c1ed0c91 0x78c1194659864a)) (q (w 0xc7618e83ba8467 0xc4a142c1e50509 0x111430940d381a6 0xeee22484668627) (w 0x1a4a233c6470a79 0x111c2c046138892 0x191e17e82ac8b03 0xc2a351c44d060d))) (q (q (w 0x11241c8470185fe 0x1ab622286ac8e07 0x10ea359c2c30d65 0x111c1f3470587c6) (w 0x1936224864c87cf 0x352227c44f01a9 0x114c0e540d588a2 0x114623484608397)) (q (w 0x7c20e5c4690395 0x79c06941f188be 0x7bc18a40d38632 0xc5e18f83168633) (w 0x32229c29d0cb1 0x1474006445f8a26 0x11a628c800c88c3 0x32255c4ab0019)))) (q (q (q (w 0x145400645138a3e 0x11d623a800c8a3f 0x1aa22c3c3d70b0d 0xf4c356465985fe) (w 0x1ab61f186b28d53 0x7620e7c1cf07d5 0x19c15543eb87e6 0x196e32d848a8d67)) (q (w 0x742383c37b09a5 0xe1c26347098332 0x1c36202843a8e17 0x46a2c6c58d0875) (w 0x8c412d470f8056 0x1ec04185f68e23 0x1c560d281da8e27 0x134238bc3110751))) (q (q (w 0x6d407147198702 0xe4238dc4cd035e 0x1dc2fb471d86c2 0xa74210471f80fa) (w 0x1c8e1da83a88e43 0x133a131c263056d 0xec05447258702 0x1ca61db83e88e4f)) (q (w 0xaa2395c387099d 0xdf4263472d8506 0x1cc60c681d48e5f 0x2a2399c37b099d) (w 0xf1421040a980fa 0x1cde1e2841c8e6b 0x38a39cc0150579 0x1b8c269473b899a))))) (q (q (q (q (w 0x1cfe03982b88e7b 0x77237bc6f70915 0x1304237815982b2 0x1d0605680b9016e) (w 0x1cea37bc0b90ded 0x1cc15d4743835a 0xf0c14483b28e8b 0x1d1e03a82ba8513)) (q (w 0x90e122824304b1 0xaa415680550509 0x916126824080ab 0x108a142c6050615) (w 0x9411942ad86ce 0xb8a012c25d04b2 0xf4426a8233851a 0x163417484d70876))) (q (q (w 0x1cf41e9873284b3 0x96626b843b04b2 0x18522c6c23f0cc5 0x1d434a4615876e) (w 0xf5c1e884bf09aa 0x1814165848b0876 0x96626b8259057e 0xb92399c2e905c5)) (q (w 0x101c38c4749847e 0x1d2e1bc84d08e33 0x15c04b474d880e 0xb94019871080af) (w 0x9bc18540978156 0x1d3e12684228e23 0x101426c82e50482 0xbc172475189a2)))) (q (q (q (w 0xe0412b87510ea7 0xebc210475184b2 0x18141bd873c8eab 0x2923a8c75105d2) (w 0xc1c056842f0d6e 0x133c17182e9040e 0x96426486050ea2 0x1d4426782070e5a)) (q (w 0x18142648259085e 0x9bc38e84228d6f 0x135c26984cf0672 0x101c26882ad0e32) (w 0x96426a840309b2 0x1c6610982ba855b 0xab23a8c26f0df9 0x1352156c6b70466))) (q (q (w 0x1baa3a6c2590e9a 0xc22375c4d304de 0x1bac165848b0da2 0xa943a684d304de) (w 0x135c35b82ad05d2 0x1364202874a8da3 0x122c3a083068dd7 0x1d0617482b705a6)) (q (w 0x16543a5c02f0cc5 0xafc3a0474d841a 0x1bac2df874d056e 0x1bae14684cd098a) (w 0xb4c24581930d51 0xc3c3608205056e 0xe040fc84cf079e 0x101425f84d106ba)))))) (q (q (q (q (q (w 0x135c26684d902ce 0xada169c4d3051a 0xc3e13782e90daa 0x1b041c8835309a1) (w 0x1b42fb8663047e 0x82c26783390e7a 0x16fc1878205041a 0x1bac269826f05a6)) (q (w 0xab417486d1051a 0x96426b84cd098a 0x17c149406d8d6e 0xab614183aa84b3) (w 0x1c169c24105c9 0xc22187c2e30526 0xbcc101435385de 0x1fc38c42f385ee))) (q (q (w 0x133c1ec843a8d6f 0x1b4613783088d83 0x122c01b80b708dd 0x2942d180a70dda) (w 0x115236ac0ad0992 0xaea012c02508b6 0x6940ec420d841a 0x1324161848a88b7)) (q (w 0xdc2fb807900d2 0x1bae05280a70022 0xd52376c36d0839 0xb8c17282830462) (w 0x134c1bd86c086ab 0x20404b473d84de 0xf6c1ee84c9097e 0x135439e84d50876)))) (q (q (q (w 0x1cf61378706812f 0x10ec1ed86d50ddd 0x135404b86c10e7a 0x1b061af82e4812f) (w 0x2ac15d80330df5 0x2c4375846e8ddf 0x12941848303015a 0x1b0417482f90ea2)) (q (w 0x100c20384d909a2 0x80a04bc4d5012e 0x1c62360c2d1059a 0xb5c10146eb8106) (w 0xa8c33b42d785b2 0xa7c12785728df7 0x7e41a186768ae7 0x1d061e583fc8e7b))) (q (q (w 0x3d23a6c1b70801 0xcd400b80fd030e 0xdcc21140178576 0x82c00b840081fb) (w 0x61e1b58422802f 0xdce0fc82290ced 0x2623abc1a90801 0x3641e54099803a)) (q (w 0x9bc33047598696 0x1c92330c33d09a6 0xd723adc4c907be 0xf7c26482d1051a) (w 0x1b404b8381099e 0x1d7e11182b68ebb 0x133c38983e1097d 0xa342c683810572))))) (q (q (q (q (w 0x1c4e04b875d0eb6 0x1c0e13783630e05 0xe923adc0b90d45 0x107a0a8c37102a2) (w 0xc521b8c26f0e3a 0x1c0c1d984d3067a 0x1344262833707e2 0xecc1bd83148e07)) (q (w 0x55c0a8873a8e3b 0x9ac13883a508de 0x134c38e83c10606 0x1b6415f87030dc6) (w 0x1314266806d0d82 0x1a220a8c097051a 0x54426c86e385ea 0x131414686c10db2))) (q (q (w 0x54604b806d099a 0x133c373c6e70e0d 0x1c4c0a884c907be 0x12fc0b3809682a3) (w 0xba411984c907c6 0x1b020a8c09702a2 0x108236cc28d0db2 0x19843664703877a)) (q (w 0x95c26283370446 0x1c7615b84d909a2 0x8cc17486cf07f1 0x80a367c4d906c6) (w 0x61425f475d849e 0x10041bd84cf07c2 0xae438e86cf09a6 0x1b3e268842f051a)))) (q (q (q (w 0x122c26082c30dd1 0x1982374c1ab034a 0x1986267806d066e 0x9bc20086e900d9) (w 0xf7c1f184bf0cc2 0x1b404b86cf0992 0x133c38384d109b2 0x25c36784c907be)) (q (w 0x1d7c2df466180da 0x13342628233051a 0xcfc2df84208d9f 0x1b3c26483df099e) (w 0x54433083bd07f2 0x25c26684c50e26 0x1c34268415180da 0xa34168835d0cc3))) (q (q (w 0xd7604b815100da 0xafc0a8872d0df1 0x13241c084cf040e 0x136433086fd06ba) (w 0x54421d435d82a2 0x1ba617484208d9f 0xef415f87510606 0x1be604b835d00da)) (q (w 0x1b6636086d90dc5 0xd741de86e90dcd 0xeca371c06d012e 0x133c18a82070e5a) (w 0x1be436c84c90dc6 0x131415f835d077a 0x5440368097099a 0xd76103872482a3)))))))) (q (q (q (q (q (q (q (w 0xa342c686c90b29 0x1b1c184458d898a 0xd74137825d0066 0x1014268858d0992) (w 0x25c0a886cf09b2 0x136420284d10dfa 0xcec392458d8d9e 0x134426184cb004a)) (q (w 0xbb4175840f04de 0xba411984c906ba 0x136420284d10b1a 0x134437e80970d9e) (w 0x9626c86cf080a 0xef41fc833706e1 0x1b4012809702a2 0xcee1b7841e85db))) (q (q (w 0x16fc101836d0d11 0xc541d9835d8516 0x134c19e834306f2 0xfe426684c505da) (w 0x25c0a88025077a 0x304252402580da 0x25e01286de80db 0x11bc0a8c041014d)) (q (w 0xdc605680b705db 0x80a207c2a50da9 0xe42fb458d853a 0xf1410146cf807a) (w 0x131c1ec872a8dab 0x9438546df804a 0x1ace16186b28dc7 0x80a373c7350405)))) (q (q (q (w 0x10ea374c5bf0e6e 0x135426884070dbe 0x9e405883088dbf 0x131c1c186de8df3) (w 0x15d436346df804a 0x109622984248aeb 0xc722e2c3b70b89 0x1b5a18ec1f108ca)) (q (w 0xc1c20784c9070e 0x136404b84d1080a 0xc1a232c025098e 0xb7c210440f881e) (w 0x162413446c7877a 0xa0c02f86cf0d8e 0x133c18a83df0766 0x9ac13c846f0dc6))) (q (q (w 0x25c20784c90606 0x131426b8465077a 0x134c36f8025098e 0x11440698356862b) (w 0x9d413b83b908aa 0x10141b18303082a 0x132c193838109a2 0x136426983a70986)) (q (w 0x1982069c6df062a 0x133c1e98277812e 0x34e18a84d901a6 0x76c0ee814d0b9d) (w 0x122c23785750982 0xc0c056837104f2 0x131c0698409060e 0xc72069c4d3004a))))) (q (q (q (q (w 0x105413a816d052e 0xefc1d9416d8832 0x1bdc38a84c0852f 0x86c0b64315815a) (w 0x13441b183150612 0xf7c25f84c90706 0x130c265842f07c2 0x133c26b84d3074e)) (q (w 0x131c26c86e304ee 0x5b606986df004a 0x1a6c0b7859d0e75 0x135c0b683bd07fa) (w 0x5b606982bf0dbe 0x133c25f820f0e8d 0x136210dc3d307ae 0xb2c245821b04ee))) (q (q (w 0x131c15f83e50c0a 0x86e0b680d3004a 0x13142b682090465 0xf94302821b099a) (w 0x131c06982bf02da 0x1cba069c6df004a 0x34e069816d804a 0x1082104c0c103b9)) (q (w 0x5343a1421b8786 0xc761888356862b 0x134426983630806 0x9426380970e56) (w 0x25e0b684d909aa 0x25c0b6c2e90465 0xf7c13b409781a6 0x25c26486e3099e)))) (q (q (q (w 0xef435f409789b2 0x7f41ba4233876a 0x1b7c0b680d284ef 0xd5e309846e82db) (w 0x10821b8c7030c09 0x1b8c1b8837d0466 0x131c04b86df02da 0x9606982e9004a)) (q (w 0x1d1204bc3150915 0x185426840d3859e 0x8ce1e383fc82db 0xfc41018253083d) (w 0xa7c26684c50456 0x10841b686d4859f 0x133426283430846 0x107c1518202862b))) (q (q (w 0x8a41d18315049e 0x107a1b8c4cd098a 0xe8e1cc839f07d6 0x1c6c39d83c707f5) (w 0x7621dcc14f02aa 0xe941dc836f0e36 0xc5618a83b98772 0x130418a82cf0771)) (q (w 0x134c22284d7089a 0xb3e22084d90892 0x80c18ac29905c5 0xa0c38b43c386da) (w 0xed417084cf09a2 0x9241bd837909aa 0xf0c3748689083a 0x136416782270ae6)))))) (q (q (q (q (q (w 0x112422084d709a6 0x109c26684c5088a 0xee2167c0250852 0x135c26984d90746) (w 0x111422484410982 0x13621d1c025089a 0x10021dcc0250882 0xdc4211836f0e36)) (q (w 0x87c30882b68787 0xb0c18243eb89aa 0x135418883eb0992 0xed41de84cf09a2) (w 0xfe4245837b06f2 0x9ac21484270e9a 0x129405882e906e2 0x16fc13f846f05f2))) (q (q (w 0xb3c22684c10786 0xe8c26284cd0772 0xc16012844909a6 0x94182844509ad) (w 0xc16093841e804b 0xf2a1b8c6bd0949 0xee61fd83a38542 0xd5a1e1c2ef082d)) (q (w 0xdc405683f1819a 0x10260568025085a 0x103e26982bf03b6 0x122c17480930141) (w 0x11bc13c83bb0606 0x5bc39d814d024a 0x77408182bf085a 0x25c2374093804a)))) (q (q (q (w 0xbbc18380b1015e 0x7740818093094a 0x24e15f8025085a 0xfc204bc42d0b89) (w 0xdc404980ad057e 0x942168093015a 0x1364269840f057e 0x11bc13c83088127)) (q (w 0xdc621683068143 0x9421680c70141 0x76c26980a1815a 0x135c165840887e3) (w 0x47c0ad81050802 0x334065848b03b2 0x76c1f882ef094a 0x24e04984d909a6))) (q (q (w 0x9bc13c82ed098d 0x32e012842d0606 0xbb638d81250139 0x274092805102b5) (w 0x12940ee8103014e 0x134c06582e905de 0x9e405b8308813b 0x6dc0a6848b08de)) (q (w 0x32e012842d0e36 0xb2c16085a30915 0xbb4252412589ae 0x77406582e905de) (w 0x276269809d024a 0x27405082ef00d9 0x1b626c84d30126 0xb92049c2110575))))) (q (q (q (q (w 0x994173409d8d3a 0x13c2050c28f057a 0x9bc1f340cb8332 0xbb60a083e6824b) (w 0x170416580730919 0xbf418543f189e2 0x101431044098586 0x105e0a081d2881f)) (q (w 0x11c220cc4e701c5 0xa641d9445184e2 0x1a405544658542 0x16260a681dc8aeb) (w 0xc0a2d1c44d0875 0x1142181c4310892 0x114625f85a9007e 0x10622d4c441060d))) (q (q (w 0x8ba2e2c1ad0366 0xb9c120826504c2 0x98617185bf05ea 0x996108803d04d1) (w 0x4ba2e7c5bf05c5 0x10d41aa461181ca 0x1bec1fc43558862 0x19dc3ac86708c2b)) (q (w 0x19860b9816a8c43 0x3233bc72307f1 0xb8a35fc05b0022 0x10d41d646c7853e) (w 0xa02367c2830862 0x1b1c10142498492 0x1b5603c80aa8d8f 0x10e4215818f03a1)))) (q (q (q (w 0x1b7e0c7817c8daf 0x1d72371c05b0019 0x1bde17382e50536 0x191437dc0790149) (w 0x18d40538043008e 0x1c1e11082148dfb 0xa3c385c2bd0572 0x11c05186450e1b)) (q (w 0x1bf431a83890086 0x1fc05546fd8716 0x148c38ec0470e27 0x17ea391c2fd05fe) (w 0x1bf436a8725822a 0x1c8c17e82ff0a46 0x10d421c86de8dfb 0x1c8e332862e8dbf))) (q (q (w 0x1932363c6750d8d 0x3c40c5464d8596 0x1bf61c586fc81e3 0xaea395c09501a1) (w 0x1cb6108866d0532 0x1cbe21a843902fd 0x1912054c0490151 0x442bf47358056)) (q (w 0x17ea39bc0a50aff 0xb9c02e87370056 0x294008865105fe 0x148c03c86448e6f) (w 0x4439b8267005a 0x1cde17f82fd014a 0x1d0e24a80790d01 0x1cba39bc737014d))))))) (q (q (q (q (q (q (w 0x82c101472f81ce 0x1d1e19b83928e8b 0x180c2a5474d8802 0x100419b867a8ea3) (w 0x6341868279057e 0x19ee13c842b0e5e 0x10ac33d866509a1 0x185233dc38304f2)) (q (w 0xcdc17382e50562 0x8f41b186630722 0x50c26685f709a2 0x1bf421583830cf6) (w 0x1e40328737015a 0x120a1c8c27900fe 0x11fc3318363063a 0x31c23a8383047a))) (q (q (w 0x18560a086fe863b 0x10e4215831d0b66 0x1b5a18ec0ad0862 0x31c05f85b30be6) (w 0x1bf41c8831d08de 0x1fc03c8737015a 0xe44345848a8723 0xe4603980650dfa)) (q (w 0x10ac18e81430dfd 0x16cc2fb80ad0872 0x8f434084ab0182 0xe4417482ef05ca) (w 0x1cc03c87370dfa 0x9a218ec0ab00fe 0xb9c15a82870c2e 0x18542d980c10723)))) (q (q (q (w 0x128c255c23d05ca 0x10e421585ad09b2 0x1e439b80ad0dfa 0x185e055807f00e6) (w 0x144c25084ab09ad 0x2b437e84390856 0x1fc03980790e6e 0x12ae30b831d0156)) (q (w 0x1a021c8c39105c9 0xe4411e85f70c46 0x19439b86fd0182 0x2ac03f807300f2) (w 0x118c2fb46238956 0x1a2c0b684d48cf7 0x8f433182e505d2 0x16cc31383830cf6))) (q (q (w 0x185c18e84ab0c46 0x19403c807300fe 0x10c421c842b0156 0x5b639b80ad0dfa) (w 0xc7616581990b35 0xa1c13483730c41 0x13c417382b1056a 0x139c193838f063a)) (q (w 0xc76279823d0cc6 0xc742d980c10721 0x1fc2dc848d047a 0x5b439b807900e6) (w 0x13ba0b6c0ab0b2e 0xfc4186431d8cee 0x9a41358229063a 0xa0c15882b50622))))) (q (q (q (q (w 0xb9c27782e90b7e 0x8f4275866305ca 0x1e403f85b90706 0x10ac26f84e70156) (w 0x1cdc0568431086a 0x19da18ec16d0b2e 0xed41f543278622 0x11bc32684d707f2)) (q (w 0x16fc188822904f6 0x133424584d509a2 0x1bf421884350d16 0x1cdc0398065015a) (w 0xad4134838305d2 0x198c17282e70562 0x2418e816d047a 0xc76328800c82db))) (q (q (w 0x5b603c807f02da 0xdce21c842b0c29 0x16ca0b6c16d0155 0x107a1f5c0c10dbe) (w 0xdd41f8c16b02e6 0x93c1f583910222 0xe0c17382b504d2 0x126411e866305ca)) (q (w 0x1fc1c3845f09d2 0x2ac36a806500e6 0x5b41c785970e6e 0x93e073832c82db) (w 0xc32196c14f03b1 0x1bdc11483270af6 0xac415a826904d6 0xb9c2b082e90506)))) (q (q (q (w 0x156411e866305ca 0xdf42a2855108d2 0x10c421a842b0ca2 0x1e403f838700e6) (w 0x1cdc056816d0706 0xbfc292416d8156 0x8ac11182ba861b 0xe4637e838c864f)) (q (w 0xb9a1f5c61b02f9 0x1fc3228431805e 0x12ae0b680ab00f2 0x10e419a833f07d5) (w 0x18ac0328737086a 0xc5c05582b50102 0xa1c1868203051a 0xfae0b6850b0956))) (q (q (w 0xdec0fb83fd069d 0x1a2c329833507d6 0x5cc07a8119062e 0x142c0b580d902de) (w 0x18ac03286fd0d1e 0x1e403f86450102 0xa3405582b50562 0x14aa07ac16d0956)) (q (w 0x18c4315416d85fe 0xae400a870687d7 0x28c36784ab857a 0x194c18880f50e6e) (w 0xcc1f544d18c52 0x3d432986fd0d1e 0x6a4303862c87d7 0x62c0ae818d01c6)))))) (q (q (q (q (q (w 0x5415d82bf07d6 0xac08986450026 0xa3c18684350856 0x1344346862f0c52) (w 0x1cdc05184ab051a 0xbd41aa43eb81ea 0xaec00a873486ab 0xa3c18685df0d82)) (q (w 0x3d439b80a30956 0x1a341888354886b 0x18a432984350d2e 0x1cdc05184ab051a) (w 0x107a1aac3eb01ea 0xe4421ac35908a6 0x28c255835507d6 0x16721c8c73701ea))) (q (q (w 0xde4015811b08a6 0x12ac1f583550722 0x1cdc07a80a30dfa 0x11da1c8c37b06ab) (w 0x82c36343eb85fe 0x12ae2ef82bd0572 0xc9c10586110669 0xc3401984390b7e)) (q (w 0xfac37e868f0286 0xb941c8816d006e 0x198c1aa8381062e 0x3d405185df005a) (w 0xe0434687230e6e 0x1a3c0a183550856 0xdc1f582790dfa 0x82e07a839102da)))) (q (q (q (w 0xc5c1b187470669 0x10ac31783810d1a 0x54009828d0bbe 0x191401d83eb0286) (w 0xc341aa84ab051e 0x3d410587370146 0x1bf4347839102da 0xe463a782e482db)) (q (w 0xcd419382030b7e 0x5400985df062e 0x19140b6838107d7 0x12ac1468287051e) (w 0x28c18683550416 0x320b6c73701ea 0x1cdc05185df0142 0x3d40b68049008a))) (q (q (w 0x28c37e85b48147 0x5b602e80aa81eb 0x82e03e80770b4d 0x4b2186c3870a69) (w 0x3d40a180f50872 0xa6c0b3829286ab 0x82c11e82e705ca 0xdcc271842b80ee)) (q (w 0x30c2d984950156 0xd5423c8041018e 0x28c31a8737015a 0x2aa020c2fd01ea) (w 0x1a2c18643558856 0x2ac032835509c6 0xa4c14d82e4861b 0xdce11e835585ce))))) (q (q (q (q (w 0x134600080070109 0xbf407a830d0c69 0x10605180410066 0xb9207ac20b0155) (w 0x1f4371430d85d2 0xa4a285c18b09bf 0xbf429c459b8536 0x18d2020c0410146)) (q (w 0x10602080a306fa 0x28e101828b0b9d 0x7e417887210b9d 0x4fc0e945b38ca2) (w 0x173e11182168b6b 0x107a10bc221042d 0xb92303c3bd06b2 0x81c12e425584aa))) (q (q (w 0x185e2b7812c8c23 0x4c41e6803304a9 0x14042a880e70256 0x1bc16d425589da) (w 0x95230dc22b00fe 0xc840f682030c2e 0x8ac1a581050216 0x186c055803b0066)) (q (w 0x9212ac3b308ca 0x95612a86178082 0x17862c185e109b5 0x1b140ec823704aa) (w 0x119410183f7022e 0xd2c082832103da 0x1c4211bc3b30456 0x44c07142558892)))) (q (q (q (w 0x25404880a48c37 0xafc36d409185b6 0x188e1f186b28c43 0x18a629a84e90932) (w 0xf841c186b30925 0xb3a315c4e10a46 0x72403642cf8c76 0x138c1f082cf0bc2)) (q (w 0xe0c314862b0c42 0xa3404882d9070a 0x63423282830c0e 0xecc11b83fb0082) (w 0xeca048c3790702 0xc8430d4237851a 0xff434d83f902de 0x52c28140918122))) (q (q (w 0x1524071414b8906 0x119608a800c859f 0x29a310c0c503b9 0x4d631081d7026a) (w 0x1712314c11f0e75 0x4d431481c9023e 0x6cc0d681a30c42 0x107c1518062826b)) (q (w 0x38a310c423035b 0x11c2d7462989f6 0x25e17780968c57 0x15d4006806f0155) (w 0x18b627a81150276 0x19e2317c1350bc2 0x10c31546318672 0x18d613883088c57))))))))) (q (q (q (q (q (q (q (q (w 0x10cc0b383ab0a05 0x13e439f8283086e 0x10b41f682bf0582 0x59c28143ab886e) (w 0x14141d583b70c8b 0x4d40c6862f0356 0x18be02f82e68757 0x193627e820709f1)) (q (w 0x6b61b581ad030d 0x164a329c0c30e4d 0x12c120459384e2 0x1782025c2e70cea) (w 0x19de0b285750276 0x48c327c64f00c5 0x6ac0d386290b3a 0xeac283867702d6))) (q (q (w 0xdfc1ba43ab826a 0x108420f811b04a6 0x5bc1d546778b3a 0x18b40b385e08757) (w 0x2aa1d5c3ab026a 0x164c2d3462d808e 0x11d405285f9015a 0xfc32a85fb0a26)) (q (w 0x10b405580470086 0x6ac1d581c70872 0x10b4142459382ca 0x2b421c86ef0872) (w 0x11bc32a84c704e2 0x29404a80a50186 0xeac0e381650356 0x18ba142c0ab0b26)))) (q (q (q (w 0xcc21c825b0462 0x11c2f184510b56 0x160c0e381350156 0x4d61d581c5050a) (w 0x1a404685ab014d 0x71c09a807100de 0xf2209ac3ab038a 0x9e429542858c9e)) (q (w 0x1aa428043ab84e2 0x12e416584888793 0xd36193834c88a3 0x160e21c842d0d55) (w 0x122c26786a909a5 0xe2c385459389ae 0xb2c1dd45e38712 0xfc02184748c9f))) (q (q (w 0x19d41204655808e 0x12c36a467985ce 0x194438e800d051e 0x13aa025c117022a) (w 0x17e233dc4ff038a 0x7142d5468b8102 0x16ae09480470c56 0x1a3631481c70e75)) (q (w 0x20401b803b0bf1 0xac00a85f88d1f 0x20415e85970d57 0x178402f86b382ca) (w 0xbcc04f46c58096 0x34416880df0242 0xbce09a81bd0d1a 0xba41b8c43906e1))))) (q (q (q (q (w 0x7dc018809f0d8f 0x34415f80ad05ba 0x18417980d70352 0x1aac15d829902de) (w 0x294055802b0d1e 0x178435980810bbe 0xc636281350096 0x69420c81c90e35)) (q (w 0x2aa14cc1b5035e 0xa340b542f3802a 0x6bc0d286ab851e 0x98c12046c58062) (w 0x19d4089802f0d82 0x98e06f865105ce 0x1b3e371804d0155 0x98a179c07f05e5))) (q (q (w 0x12c01882990d8a 0xa660b7816a84c7 0xbc00646c5851a 0x1b1236bc65105ce) (w 0x1b5c006802b0b2e 0x7242dc46c58ca2 0xe0c08d46d78bee 0x1c09a81650c16)) (q (w 0x1ae617786b88db7 0x123425384f109e6 0x4d421c842d0392 0x1b6c02646df815a) (w 0x1b1400380790156 0xc406382630096 0x136435c84d68d8b 0x10e4216848b094a)))) (q (q (q (w 0x2b4131804b026a 0x90235cc0310182 0xbec07182e50226 0xaec16e81f703f6) (w 0x409a828705e6 0x6740d086c500fe 0x98c06086b90dbe 0x1ae436f86b30062)) (q (w 0x1ace13180310182 0x1b6e21b842d07d9 0x1b7c35980490b2d 0xc406082630d72) (w 0x114c33b40318d8a 0xc417982bd086a 0x98c362800100fe 0x98e1ce841e8063))) (q (q (w 0x1b5a1cec07f0149 0xac05344358d16 0xde41bd83188d67 0xe76018839c8d73) (w 0x12c1ce86b30869 0x134a018c0310df6 0x13221cec4ed0392 0x29a21ac4e30392)) (q (w 0xef420f46bf8d7e 0xb0c05683708d8b 0x10d409a81c90916 0x17c32443718062) (w 0x1b5e17184210eaa 0xdc417482ef09b2 0x178406081c9094a 0x1b5c27943718062)))))) (q (q (q (q (q (w 0x129c18382e905de 0xb0c21680ad0182 0x10e42f08371091a 0xdc609a8031086a) (w 0x1afa36bc20709d1 0x29432886bf8d66 0x11bc0e484708dbf 0x94e12983748dfb)) (q (w 0x29437fc05d0cf1 0x1b5e36b86468e0f 0x1c6e27e81c509d1 0x1c7631481c50831) (w 0x11ca390c0670c8d 0x191a391c471038a 0x1c38347278586 0x77e0da81de8e0f))) (q (q (w 0x94e20f82530841 0x16fc211472f82ee 0xff411586f28e6b 0x7e437a473787f6) (w 0xa8639b83cb0542 0x107a1e5c1fd0501 0x1043ad46f5878e 0x6d40ec47478586)) (q (w 0x1d5613f82028e9f 0xfdc084822b069d 0x1104222856a8213 0xfde0d28400869f) (w 0x12823acc2c10ea1 0x12523aec2c10586 0x1d763ae853d0596 0x1d7e24982c30a45)))) (q (q (q (w 0x1b323b0c5f90b4d 0x126a3b1c2b70446 0xb0c24f47658586 0x1da60a283948ecf) (w 0x1d723b5c2070c8d 0xfe23b6c2bf0802 0xc94100832105b6 0x454371476f83f6)) (q (w 0x138c0e284f88ee3 0x1dd622483968ee7 0x10660a681530831 0x1dde034806f0b71) (w 0x1bca18bc1ef062d 0x20410546f38642 0x17160d185c48417 0x19923bbc0710eed))) (q (q (w 0x10fc2074665887e 0x194e0378652881f 0x1cf22d5c5ab0bc1 0x10403641fb83f6) (w 0x3d62cb80f480db 0x6b2368c4490da1 0x17f41e741ad81ba 0x1ab617e86ac879f)) (q (w 0x1bda1aec1ed06b9 0x71430a46f78ca2 0x16ce10085b28c2b 0x1a7a39bc6030e6d) (w 0x1114384443d887a 0xf0e22083c28d3f 0x4b210dc2f10435 0xc041544709838e))))) (q (q (q (q (w 0x1cf6222830a8553 0xfaa3bcc1c708c5 0xbf431143eb8022 0x1b4617f86d08c47) (w 0x185212ac2ff04a9 0x100c21e42ff8896 0xd4e2208352887b 0x1daa30ac0b90d3d)) (q (w 0x112c3bc469f87be 0x1dee09183748ef3 0x1ce23bec60b03b1 0xe2c27047398022) (w 0x1e060ce81d88eff 0x1e0e2988271090d 0x1e1623682710959 0x1e1e0d0819d0e75))) (q (q (w 0x155a154c2070551 0x62a3c4c531040e 0x9bc380478b8022 0x10e421b86ba8f1b) (w 0x155c19c856a8d77 0x1e4603880a48f1f 0x76a3c9c0c103b5 0xcf41fd47958f0e)) (q (w 0x142c077800c8f2f 0x154c19c85668f33 0x1e762a580e28f37 0x142d3820b0bbd) (w 0x191e10286468f3f 0x8a36dc2cb0db5 0x53c22d4023845a 0x1e860aa864a845b)))) (q (q (q (w 0x25e252809709b1 0xcea3d1c36f0845 0x1aea142c36f050a 0x9cc332433b858a) (w 0x1e9e1b183928f4b 0x152c2a483b70a99 0x57407147a981c6 0x120c139852c8f57)) (q (w 0x15941db85608f5b 0x6d40a481d88f5f 0x1b2614686c88f63 0x1be23d9c2ef0da1) (w 0x103a21cc439085a 0x3ac3d5440f837e 0x1cbe06e872e8df3 0x199a3dac3b50db5))) (q (q (w 0xae415e85df0442 0x1ede13786648ccf 0x18a39cc28d0e71 0x9de129862104ee) (w 0x18823c5c0130f15 0x1cca3dcc277024e 0xee41fb47338506 0x62a3ddc3450773)) (q (w 0xe8c20047bd8106 0xe8e0da834107f6 0x1d0a304c1930c11 0x1a023a1c2a500fe) (w 0x38a3dfc07700fa 0x149407147c1892e 0x149c07384e08f87 0x10421383068f8b))))))) (q (q (q (q (q (q (w 0xfec1e380e28f8f 0x7640a7839f0ea2 0xfea3e4c3e50d96 0xdbc07147cb877a) (w 0x1f240da81af0646 0x6bc2e480e28f9b 0x17263e687c9036a 0xa643e7c05f0cf1)) (q (w 0x6941bc837d0222 0x1f342e486c50f92 0x1f2601a852c8b93 0x11aa3e6c3e10aa5) (w 0x38a3e8c0b1015e 0x10421d47d38a82 0x19d433382e28fab 0x8ac2b647d7851a))) (q (q (w 0x89c2b647d98446 0x31c0ee421f843e 0x182607386088fb7 0x1f761ee83e30a75) (w 0x1f7e192832107f1 0x15be32e856f0a01 0x29232ec0dd0ce5 0xa4417146738d7e)) (q (w 0xd9612383648d7f 0x14e23f0c0c10ce5 0xe0429b47e386fe 0x1f9e1c385228fcb) (w 0x1f523f4c75d07d9 0x5bc2e347eb887e 0x7740ed8149028e 0x1fbe1c585228fdb)))) (q (q (q (w 0x11e23f8c37b0a71 0xc5c19a47f38fb6 0x9f43aa47f58702 0x1cdc0b982a084fb) (w 0x1d560bb841e8e6f 0x169a3fbc3d10a75 0xf1c129406b80d6 0x4960a081248ff3)) (q (w 0x19aa3fdc2e90da1 0x111c1e98339039e 0x19ae01a8708839f 0x1c261ea83db0acd) (w 0x156a04fc121013d 0x2422adc4050806 0x1202048c3af0762 0xeae1d5847704de))) (q (q (w 0xc1c13c82c10ac5 0xbbc21c43b18612 0x1ff620284f288ef 0x1ffe1f183df09d1) (w 0xfec14f822b05b5 0xbfc2b0480187fa 0x189c065848c9007 0x189c32f848e8197)) (q (w 0x123c0e3848a8c4f 0x158c1b3855c8cbf 0x118e0c88462900b 0x14b22fec5fd0a91) (w 0x19aa403c529080e 0x644238466b827e 0xd6c1224809890a 0xd42394245805e))))) (q (q (q (q (w 0x101c2a1480b89ee 0x159c2038804901b 0x17dc0e385ae900b 0x2046201853a901f) (w 0x93a409c44d09f1 0x1044352424f840e 0x20560b980e28d4b 0x26240bc3d10a59)) (q (w 0x111c2314099834e 0x1c243fb853c88c7 0x6c41e083fc8e13 0x159420285588363) (w 0x16f62de853e8783 0x1ffc29a83e109c5 0x14d41ed85528fef 0x71c0e945ff8bfe))) (q (q (w 0x206e1a287ca9033 0x41440ec11f01c5 0xf741ec84e8903f 0x20843e684ee9043) (w 0x9dc0aa80e28f9b 0x101c29b48238b96 0x101c2af48258a76 0x15642e4855c904f)) (q (w 0x37412948298abe 0x1e0c35e87849057 0x11042b2482d8616 0x1d402b482f8892) (w 0x36406e815a80af 0x20ce06286de9063 0x20d60f5823f0019 0x38a41bc1f900ad)))) (q (q (q (w 0xb2c29748398a8a 0xb2c235483b8926 0xc2441d8271090a 0x5343ed483d860e) (w 0x20fe2e587aa829b 0x1f4424480b708d9 0x128c165856a8fa3 0x12b417785309083)) (q (w 0x128c161853e9087 0x54c06681de908b 0x20ec137857a908f 0x1262424c3070612) (w 0x10f4167484b8586 0x213e1bd8560909b 0xa120acc0cd02b1 0x209c2b4428581ba))) (q (q (w 0x9e4332455b8ab6 0x3360668588904f 0x1e722c4c1fd05b9 0x154a426c5cd109a) (w 0x159a428c3d107a6 0x9c4241485387b2 0x10f42b048558a5a 0x8b43d548578aca)) (q (w 0x156a116c1a50c06 0x214c2aa485986f2 0xccc1dc485190a2 0xcd2429c1a502ba) (w 0x1d8410987190212 0x60e0b281830222 0x1d0219ac8570ac5 0xee41a581f90456)))))) (q (q (q (q (q (w 0x10ea1a5c1a502ba 0x3643dd471990a2 0xf442b147418342 0x14ba42bc5610f77) (w 0xf642a84817902e 0x149c1ec852c90b7 0x83e10782ba90bb 0x53c1d285990e69)) (q (w 0x177c0af80e306de 0x57e1bd85c9069a 0xb72182c30504a5 0x88615c82bd0442) (w 0x1eaa15ec8570875 0x172c0ec818b01f6 0x16660d080e2869b 0x56a116c7410459))) (q (q (w 0x20c422d45df824e 0x18e619c86388e83 0x156c3a4859b0cf9 0x20de41b82148b37) (w 0x3242bc4030b99 0x1e1242fc1eb047a 0x11423c1c78305de 0x20b441e884105de)) (q (w 0xb0c29c44518fa2 0x9e425a4785893a 0x1d9429b47d188da 0x15441ef85388ecb) (w 0x20f6094838c905b 0x1f4618586bd0fa1 0x1f4424386930ac9 0x122416184ae8d27)))) (q (q (q (w 0xee63a083b88fa3 0x1d0600680f30a15 0x132430c0810149 0xdf42284863805a) (w 0xddc1d248658182 0x121401a852e86ef 0x1f263e4848290cf 0x1f043ce87a90db5)) (q (w 0x8e08580228f83 0x1d0a085c1290add 0x1c43df456f80e6 0x1efe41985e08e87) (w 0x18423cfc0090f3d 0x172414243018602 0x20ce05f86828c23 0x15da1d1c0d90745))) (q (q (w 0x110c31c4577838e 0x166e003859a8c73 0x190a18dc31b06c9 0x72423143658392) (w 0xfb622283ec88c7 0x4c231bc1c50c6d 0xbf41d846438392 0xec60e4818085fb)) (q (w 0x1cda150c6030541 0x30405347378c06 0x1e7e005879e90d3 0x1b7a127c3df049d) (w 0x111c31b437186e2 0x8b40638864888f 0xc0231bc0c502ce 0xb41aa486584e2))))) (q (q (q (q (w 0xf2e0fc83ca90d7 0x17143ce87a90fd1 0x76c0c681a1033a 0x8b41bd885102f2) (w 0x218431b85f102ce 0xe8c3d5422d8c6e 0x18de41a83548b8b 0x18dc1c6885f06a9)) (q (w 0x4040c5807d00ee 0xee430f85c50696 0x59c06280c70ede 0x1a4a080c129045a) (w 0x1d7406380c1015a 0x8b4080834b818a 0xa6c0fe82d28203 0xd2a14dc6790526))) (q (q (w 0x406080822d034a 0x29433f886b09bd 0x404169c651014e 0xc34424410182ce) (w 0x1e2c0068045005a 0x2b4152879f0b2e 0xa821a5c165018a 0x62c0ae834b10a6)) (q (w 0x1241c642a18102 0xac0b281830bf2 0x165c04082a50e1e 0xd2e09483170307) (w 0x6941a5838308a1 0x30406380c50542 0x2040528101045a 0x1882080c1670202)))) (q (q (q (w 0x47c0ae882306b2 0x49c08d422d8202 0x762093c15d0c42 0x10c4285422d845a) (w 0x19241e282db03e6 0x3ec08283fb0802 0x172c30f80e302ca 0x172441881d9018a)) (q (w 0x40409481d9045a 0x48c07141f3818e 0x694150c621045b 0x172c0f981a1033a) (w 0x67430d41f38202 0x77438a81270342 0x172c0f986b303b6 0x1ee2093c1010252))) (q (q (w 0x20c43c041f39062 0x49e0b3812685b7 0x76a1a5c11f0235 0x60c0ec43b9833a) (w 0x31c0b381f3062e 0x60e0948101024e 0x44c0f9c5990699 0x31c16d81830b96)) (q (w 0x4a408081270102 0x7ce2e581f28307 0x7cc06b815f0509 0x2040c185cb02ba) (w 0xd320afc101024e 0x6940c1c0810c3e 0x2184093810102be 0x1c4354101824e)))))))) (q (q (q (q (q (q (q (w 0x57e1c1852c824f 0x7ce243840508fd 0x8b409188230c95 0xc0216dc6210b96) (w 0x7b41d943fb806a 0xfbc21e878e8863 0x11460ce884c887b 0xc02150c5cb0541)) (q (w 0x524036459984e6 0x17160d0810103b2 0x114230dc1650019 0x1212228c18d0f82) (w 0x45428542fd85fa 0x1b40ec86510266 0x43c22841338202 0x171409981a3033a))) (q (q (w 0x1e6a099c10100da 0x1b6a0cec3ef087a 0x12ec1db844f0336 0x7040e184d50996) (w 0xedc1e180250396 0x135426c848b094a 0x10cc0e6817906fe 0x3041bf802509ae)) (q (w 0x66e0808133018a 0x25e26a80970049 0x1e520cec19d0669 0x66c09985f106fe) (w 0x1c62099c1670202 0x100c2b2419b8ab6 0x1e6402185968383 0xa943cf803102ca)))) (q (q (q (w 0xb2c13c846a8387 0x6340d1865a8397 0xce40ae87b903b2 0x1aea0d1c4d709a6) (w 0xd3403284c90c0a 0x6b43c38383098e 0x40426480250346 0x214408084cf0266)) (q (w 0xcd60ae82da8347 0x4cc0d181d70305 0x7640d0883e8307 0x4cc19a81ad0306) (w 0x76c0d082a08307 0x59c09981830772 0x1e84142883e8307 0x60e099818302ce))) (q (q (w 0x60c0a481470f55 0xb6a0d0c1330b96 0xe1409981a10f02 0x1e720c1c1670306) (w 0x14e20d0c5c70582 0xcd20d1c5630582 0x59c0c181330702 0x60e08780e28267)) (q (w 0x21042bd8631093d 0x21440ce82cb0af2 0x6b61378300833b 0x4cc407802f06a9) (w 0x162c2cd843a83af 0x1a040cc87788543 0xa8416dc5af08d2 0x9416980ad0266))))) (q (q (q (q (w 0x66434041d783ae 0x5940eb42a18b5e 0x1404309847283af 0x6642c942d3838e) (w 0xcd632f82d30982 0xd3628386bd0951 0xd340e385f3012d 0x11ca04bc3351066)) (q (w 0x2dc05c80a7006e 0x203c32f8097015a 0x3fe07f80f6812f 0xd3628387290a05) (w 0xb921dcc0b708e5 0xd3428043c3847a 0x1ca424f434d89fa 0x66424e84a30932))) (q (q (w 0x59404b43ef869a 0x10f63098474812f 0x5940eb81150639 0x18ac05d865483af) (w 0x2b433f80ad014e 0x75e0b381d6889f 0x114611f823d0719 0x4cc32f82cb012d)) (q (w 0x67204bc1d70386 0x4642ad419d87de 0x123c20186a683af 0xb2c420857b093e) (w 0x25c4288133033a 0x11dc269409782ce 0xb4c23784a509b2 0x67605286b5017a)))) (q (q (q (w 0x6741f7c165101d 0x2b4052419d80e2 0x676038819d08eb 0x160223bc0710bb9) (w 0x118422f85ad076e 0x1c40b285dd0b5e 0x177423444a5833a 0x129403884a982ca)) (q (w 0x6760998097033a 0x203c252c02b0155 0x134a25dc07102ca 0x169a265c501038e) (w 0x12ec0b281c308ee 0x25c099819d0582 0x117c39485ac833b 0x2144353447788c2))) (q (q (w 0x6741a6847703ae 0xb920ebc1650266 0x114618382e908a2 0x2ec25a88330901) (w 0x75c23484510166 0x75e099834d02ca 0x66a1a6c0c30ba5 0x66e0ce81d7070a)) (q (w 0x75e03a82ad0571 0x141c28184f9076e 0xab616082bf0d4e 0x4642d380750ec1) (w 0xab2228c55b02ca 0x68a156c13310a2 0xab43d7856103ae 0x674428809708a2)))))) (q (q (q (q (q (w 0x59c0cd82c1057e 0x66e01f86b0812f 0xfba0cec2e90d45 0xd520ebc0ab006e) (w 0x13e416d86bb0b62 0x75c032808100ee 0x4cc27e84c1066a 0x11cc01b880e855b)) (q (w 0x2b405b867f014e 0xab6099865f055a 0xb4a19ac71109ed 0xab43c880ad0186) (w 0x20da156c1330982 0x62c05e804501fe 0xaec01888610bf2 0x3fe0b280750b2e))) (q (q (w 0xb0416584f9091e 0xab609982ad057e 0x4cc21b86af0cbd 0xab40e384cf0672) (w 0xce6061879085a7 0xce423780bb06ad 0xb4e15681c705a6 0xb4056830d0da1)) (q (w 0x165c43085f90bb6 0x181432f816500ea 0xab40e382d30596 0x16ba156c1670266) (w 0x1dc42ee42d382ca 0x1aa422f43578012 0xd5c0b286810542 0x17740cd843c8543)))) (q (q (q (w 0x66e150807102ca 0x1c40b285dd0b4d 0xa860e182c10eba 0xab4150844f0335) (w 0x243b8419b8266 0x11a2150c07708d2 0xa8425442ad82ca 0x66c28081c709a6)) (q (w 0x8f419a419b8266 0x2042d7816706aa 0xbc04e42a180ee 0x16fc13d8268866b) (w 0x8f417382e5056a 0xb2c150427b8072 0xdc05542a1891e 0x184c23982a10b5e))) (q (q (w 0xa860b2848f0596 0xa8415ac0ad0ce5 0x18e423942a189ea 0x59419a85ae86af) (w 0xd5e1ab8024866b 0x15a21ec1110f55 0x69c00e80990192 0x16bc1ab8287087a)) (q (w 0x13e40b280750572 0x13ec19a82bf0582 0x2b43c8401d89fa 0x66c09982a1003a) (w 0x184c0cc846a803b 0xdcc24940998ef2 0x1de40cc80070e22 0x262064c08102ce))))) (q (q (q (q (w 0x9406480ab006e 0x9ea04cc01d0336 0x59416d40098012 0x66c01281330132) (w 0x5040e583e68133 0x20ec24b80088193 0xb2c3ae80c9024a 0xb2c0b28681094a)) (q (w 0x66c01280970132 0x12443394009803a 0x7400480ad0172 0x1a9c3c688068013) (w 0x66c1aa823f047a 0x59c2c58007003a 0x4aa04bc00900ea 0x1de40c6818b01ca))) (q (q (w 0x7404b80250282 0x194430d40978336 0x148a04bc0970133 0x59c1aa8125047a) (w 0x1522064c00700ea 0x7c02b4125901a 0x32425241a7834e 0x2400e819b004a)) (q (w 0x1aa00ec0970582 0x2c30d402580ea 0x74012806b8ec2 0x7604b82c10012) (w 0x7405687910011 0xb94174875a8013 0x14042bd849d005e 0xaf200ec0090266)))) (q (q (q (w 0xd5411f8559080e 0x1c03a81670ac2 0x240cd801d094a 0x123a004c009055a) (w 0x2b43c886830772 0x963c88680803b 0x140a004c1150011 0x26204bc4ff080e)) (q (w 0xbe417140098012 0x9605c80248193 0x21420cdc1c70d4d 0x158c26b819b02ce) (w 0x45400481330a0a 0x72e0b285128337 0x15720cdc0090336 0x159c1aa8407047e))) (q (q (w 0x66c0e5800702ce 0xe0c2ae423f8012 0x8f43318567080e 0xa34203856684f7) (w 0x1fec3a482e30aba 0x8fc0e5827b0a5e 0x66e00485630336 0x121433f88330a25)) (q (w 0x2b405980bb0972 0x4cc00485050336 0x66e05e87908013 0xd520e5c5d90b2d) (w 0x9ee017823f800e 0x186a150c6510c36 0x3fc30242ad822a 0x3fe15f81c70cbe))))))) (q (q (q (q (q (q (w 0x13dc15ec0650d75 0xd54435823d0156 0xb6e27c84fd000e 0xb6c19ac0810949) (w 0xaf426342d385a6 0xd54435823d0156 0xaf60e384c9000e 0x75c2ed858308dd)) (q (w 0xfbc15e84590b2e 0x10ec16981c7099e 0x8520ebc13310a2 0xaec1be8057044a) (w 0x4d40cd873f050e 0x3fc32f84f900ea 0xb041658719057e 0xdfc004813303ae))) (q (q (w 0x5cc21040578012 0x75e32684f681ff 0x14fa02bc16700ad 0x216400442159022) (w 0x101c24f422580ae 0xae403a82bd8936 0xafc16082cb104a 0xb8c1bc8097033a)) (q (w 0x25e02b80090266 0x6762a984070a9d 0xb4e172802f0131 0xafc16581a70579) (w 0x16fc1aa843d0d3a 0x1944092809900be 0x89417882f900ae 0xde404b82d305be)))) (q (q (q (w 0x11aa02bc1670012 0x1c434180bb0172 0x16ba00ec0ad003a 0x19fc052801d004a) (w 0x7602b8133015a 0x1f5a012c3350541 0xf34398405780f6 0x7b40f482b6812f)) (q (w 0x7a612682e4834f 0xb94147802d0bf1 0x896040870b0156 0xb9211cc23905c9) (w 0x8fa15ec38910c6 0x53c07142d3847a 0xcd626880aa85b7 0x7521abc06f0c65))) (q (q (w 0x69c3a243738196 0x6e430143b98ada 0x80a1e6c0e101b6 0x1821f3c5450a32) (w 0x124055405980b2 0x13aa1f7c07f00c3 0x189c26d443b87ae 0x5400882ba889f)) (q (w 0xc26020830888a3 0x1e4a183c041060d 0x10ec2ae4459835e 0x11de1f087d48877) (w 0x1a82248c0410c69 0xd143ab44a98082 0x153c1f084ea868b 0x12e63ef8670896b))))) (q (q (q (q (w 0xcc61fc83310765 0x12ee2a883e109d9 0x832267c0411091 0x1134280420d8106) (w 0x54c0ef450b8892 0x15b63d284728acb 0x105220bc1c7082d 0x60a20ac363087e)) (q (w 0x1104298457982c6 0x16060c687788af7 0x138424980b905fd 0x5043db45938a56) (w 0x154407384ec8b37 0x171603986b08b63 0x17ce12983050ef9 0x159a16dc15505b5))) (q (q (w 0x13c22fcc3d707ba 0x18162fc84ef07a2 0xeea185c0410615 0x10415743bb8082) (w 0xaae02082aa855f 0x97212dc04104b5 0x104309425d8082 0x189e02087048c27)) (q (w 0x90a02ac04100a9 0x10437742438082 0xd4e02083528c63 0x193a319c0410e79) (w 0x1042d446358082 0x168e02085a28b53 0x40231bc0410d4d 0x10435e41018082)))) (q (q (q (w 0x4ce02081328c93 0x2200ec0410039 0x10417640098082 0x106020809c85db) (w 0x11042b085c90ad1 0x7bc218409d8892 0x1a241de836d0406 0xa0c36e41ef8b6e)) (q (w 0xec607383b08863 0x96a2dbc37f0c2d 0xcc180464b8462 0x6bc08785c68c9b) (w 0x60a327c1d90e9e 0x7643a781af0b96 0x5e41c387cc8307 0x16862d087dc8cab))) (q (q (w 0x1eb43e4820504b9 0x14b403980c30576 0x17e43ee82d50caa 0xe2426a837b0ac2) (w 0x8162d081790f9a 0x185a2d0c2e90611 0x5dc0dc465b8712 0x31c17f85028ce3)) (q (w 0x13540538205093e 0x19fe0bc87cd0712 0x10dc33f87c90cb5 0xcc32a81790f9a) (w 0x29c17482bc8cff 0x114415f8612857b 0x5e43e6804f057a 0x13e3ee80a70caa)))))) (q (q (q (q (q (w 0x120c341803b08c1 0x1f7437d80a7009e 0x1954368852c809f 0xb92027c04f057b) (w 0x1954296825b0462 0x31c3d682bd05d2 0x13e33f8655009e 0x1f3421b82ff0cb5)) (q (w 0x127c027850302f2 0x334071404f840a 0x120c25b8459108e 0x2e428180b7015e) (w 0x127c2fc8549009e 0x5e43e6884f040a 0x75405a849e809f 0x10dc214818d0356))) (q (q (w 0x2d60a2804f09de 0x39426a87c9025d 0x51405a818b01e2 0x120c02784ef086e) (w 0x3961c48850816b 0x10a408081410a05 0xe52078c04f09de 0x51613a8309048e)) (q (w 0x1d32049c0830125 0x6540cb80d5023a 0x1de420b81f1031a 0x12f428d8547028a) (w 0x13bc21481010a06 0xd0c2c640d5809e 0x14b20a2c40107fa 0x185c1cb826f0716)))) (q (q (q (w 0xcdc21b84290202 0x13c277850307ee 0x10a4080865a832b 0x13c2778503086e) (w 0x116c1dd814a832f 0x10a428181010c2e 0x127c21b804f09de 0xafc0cb85ff05aa)) (q (w 0x116c09e81948297 0x52c02784ef0a06 0x140c080861701ca 0x10dc02784ef0852) (w 0x52c1bf85608297 0x10a428181010c2e 0x52e02784ef086e 0x13bc1c480810bfd))) (q (q (w 0x152421e4195809e 0x13bc0ca818b01d2 0x17c2f14197809e 0x17fc0778197001a) (w 0x6540c5851d0712 0xb3a0cac04f09de 0x6540d4819f021e 0x396072804f09de)) (q (w 0x13bc05c8071093d 0x14b20cac14b009e 0x10a4185826f070e 0x1d9c2ff8195032f) (w 0x13bc03880810a76 0x2042ff884f009e 0x15a20cac04f09de 0x11423041f18846))))) (q (q (q (q (w 0x13c27781650b2e 0xc38642058bfe 0x120c0c68576848f 0x52c214868f0f16) (w 0x13c27780e509aa 0x654252846084eb 0x65413a80aa857b 0x91a13ac5ff057a)) (q (w 0x6542ff827506fa 0xaf605f80a484eb 0x14ea13ac37b04e9 0x1b0c23042cf841e) (w 0x6ac0c580f302ca 0x65402784ef0ece 0x65430982bf059e 0xb3e13a84830ac2))) (q (q (w 0x2d21ddc43705d9 0xeec2b382cf032a 0x9d42b0848304f2 0x2d60a580e509aa) (w 0x65e13a81970ac1 0xba41b0841303e1 0x9bc107852c83e3 0x10dc1f282ed0e12)) (q (w 0x65407284d50296 0x65c15f82750ac2 0xb2416380d4841f 0x65405280c3093e) (w 0x83c2b382bf016a 0x65c07284d501e2 0x81205ac2750ac2 0x13c27782bf0126)))) (q (q (q (w 0x165a06ac0b50bfe 0x17fc02784ef0066 0xca41c94197816a 0x10a409781d303e2) (w 0x1584078814b086e 0x154c07284d504ea 0x10a406a8307016a 0x1bcc0c540d5832e)) (q (w 0x3c615d84010446 0x3c2097c2d50356 0x158426a814b0b02 0x9d405a85ff10a2) (w 0x13c27780e5032a 0x2d415f830a816b 0x158406a852d04de 0x12da05ac42904ea))) (q (q (w 0x2e4059849f0336 0x13c277814b016a 0xec01b8460809f 0x35619b824e816b) (w 0x1a4037883308c1 0x127c25b848308ea 0x39605c80b30176 0x394281851d0fc1)) (q (w 0x1bc034846081cb 0x2c424f84830d06 0x2b407284b7015e 0xde42b0406988ea) (w 0x3c61c2861681cb 0x105a0a5c1c70c6d 0x3140524195837e 0x111404e8566832f)))))))))) (q (q (w 0x5942ee8798813b 0x14020cdc13500e2 0x59414d41d38b32 0x816139825c83e3) (w 0x3be0c580ef0c35 0x1782107c38b0535 0x75c15742238716 0x178415284370712)) (q (w 0x88c33c828300ca 0x17841c285e1022a 0x93e16182548447 0xbc15283a7047d) (w 0x88c03e805b0b5e 0x111c2230c8a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,9150666050926625734784),(11,616564265785070719723181252782),(13,936862535503896711),(14,9150620989088540393593),(17,128103306305670),(18,133053189021830),(24,14429921343),(32,111059265060896),(37,1761455),(39,16241320050),(42,102158585702496302587871302),(43,1094500068206502035),(44,954879131560116373),(48,13892763783),(49,1117027414004367540),(52,16241279009),(53,824241204443005014),(54,1135039060446134318),(72,1121529913650340022),(73,972895730905047175),(75,594267138096255234921281863712),(76,12282052742),(78,133053860028530),(79,120957890175124),(80,968387729405665423),(81,9335147001364501561538),(84,113811735707783),(90,1089951383904444530),(100,16980263069),(101,1116992773347090489),(102,106114483200145),(105,8412683683694915371161),(106,8596646656944328073263),(114,133056678477936),(119,7158165463547801419914),(120,15771090990),(122,100614844530774),(126,139102986543277),(127,16980345013),(128,106115154051119),(132,131957033476281),(133,1080969473349263407),(146,133056612311163),(147,133055269429387),(151,75264487744112170787610774),(153,136352395354240),(154,12416393279),(162,616566985757439349450776002744),(165,549504033309073455),(166,12953428113),(168,13892845713),(172,132504104444049),(175,133056678477902),(182,14161174670),(184,136354877939814),(193,1139547607875846319),(195,139103993299117),(202,38690238422629056153649181),(203,12953264278),(205,873798944769122367),(206,1089999768120156262),(208,9150548929847785488473),(209,1117024663345430617),(211,14497276099),(214,508963388580814862),(216,1121529912375025817),(221,9150454355355659141272),(224,1135039055748030576),(225,118209782341695),(229,7932964743438674804800),(231,36574286196933771584348221),(233,594269251096745169938718793742),(235,8486466157489234174016),(239,1121502421899878560),(244,15906603213),(247,76473745663681218024734920),(248,8929278091649797775498),(249,1135035758622498832),(253,9298280542513911234761),(258,508950193299922958),(260,12953452701),(261,100615448510550),(262,972895730502393991),(263,8929278091647717097610),(266,1135040161366630486),(267,1035947225669755014),(268,1035945575865442438),(269,16980533461),(271,133605092892873),(272,9150553451042148909206),(273,864774147422027839),(274,8486493184035741163654),(278,130307430187176),(281,1139547609419415733),(283,134156727894231),(284,14765629579),(287,133055269912715),(288,1053955576194228362),(289,51132592922694),(290,15906488523),(291,1035946125620854931),(292,941365585442832528),(295,508954591950536729),(297,1139544862251368620),(298,62128313196576),(300,133055269994707),(301,43985767317518),(302,43985767284750),(304,42041582025018313941535885780818411656),(305,139104597450929),(306,7933036814230610911367),(315,76473708765688922161709228),(317,16242098315),(318,8892357580805304238225),(322,1139547061408899245),(324,1139544311555875029),(329,1089988771796639890),(331,1121529913046376658),(332,133053323591826),(333,8929278091649797472394),(336,133055269757062),(340,4353895520541424107599),(341,531473140380483606),(342,106664910250118),(346,1589281),(350,10537320593),(361,133055269953675),(363,9187505488733100589209),(365,1085492867475341489),(377,14430036103),(382,614090800347964314057974669344),(383,4169256924873861890073),(384,463918595744325646),(385,554004882748276816),(386,1139544862251368625),(387,70374918914080),(388,70374918848544),(389,70374650413088),(390,1654877),(391,73148646153821141134328012),(393,66528238559257),(394,14765727957),(395,16242262243),(396,15705358563),(397,307042076882487431396084695084),(398,9799024774),(403,128107534688406),(405,4353900032388126924879),(406,132504104665261),(407,4353895526037841174575),(408,75264635376620353927921863),(410,963870386017124491),(412,12282175633),(413,36573806464478319221088278),(418,1121528812863414441),(421,128654740144266),(422,10268860561),(423,16913465473),(425,68724845707293),(426,133055269912722),(427,113810192146567),(430,76473745663681218561597640),(434,463901001410535438),(440,101717040807999),(441,614073271218727776875710906400),(442,1080994218401956012),(443,623994626214584615929455706284),(456,16980345037),(462,1080963977804906559),(465,9298280542513239957673),(469,131955220938833),(472,531481384569921558),(476,73450766964290252902662348),(480,1135039063197180016),(481,14765645963),(484,72542633271594239006277657),(485,117112015798416),(486,1121522214183026840),(487,9298276039463033012434),(499,1080980472493310064),(500,544999334170386520),(501,5132048863433570611468493053354119),(502,545000433883217976),(503,14430101639),(504,1139543762470879378),(509,3800421136337515962385),(516,576508586428203033),(519,4612194984015327404061),(522,4612235521361185693788),(524,7121262966551994310710),(530,1139547061006074067),(533,963884131992920150),(536,950324398467506246),(538,963870387493060671),(540,508957339655839761),(541,1117021362663121002),(542,125356607864971),(547,544971292731113504),(551,9150449851754151936057),(552,118761685377159),(553,16645005523),(554,14315123807345938333762),(555,463904850171002927),(557,136902151168176),(558,3187027),(559,1035908187906162790),(560,1089951383434608754),(561,4464621008333423632416),(562,106664373141638),(563,9150548919396652752951),(564,1080944184179867760),(571,576527829425438775),(584,576511335140163601),(596,68727664984126),(597,1040456872678277270),(602,1053968768856678506),(604,9187577558973267247304),(605,1080990366620901488),(613,1080969475363045439),(615,74962256181087484129280032),(616,963870386017198219),(623,106664910053514),(645,16107700353),(649,1116972981198831736),(655,1053922586415644778),(685,138554707361915),(690,1121502421430042769),(694,475412501027287136226008105008),(695,118207634554904),(696,62127709175878),(697,1026942225639678146),(698,10268860558),(699,4722659247634904252433),(700,133605965029544),(701,138552290582606),(702,1117012018828288152),(703,932351785628221583),(704,833228057832972320),(705,396360202146021393),(706,1080990364070625361),(707,66524816007206),(708,1117012018358452376),(709,136354878636151),(711,136353804632183),(712,136354878374007),(713,72543150055174819117801519),(714,133603683025030),(715,14429905038),(717,4612194984014454988847),(718,16980541613),(719,1139516821013364889),(720,121504625459232),(721,67078128672830),(722,13892968608),(723,963850593868234838),(724,68725651472416),(725,864791193812328511),(726,1134987379708313724),(727,864771402066083904),(728,8855473083357954695207),(729,2072789),(730,38688024583653881232490513),(731,16173744174),(732,819735405792378934),(733,9150548936445525671993),(734,1135024766056366199),(735,1139536064882999490),(736,1117010367546597430),(737,6715335499043998122038),(738,118207768830094),(739,963869287847886934),(740,139104932995265),(741,2072805),(742,1135006073687965820),(743,1049465171377447046),(744,11745362059),(745,10738671763),(746,1139547611231617208),(747,7084270384366748745792),(748,864771402401169472),(749,78624410157102),(750,11745280139),(751,8855504605810728960144),(752,105565331505215),(754,13892968598),(755,1116998272918937664),(756,1089988770453708864),(757,1139547611231748312),(758,16644571265),(759,136351656714294),(760,132504104575136),(761,626472622282310626644432699544),(762,9298212941231439749181),(763,783706608773414958),(765,927821796849270862),(766,15369650290),(767,133056343752823),(768,16644964481),(769,16711983288),(770,136355683680375),(771,139104933011691),(772,299617156619161784526542594073),(773,1116994424628682904),(774,10537345174),(775,14429692057),(776,1139543762806513837),(777,62128312811537),(778,544971293200973849),(779,11677450286),(780,118210520342666),(781,106664909947014),(782,9150639008432972570679),(783,12953518253),(784,1139547061408858292),(785,47834259185689),(786,1135028616293875868),(787,576527828351696951),(788,864790096045736000),(789,864787345521631296),(790,11745280135),(791,1654931),(792,972895727078998095),(793,66526359715872),(794,66528036986897),(796,544997684231397393),(797,4353895506245692350511),(798,136903694032953),(799,508940845907582990),(800,14430060691),(801,30239724191758),(803,896281202939060246),(804,576529477686001693),(805,111605799575566),(806,644071377401937999),(807,9187442425142298665046),(808,195),(809,10268844167),(811,15772303567),(812,62127709175822),(814,1116998273120706712),(815,864786796167815192),(816,134706416238738),(817,16309215434),(818,563012083009585200),(819,8412710711340798935190),(820,936862535705477262),(821,43435071758353),(822,968389382498336903),(823,13893197974),(824,9039769388963176186008),(825,1589408),(826,1720525),(827,139104597393546),(828,128656954998922),(829,1053947878135644223),(830,15772303499),(833,10738606219),(834,4169243409676329164814),(835,529881862313000388621442007054),(837,968374534997622918),(838,7084360467906450227263),(839,968374534997680271),(840,16913006721),(842,133605160050838),(843,16980467917),(844,16309305557),(845,136905573990569),(847,463919145969901590),(850,309522188754829154913249329184),(852,544997684231471129),(853,118211661447348),(854,47833453879321),(859,127008090284167),(860,1974499),(861,3800425643785434161174),(863,16309256339),(864,9187505488733838868674),(865,13892763787),(866,139104933011692),(867,121501940965408),(868,133605160050823),(869,132504104665257),(870,69521204589670402503540930),(871,7600932352363221565574),(872,62128581632032),(873,576522881958797360),(874,14429610126),(875,569507428549895358077766909974),(876,76473745663674070997852354),(877,544999330814558233),(879,160),(880,824256049930616982),(881,106662762463366),(882,1121530463808970968),(883,76473745596115677668245698),(884,76473745632148872733720770),(885,1040450275608289415),(886,1139544862318362829),(888,76473745663678469782438082),(889,1080992019110232231),(890,139104932954293),(891,125358352974024),(892,1026921331898507399),(893,14429716627),(894,819750799357239312),(895,1053955572636999818),(896,576509136184401952),(897,139104933011676),(899,128656686186643),(900,136355683942519),(903,128654538801295),(905,14429569159),(907,36876591452328371157786706),(909,1035933479626129471),(910,7084369478404239851583),(911,824254399454986286),(912,4353827965996116664345),(913,864791193677455376),(914,927837740304744526),(915,531472589483352086),(917,8006751720834031911056),(918,968391031765778567),(919,1139542662825058485),(921,761939),(922,1139540463399272642),(923,76171514204273412018733223),(924,133605092352135),(925,810743601982406702),(928,8523269561548874596490),(929,100615448510488),(931,50583373881369),(933,16309215371),(936,15369437304),(937,1802379),(938,139104060121269),(939,1121523865061089449),(940,125906430140503),(942,136353804386393),(943,963883580156223566),(944,675620217716523094),(945,70428415467721786926940354),(946,1053959970750283865),(948,4722875449006535221265),(949,4353895520541424082966),(950,1044952773643403353),(952,106664373182598),(953,963875885588070463),(954,62129386946608),(955,84122774093878),(956,508942495779250208),(957,131957302051020),(958,9150454355355390812312),(959,100067302817846),(961,9298086840444423741521),(962,1080981568514555993),(964,9298194954321929101383),(965,101167351849095),(966,576522880616620064),(969,12953518237),(971,1121530463808970936),(974,1116991675178483832),(976,132504104657065),(977,139104395952301),(978,4612194984014454849553),(979,4722929494952654995504),(984,136902151102633),(985,563012081130143773),(986,1103448433387569177),(988,76473708765688922161709233),(989,1117024656970113136),(990,968375087236694151),(991,100067236323391),(993,927840490828922958),(994,8486430115490425069607),(995,67626139844640),(996,8929151952371149299727),(997,1139547611231748280),(998,133056343490679),(999,128656686080138),(1000,963856092365529116),(1001,1035926881885814886),(1002,70376932425790),(1003,133605965357206),(1004,133606300901577),(1005,12953452689),(1006,133055269232695),(1007,16711983320),(1009,117659489140822),(1010,127007955173462),(1011,127007955009614),(1013,563017031550378046),(1014,963876434874728534),(1015,117659488927822),(1016,127007955222614),(1017,963876434941231120),(1018,1089998668676251814),(1019,126458199982199),(1020,9335174029561348661420),(1021,121503618818080),(1022,1135007169910759478),(1023,126456051982423),(1024,9187577548526832779416),(1025,599235518769451343822939488281),(1026,76473708765687265444692080),(1027,1089999766509543502),(1028,9150404794861318774800),(1029,7600923328665922953231),(1031,7084333430913241235519),(1033,117660630130774),(1034,134705476632744),(1035,1117025762320244814),(1036,4722659249833994739744),(1037,9335174031211085889705),(1038,125356406612136),(1039,128108406931633),(1040,126456051982451),(1042,1089999767046414422),(1043,563012083009323025),(1044,8633945489401927565418),(1045,1139544862251368629),(1046,1080990368768385136),(1047,16913399937),(1048,1080963428250927248),(1049,10537279627),(1052,1080962878159519856),(1053,1117005967486820430),(1054,1080992568866095151),(1057,1135020366264770638),(1058,1135024764043100249),(1061,1035911484024758359),(1066,1089984369185931345),(1067,9297969755651815989363),(1069,1080990362393010288),(1070,1089997567486255182),(1074,463918595676708878),(1075,9150512881256066572303),(1076,12953297038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577541,get4 s2577541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc02483810535 0xa940b382a10002 0x74a13ac2230156 0x176414d847306f2) (w 0x400180490076 0x2ac01982a50542 0x59c13a84fd0446 0x9d61c2867883a7)) (q (w 0x2ac02185ab00be 0x74c157c5e10bca 0x1e42d741d38446 0x1fc3b8422380fe) (w 0x13e404085e109ea 0x12c2f042bb83a6 0xb92163c1d309f2 0xb4056842d0b42))) (q (q (w 0x95c27a878b0d9e 0x1a3c23982710386 0x1b7c15d81cb0156 0x74c27c803102ca) (w 0x109c1d441cb858e 0x113431441d38852 0xb1e1be850a8577 0x38406d80df0575)) (q (w 0xb3e22684f48593 0x13f2176c41f0d21 0x113427f4329889a 0xea622685028727) (w 0x13da0e9c31103a5 0x46a1ddc2c7089a 0x106c18743f784f6 0x9ec33b4413877a)))) (q (q (q (w 0x17b428583790826 0xeca13dc691058e 0x10a4209827b0862 0x17b415f82c70d22) (w 0x204c10386b906f2 0xeec285837b0652 0xde406b83f684f7 0xaea209c50b06fe)) (q (w 0xbb41de8413023e 0x9ec2f686910dea 0x8ac168827b074a 0x142c2f681f703f2) (w 0xb3c16487348457 0x80c348850b06da 0xb242f68691078a 0xc5213dc22b059e))) (q (q (w 0xbb41b68203053e 0xb24348822b04f6 0x9f2115c50b059e 0x8ac2b9850b062a) (w 0x1c5a13dc2c9059e 0x10741c98283076a 0x10a4213837905c2 0xea414082510492)) (q (w 0x142c16383cb03de 0xdec19485ed0d22 0xb3c2b9850b04f6 0x7be11582270592) (w 0x89e247806709b5 0xfe2065c0cb089d 0x19e2115c6e50ec6 0xb1c173802f06f2))))) (q (q (q (q (w 0x142a124c50b0506 0xbc120427b86f2 0xb8c17a827b0503 0x9ee17382c70d22) (w 0xfe419483b503a5 0x17ac1d4839306f6 0x1a441b385ed03de 0xc44195881283a7)) (q (w 0xd7419482870752 0xcdc1a1833d0406 0xdb41b3839303a6 0x17b4124850b0852) (w 0x9ec34882cf0592 0xed438b839283a7 0xca437683790752 0xcf437485bf06ba))) (q (q (w 0x17b421484270686 0xa7e34882cf0592 0xaee0e984230d21 0xd1421e820d0019) (w 0x100402f82590532 0x16fc17882c78bd6 0x9ec0e9829f0576 0x92428581ef0d22)) (q (w 0xeec16782c90bda 0x7be1ef87d483a7 0xad2124c6650a7d 0xba4183427b8a1a) (w 0xaee3bc84f8853f 0xb2629b83e309d5 0xd841b186c50a7d 0xb8617f8494859f)))) (q (q (q (w 0xbb608d870f0669 0x1b4a188c2790611 0x10a41bd8539059e 0x1f741c385230b1e) (w 0x1fdc3f287f709c6 0x33c3b6878c859f 0x13e423c81b503be 0xe1c0a081430a46)) (q (w 0x9ec30b837b0a72 0xb3c09e84370852 0xe243fb858f0682 0x19c420041df8fee) (w 0xe243fb431587f2 0xbbc381853e8653 0xe1c29186d105d2 0x13e423c80cd095e))) (q (q (w 0x1fdc13d81410286 0xb3c27187dd0b1e 0x1fc421b83290c2e 0x3360ef87f70b8e) (w 0x3320efc1af03b1 0x33627187dd02c6 0x94a167c4050fa9 0x1014194c53f077a)) (q (w 0xe3c1c0814b0a6e 0xb3c194432b81ae 0xcac30b83850a6e 0x1dcc27c80d7071e) (w 0x1f9a194c0cd03a6 0x54c29b84790f4a 0x7641c0853f027a 0xd0419481b50f96)))))) (q (q (q (q (q (w 0x33420287ea82a7 0xef42ce4329886a 0x171c29b83290a7e 0xe241c0816302a6) (w 0xca606687d482a7 0x10140a9853d0886 0x18d423c432b8a6e 0x1b7c06280c7092a)) (q (w 0x14f429f832b0ee6 0xed41f6432b82a6 0x314233875d0be6 0x54c29e80cd09c6) (w 0x207219ec38f0656 0x76c182810302ee 0xcac299833d03ba 0x1de4264432b871e))) (q (q (w 0x16ec27c827b0712 0x54e1c081530656 0x29a170c27b05c1 0x16841e1432b8186) (w 0x148c055806f0b4e 0xcac23c8279006a 0x138c13d82e10aea 0xb8622480330992)) (q (w 0xbbc1b084230a7d 0x9e4184839505d2 0x12bc06384790286 0x112413d8869014e) (w 0xcc26482e109f2 0xcae41287d485c3 0x138c27c814106c9 0x31c0ed433d8992)))) (q (q (q (w 0xb8434382e1067a 0x132421a84e301ce 0xcf631a853c85c3 0x33422483810655) (w 0xb8429a8153086a 0x85610a87d485c3 0x1fea1a0c27b0ef1 0x17c0b5434584f6)) (q (w 0x6341a084c886db 0x314339434185c2 0xd0427c850d0727 0x4f40a187f28753) (w 0x1f6c19e84788287 0x40c0b7881c867b 0x12541708533067a 0xcf61a084f90752))) (q (q (w 0x1b143ea81131049 0x6d40d785c7019a 0x6bc2e384490246 0xd0427c833d036a) (w 0x85219ec2e1086a 0x138c073853502a6 0x10fc2648435019a 0x4aa10ac33d0a7e)) (q (w 0x50c10a84c9086a 0xb840c682bb0992 0x14f20a1c27b0992 0x73e1b083b5039e) (w 0x85613d82bf0f19 0x1fba15dc3850285 0x1b6a10ac143042a 0xed41e3853d08ce))))) (q (q (q (q (w 0x924062849504a6 0x4f40a481470b8e 0x11e413c8537071e 0xbbc1884249818e) (w 0x17ca170c44904f6 0x14fc327853d0f6a 0xe3c0ec818d05c2 0x31424a80c1095e)) (q (w 0x1b7c12480c708f2 0x15e2124c4e30286 0x1aa2170c5330f62 0x14f4062849508ce) (w 0x14d428682e10ce6 0xb860a184e302a6 0x60c3d883c71039 0xc2c29f875d04a6))) (q (q (w 0x9ec17088250fd6 0xaec1c780cd0a66 0x11e413c80c5021e 0x50c3f68449018e) (w 0x38a124c2bb0492 0x94c0b982770f62 0x3743fc42e1821e 0x1dcc0e98328867b)) (q (w 0x8542ea43298492 0x9240e9818d0b76 0x10840e78422842b 0xe2c29183450e06) (w 0x54c29a821503a2 0xca420288250a7e 0x1dcc0e9814304f6 0x50e1a8824909f2)))) (q (q (q (w 0x50e0a182bb0a6d 0xde419541538fc6 0x10d40a18539019a 0x111429e41cf82a6) (w 0x14e4220853f0b92 0x73e0e781d30286 0x7641bc81b305d9 0xdfc0a1853902aa)) (q (w 0x6ce0a185390b8e 0x11141be84910a45 0x108c06782e908f2 0xdbc2f8832d0c16) (w 0x14e42e4853d04f6 0x58c0d940cf8286 0x16ea067c1cf019e 0x50c29c818d1036))) (q (q (w 0x138a0d9c0cf039e 0x6cc3b980cd02f6 0x14d40b180e70b8e 0x138c0a984c906f6) (w 0x33c0e781430a72 0xdec31d853482a7 0xdfc36284c90b76 0x334271815306de)) (q (w 0x1dcc0e781430a72 0x10d416740cf819e 0x3341bc837f0a6e 0x14e4067853f0882) (w 0x40c40e40cd8286 0x1922067c1dd03b6 0x2b418541038882 0x54e41881d88287))))))) (q (q (q (q (q (q (w 0x4540b2862d08d1 0x73e30081328367 0xa6a0e8c72f04ed 0xe2c0b286e30106) (w 0x146408b811502ce 0x20c23441b38366 0x118c2b3421580f6 0x1f32124c4ef0a06)) (q (w 0xb04183427b851a 0xb3e0a585608577 0x952194c0070f9d 0xbe4172432b8582) (w 0xd160a083948683 0x3043c9816f019d 0x107c0808660872b 0xeee21381d48753))) (q (q (w 0xb9a1e2c2bf04a9 0x11aa1e5c2e50c4a 0xd7c17344138586 0x26603e8098882f) (w 0x108618387330555 0x10c62518403093d 0x10de3ea83db009d 0x48602981210235)) (q (w 0xa820e3c1c70395 0x59c04c80810002 0x74c0e387d48133 0x128c0a087a6887f) (w 0x14c2221c49d0936 0x51c3e1833d0cca 0x14a4295813d0292 0x7140c181ca828f)))) (q (q (q (w 0x52442183088293 0x304056842d028e 0x72c36f80c70756 0xc2a0a3c385038a) (w 0x10b41d581471076 0x1b7c06280c7015a 0xe2c1bf81c50396 0x5540b1873a828f)) (q (w 0xdf40364149829e 0x131c0e281cb0392 0x207c200444d8392 0x135c01881d90466) (w 0xafc16182cb086a 0x10d63df848b099a 0x1724227c61309a5 0x1ee222cc6df015a))) (q (q (w 0xa7c07f42db85b6 0x1334216845905b6 0x1b7c063846f015a 0xb6e01881d9086a) (w 0x76416d8149089d 0x31c23780ad0062 0xc1216dc4350dbe 0x7620a4c1490f6a)) (q (w 0x122c0c9814906e2 0x7240e281cb0f7e 0x1b1c381414982f2 0x1b7c056814909ae) (w 0x7140e58383086a 0x187a0a4c1c902f2 0xb6c0a483f706e2 0x51c2638383089a))))) (q (q (q (q (w 0x5e40e281c90396 0x5261d382d2828f 0xb6e25f871f0102 0x12fc16d816709a9) (w 0x2ac024861a85b7 0x12fc26282db0d86 0x40216dc147098e 0x762080c1c7085a)) (q (w 0xe0c00383f78696 0x4040a384e106e2 0x13b221ac2db038e 0xf0a21cc37d0872) (w 0x10e4238444d85d2 0x129c2dc844d018e 0x10d40e386df0182 0x51c16d810109c2))) (q (q (w 0x41c183f6886b 0x71c2708371086a 0x40616d8101028e 0x51e08081470efd) (w 0x17ea16dc38b0201 0x404055804702ca 0x2aa1fbc2db028e 0x40409483f70bb6)) (q (w 0x1f403b872487ef 0xb6c080814707ee 0x406159821680ef 0x4ca0a3c3bd0609) (w 0x2640c54217869e 0xb6e04c80608567 0x10f43b043f78542 0x1b04193820d0eae)))) (q (q (q (w 0xe42106c2a50406 0x264106439185ea 0x74402409982ca 0x1dec000838f06f6) (w 0x109c03186210cee 0x156c1c885b302ba 0xb6c0f8401d82ce 0x7404c82a10002)) (q (w 0x49432885b30722 0x5aa00ec1670ab6 0x18e171805f01fe 0x2661a186c1058d) (w 0x215424f80b50b89 0x109c3e383090596 0x96404c856700d2 0x16fc178828105ce))) (q (q (w 0x49403182e905ea 0xdf4194855b0a3a 0xfac1c64099803a 0x2ac02480470536) (w 0x3fe001800100fa 0x408d80dd02d5 0x12c10741f18006 0x156c0fc80ff03e2)) (q (w 0xc0008099024a 0x2643bd842281ff 0x156c09280ff0b7e 0x3fc39a420d8a3a) (w 0x7a428e855b024a 0x49407f85bf041a 0x5aa07fc51d0ab6 0x18c17a877b0dea)))))) (q (q (q (q (q (w 0x19bc17341e9800e 0x1184194805b00be 0x26407f81e9041b 0x74124855b003a) (w 0x1a404c8561039a 0x83607f820c83d3 0xb94129841b0751 0x834003802f0222)) (q (w 0x156c21381e90a06 0x45430b41e98132 0xb8a106c43303d2 0x3fc106846100be) (w 0xe2c368880681ff 0x185c03480990ac2 0x3fc174843303d2 0x3fe03e80aa8133))) (q (q (w 0x6a415941e9808e 0xbd407e40eb81d6 0xa6c02581f081fb 0x7c60018001003a) (w 0xdf4106c77b07e1 0xbd400e800303e2 0x15d424d41f18ab6 0x147c00e84eb031e)) (q (w 0x26420381f105a6 0x12cc05983ba841f 0x264203855b05f2 0xdf42ac42498866) (w 0x26420382490282 0x83e10784330c2e 0x83a124c05b0155 0x17c106420f8716)))) (q (q (q (w 0xb1e17a837d0cce 0xb1c1be805b0419 0x49417a801d041e 0x11428f420f8ab6) (w 0x101c10781f100b6 0x1a142ac42c78132 0x10cc01c837d08fe 0x13ac073820f0066)) (q (w 0xe604c8407003a 0x67401c80a10a3d 0x7c42198617070e 0xb1c04c8407041e) (w 0x99c31740398716 0x83c01c82d30a3e 0xe604c840703e2 0x83e08a87cf0a3d))) (q (q (w 0x161a133c0390651 0x94c1bd819d01ce 0x5ac06e855b0cc2 0xe4107861704ce) (w 0x74275843303e2 0x512107c099080e 0xb9c107855d0d82 0x5bc1298281047e)) (q (w 0x147c0b5866101ba 0xbd40f8803904ce 0x101c28a81250ab6 0x156c031801d0132) (w 0x18c2ad4039803a 0x98c1064063803a 0x5bc0b0817303b2 0xbd401c84ff003a))))) (q (q (q (q (w 0x264203855b00c6 0x7640c6817a828b 0x67430b834b01ce 0x9041be838705c2) (w 0x10cc0b580070c5e 0x18c17a84eb085e 0x514092801d0ab6 0x264203803909fe)) (q (w 0xe6191822c803b 0xaaa031c2c107d9 0x1a0c28f4099857e 0x16b2092c5d30ca6) (w 0x74a0a2c51f080a 0xef41d9409d813a 0x7c60e48456833b 0x1da106c4490621))) (q (q (w 0x112c0ca420f8b06 0x8b600386fe832b 0x1d8a11fc1a70d99 0x1aec03b41a7834e) (w 0xa0619d807684cf 0x91a080c0190201 0x1d409742c780f6 0x4be3fe84ea80eb)) (q (w 0x18b2169c84504a9 0x10142b542db80de 0x59c14242e18aba 0xa140ae879c850b) (w 0x73e0e782170f42 0x4ce0e784450265 0x12020e7c5cb01c5 0x116c0994217806a)))) (q (q (q (w 0xc461998400850b 0xacc07d815d1039 0x6941f28751050a 0x12a442241338266) (w 0x31c24341a58616 0x1e0c1834285806a 0xefc19843338616 0x3ee07d86e08663)) (q (w 0x13b428081910ac5 0x14141e4848e8677 0x9542b1438d89fa 0xbfc24943918a5e) (w 0x2dc18543a989c2 0xeee1c1801c8767 0xaac27480670931 0x9bc27b43bf8552))) (q (q (w 0xa0c31143c98a02 0x14ac180855087d7 0xfc61d5830a87db 0x1a6a203c01d0fa9) (w 0xbfc30b441b877a 0x10d620d80e2884f 0x7ea139c2730ed1 0x58c06741fb874e)) (q (w 0x112e0b1801c8873 0x9210ec21d0635 0xb2c319431b82ce 0xece13883b2889b) (w 0x13e41ef838709f9 0x2b405443df8266 0x1dc1c184068153 0x4cc1ef81d304ae)))))))) (q (q (q (q (q (q (q (w 0xb0431943df82ce 0x14040858664889f 0x4861a5812088af 0x103a00dc01b0315) (w 0x6400d440f85de 0x59c1fb445984d2 0x1164008801a87ef 0xf9c13c847a8037)) (q (w 0x9ac00d82350406 0xb44041872d000a 0xc2c1be83f70126 0x24c15f813303a6) (w 0x95c03b809707ee 0xdf4094813303a6 0x9ac33483e68037 0x1dc0ea830b0282))) (q (q (w 0x1cb415f82d104ae 0x74c04980830422 0x6c01e837d0266 0x180c00dc18d07ee) (w 0x1cdc07e86c0807b 0x59c15980930df2 0xdf41c3800507ee 0xe2c30b801b007a)) (q (w 0x11ca00dc25700ee 0x8d4135827904ca 0xdf428081d30616 0x13ec04986c1057e) (w 0x6c1ef80050266 0x59c1dd40058152 0x1fc03c85128037 0x2b41bd84ce807b)))) (q (q (q (w 0xba40398429014e 0xb9c11e802d05c6 0x152c3eb803d051a 0xf74027859107ae) (w 0xf60bc83e3019a 0xada049c073032d 0x25e36082030662 0xab2043c0870765)) (q (w 0x71427780ff0a3a 0x13bc15680470a06 0x140c0e381c509aa 0x12c14d40a98a3a) (w 0xe1408a867900be 0x4cc27781c909aa 0x2a603b82570152 0x31c24f80870905))) (q (q (w 0x6340ed809d018a 0x2a4027817b0302 0x14b4073813309de 0x13541bd837d0aa6) (w 0x72043c13309de 0x1f2431f40fd8cae 0x21c2b080a90906 0x147433980c709aa)) (q (w 0x1f52043c01d0706 0x2a40278087013a 0x3fe1608102810f 0x29a0afc6d102bd) (w 0x76a05ac5d3016a 0x8460db8197818a 0x996054804f080d 0x741bc815f0ac1))))) (q (q (q (q (w 0x21c281849f0172 0x74c054804f0faa 0x74c132415f810e 0xb3c156c379010e) (w 0x21c28184d5009e 0x1be411282a0809f 0x10442b48381030e 0x6c00e82e90a92)) (q (w 0x74c0c688190566 0x21c28181410172 0x1de4281418789aa 0x2e40c384d5010e) (w 0x7407280870a06 0x13bc156880281cb 0x13540af804f01ca 0x21c281849f0172))) (q (q (w 0x39632582e6809f 0x2d602780c30169 0x12dc0afc0bd0ce5 0x21c281851d037e) (w 0x16d4241404f809e 0x74c26a80a9016a 0x2a6043850300d2 0x47410e404f809e)) (q (w 0x184c1a28397052a 0x158413c813f041a 0x74c28d835106f2 0x120c02780a900d2) (w 0x13540438503016a 0x13e04381d304ca 0x992034c2450845 0x13e0278385013a)))) (q (q (q (w 0x1aa043c2a704b9 0x13a04ec2a508a2 0x20431840a98cc6 0x4760e6843e816b) (w 0x112425085c90939 0x2b436f413f888a 0x4542298678830f 0xe2c1c28253077a)) (q (w 0x7420dfc10f06fe 0x7640c1811706fe 0x4de08781bf026e 0x53401082610155) (w 0xa64001800b00b6 0xfcc2e5811101ae 0x37431081b707ea 0xa8c12c811f03b2))) (q (q (w 0x44c2ce81230846 0xef43be40218266 0x48e099859d023e 0x842e580c50871) (w 0x6de30082fc8307 0x8601081830245 0x841de860704a5 0xd6c17341238b92)) (q (w 0x94c20f813306da 0x31c2ef41838b92 0x3640b781d903b6 0x3662e4841f0306) (w 0x1c08d86570d9d 0x19841b680030016 0x3641e380cf018e 0x8409b85cb0266)))))) (q (q (q (q (q (w 0xdf427040cf8246 0x1d541ac825281b3 0x5bc0dd412382ee 0x5de067813303b6) (w 0x20c2091c0210245 0x5dc09181d9018e 0x1142ca4123826e 0x93412882690092)) (q (w 0xe0c13b837503ea 0x1d7414f80210846 0x33c0918601015a 0x1d742c7864702ee) (w 0x12609980cd019e 0x46c006805f0cad 0x48e32886c300c2 0x60e24e806709d9))) (q (q (w 0x128423586390931 0x13a431c84708377 0x60c0dd806709e2 0x33c09b86170092) (w 0x5dc0638133019a 0x2b43ae80c707e2 0x126067860102ee 0x12403b82550739)) (q (w 0x33c3ae81370266 0x1bf2024c177015a 0x2b409980c7041e 0x5dc09f81428377) (w 0x124a09fc0cf0eba 0x11ac09f82710246 0x31c03281370042 0x48c270413f82ee)))) (q (q (q (w 0x4dc099802104e2 0x19c2f784710616 0x33c3ae80ad027e 0x4cc0638065019a) (w 0xdf4297412382ee 0x39c3b5817f0326 0x1240dd86170b1e 0x4cc06680cf0eba)) (q (w 0x4fe0bb8123026e 0x11f41be83b30a4d 0x124063813f02e2 0x4fe067875d02ee) (w 0x163c3b5837d0925 0x12409f84990246 0x4cc06680cf0eba 0x13a43b580d8827f))) (q (q (w 0x1d740248123027e 0x4cc067858f019a 0x4dc1c082ec819f 0x33e06781330042) (w 0x84067859f032d 0x120401a83ec8043 0x11042e640cf84ae 0x48e220855681b3)) (q (w 0x121a09fc0e706f6 0x18ec0b841438882 0x1104279417786f6 0x7c40cbc1d30266) (w 0x6bc0b987970246 0x55409e834f01b2 0x4aa06cc1d3029e 0x5c2091c13d085a))))) (q (q (q (q (w 0x17bc09180e706f6 0x74c09980d90b92 0x48e192881481b3 0xd2a095c0d9105d) (w 0x4cc1828661000e 0x4a4300814703a6 0x5da06cc12b01b2 0x4cc2f7842d0852)) (q (w 0x7640c685c903a6 0x1b12095c0d903a6 0x18040da816f0072 0xfd415c403983a6) (w 0x840e7805b0b3a 0x6d401c816b06da 0x5bc099812b0c02 0xe606c81d303b2))) (q (q (w 0x20bc01a837d0af5 0x3640ee80c70286 0x4c202dc03903a6 0x65c02d813f085a) (w 0x13a01cc039105e 0x112441c405b828e 0x4ae224851881b3 0x362098c3790071)) (q (w 0x4f60e981b5035e 0x8cc200810501b1 0xda409e86c1020b 0x20bc01c832306d6) (w 0x20ba09fc1310256 0x4f2082c13d020a 0x4c401c81d90226 0x47c082413d83a6)))) (q (q (q (w 0x4fc21185bf05a2 0x20bc09585cb027a 0x33c29541058262 0x20bc0828020819f) (w 0x1802082c1d30262 0xe601c810506f2 0xe430b837f0c01 0xe42db4105885a)) (q (w 0x43c30b411f885a 0xcf406c842d0072 0x10b401c86170f62 0xe140e981050b92) (w 0x20bc21680390c2e 0x3663ea8039823e 0x7201fc03f0155 0x41600380030b2a))) (q (q (w 0x128a08fc1270535 0x14a2095c49b080a 0x153a098c531080a 0x81c3c4813d880a) (w 0xe4313413f8262 0x51e01c81ee8287 0x13a0a7c2170a55 0x58c0274155851a)) (q (w 0x5c62ca804e82c7 0x7520bbc3a7062d 0xe9c0b541978072 0x6be01c830a82d7) (w 0x13a0dac039060d 0xa2c02741bb877a 0x7361d38292837f 0x13a0e7c291009d))))))) (q (q (q (q (q (q (w 0xe418441d1875e 0x59e0b3804e83a7 0x17a20b4c169009d 0x1a6402741d5874e) (w 0x7be1e7804e83bb 0x13a0f8c0390e01 0xe9c18741f58512 0x85e36c804e841b)) (q (w 0x13a10ec35d009d 0x28c027421b8436 0x8961d382988147 0x13a119c6c9009d) (w 0x1b140274237846e 0x9461d383a2849b 0x13a12cc74b009d 0x87c027425d8de2))) (q (q (w 0x9863eb804e843f 0x13a132c7d9009d 0x175402742778e06 0xa2e303804e8513) (w 0x15da146c6bf009d 0xe9c38442918072 0xa561d385fe8527 0x205a14cc3a710b9)) (q (w 0xe9c308429f874e 0x49e1d381268543 0x102004c0390011 0x15c02740418072) (w 0x961d3802480af 0xdca151c3a70c09 0xee402742a78072 0x246048804e855b)))) (q (q (q (w 0xa6a15bc3a70fe9 0x674027429b874e 0xb3e2f5804e833b 0x1022176c3a70cc1) (w 0xe415d42fd8072 0xc1601c84208577 0xc1e1d38039086d 0x110a0d2c0390349)) (q (w 0xe9c00e43098072 0xc2e1d38430803b 0x16d2187c0390665 0xa5c02743178072) (w 0xc8e1d38354852f 0x9ca198c435009d 0x106c02742738072 0xd1601c84768667))) (q (q (w 0x13a04bc097009d 0xe9c1b6434b8d2a 0x3f61d380fc869f 0x13a01cc0390765) (w 0xe9c08f43518e72 0x13e0d8804e823f 0x72a0d8c80908e5 0x5a423241c5838a)) (q (w 0xd661ee80d886ab 0x12aa1adc1550cf1 0xba40da435d851e 0xdce0fb858886db) (w 0x16e21bac01d01b1 0xe5e32985d30d06 0x2bc058848d08e2 0x1f6c26d40af815a))))) (q (q (q (q (w 0x2b41cb40b18172 0x2be05784a6872f 0xe7601b803b0b71 0x2b405380270135) (w 0x1ddc3064027815e 0x11c2013c0af004e 0x136a1cbc3970176 0x294044839703b6)) (q (w 0x2c2013c027015a 0x136c05b84710832 0x226013848d0172 0x2bc05c820909b5) (w 0x26a058c027091a 0x1e4c0ba886900a2 0x2dc05884db08e2 0x123405780ad0172))) (q (q (w 0x362013c089004e 0x1fda028c25700ee 0xdec2c84089870e 0x3341ee82370376) (w 0x26e35c817907c6 0x37c06b80dd1039 0x12144338864815f 0x3541d240b18a5e)) (q (w 0x155429780b104fe 0xdf40bc80cd09ae 0x2c61b7837b06fe 0x2c417482b50575) (w 0x16fc0bc80cd015e 0x20741d240af81be 0x16fc0578265043e 0xdbc06f80d701ba)))) (q (q (q (w 0x362057c7a30ca2 0x2ba04dc1c50136 0x26a057c36f049a 0x7204dc0af0542) (w 0x26e057809b06f2 0x4b2057c64b0645 0xe3c08580330396 0x2c601d862b0982)) (q (w 0x2c6058802b0b5d 0x8cc15f802706d9 0x2dc12c85b8816f 0x2de0aa82e302d2) (w 0x174206ac15505c5 0x5d62ee84d1018a 0x1d943c284151089 0x76e12a807682f3))) (q (q (w 0x125a081c2c30205 0x8340cd82e90e8e 0x95c287820103fe 0xe140e185c700ee) (w 0x38406d80df02ce 0x36c314871d0d1a 0x3640cdc0df01c2 0x8061c485408387)) (q (w 0xcc0c080650155 0x9bc3e9830101ce 0xe042e384e70c2e 0x8dc0b383850a4a) (w 0xc9418f88570706 0x66c06f80e101b6 0x8262e58545085e 0x150c20285cb0a99)))))) (q (q (q (q (q (w 0xde42a142098412 0x8242e585cd080a 0x82606f80e101b6 0xaa40bd818d0eb1) (w 0x185c3e9852501ce 0xf8c1bf837b06fa 0x8dc14184e70b8e 0xc7c07085fd02ce)) (q (w 0x66c06f832501b6 0x70e10481c282f7 0x5ec1bd87d307b2 0x5ee07080df01b6) (w 0x8263ef82d50799 0x14ca100c3d90401 0x8242a5420d846e 0x139c1f183d70a66))) (q (q (w 0x125c30784b08413 0x36c31480b90166 0xffa059c0df01c2 0x18a419083250b02) (w 0x151406f80e101b6 0x149405983c502f6 0x152c2998541070e 0x59c1e883db07b2)) (q (w 0x185c104817b0a8a 0x59c10440b38336 0x2ce0e180b30402 0x9bc1f4840b0605) (w 0x6841c085250fa6 0x24435583830a96 0x215c20285fd0a86 0x172c2e680b30266)))) (q (q (q (w 0x36407080df01b6 0x9041e5417b8a8a 0x3041c2804b02ea 0x72436f8257099a) (w 0x4cc27381ff00ee 0x8320bac5cb0166 0xc9418f83dd07c6 0x66e059813309ce)) (q (w 0x5d60cd817502f5 0x150c0bdc40501b1 0xf842e585cd06f2 0x36c06f837b0fa6) (w 0xdfc26681c901c2 0x2cc09984e702ea 0x1740f6857e8167 0x37e0a4816681b7))) (q (q (w 0x38600481850511 0x5aa0a4c75d0555 0x1420bac11b01ba 0x1461c38821003a) (w 0x37a0cdc0810855 0x2e40d740df8102 0x2043a183df0586 0x2e613580df0336)) (q (w 0x37e0fc829d0971 0xfe41da81790369 0x4042e780ad01c2 0xc8c13480a705d2) (w 0xe1c004823d0786 0x11400d807d00e2 0x2e41c1805d0102 0x1f402e81ed001a))))) (q (q (q (q (w 0x109c2dc404586fa 0x11a4111856f0716 0x11402e825700ee 0x2e61be823d00fe) (w 0x123a044c0450111 0xcdc18282c30612 0x7341018277045e 0x37c05980cd03da)) (q (w 0x52406682830132 0x1dc1c5825f0c2e 0x334141806504ae 0x224007801905be) (w 0xdf41c3805d010a 0x8d411d80450172 0x4bc311812a8133 0xe1c06c80cd0092))) (q (q (w 0x1dc11d808906fa 0x264022828304ae 0x7b411e86188093 0x8f437140498092) (w 0x1260f6804900de 0x102044c27b0fed 0x15cc11483f90eba 0x6403782690dee)) (q (w 0x5d40aa817103a2 0xe2c1c182e500ba 0x2cc02281ed0092 0x10416081b68033) (w 0xff406682e505d2 0x30c047808d03a2 0x29c02e80850646 0x4022804906fa)))) (q (q (q (w 0xdd40aa40198032 0x95c03b83830032 0x36c02283870112 0x2b406d80a68033) (w 0x2cc10140198032 0x12605985be808b 0x1b0202ec0b301c5 0x2cc37340858166)) (q (w 0x26605982168113 0xb5a05cc0b30439 0x2cc06940db8166 0x28e05980a281a7) (w 0x1be206fc0b30955 0x2cc12e40e18166 0x406059826081c7 0xab202bc0b300ad))) (q (q (w 0x2cc13e41498166 0x5e6059843c82eb 0xcc20cdc0b30729 0x2cc04b41a18166) (w 0x2ce059835c812f 0x3740cf80e10565 0xdfc19784c2836f 0x14441f081e703c2)) (q (w 0x78419741c386f6 0x15c428441cd83ce 0x7840e68511070e 0x130c0e1851703c6) (w 0x78c0f08570839b 0x14441c381ff8a12 0x70c28b81cd07c2 0x70c0ff8516839b))))))))) (q (q (q (q (q (q (q (q (w 0x70c1c581cc8387 0x70c0b384dc8387 0x2261788088839b 0x2d60f882bf0169) (w 0xeb20ffc5710a2d 0x7960e681e503ce 0x74284837903fd 0x7340f181e10036)) (q (w 0x7fa0e1c1c309ba 0x78c0f0850906f6 0x70c0f283d90a22 0xf642888387039a) (w 0x70e0e681c303ca 0x16b2075c0eb00b9 0x100c00e80830232 0x384006408382ca))) (q (q (w 0x20c0c581190226 0x100c290818d02ca 0x1ec06f4083803a 0x121a03dc2c7051e) (w 0x2b409985070522 0x38403d868e81c3 0x2042cb80a50106 0x10cc078801b0806)) (q (w 0xe042ab407b803a 0xcc321408381ce 0x45c30b807f0156 0x1484320800d0866) (w 0x1ec279801d0232 0xec05540e18806 0x3820e6c07f01e3 0x10cc08b86170106)))) (q (q (q (w 0x100c03d84f3003a 0x2aa03dc01d06be 0x2ec22340838066 0x158c28084ed0902) (w 0x3862c8811c8177 0x47609981b30995 0x6ce099837f06e1 0x1efc24581c90919)) (q (w 0xc4c1db816283c3 0x12fc26c84d70e76 0x79605681ae83c7 0x1b7c06386fd04e2) (w 0x79e099837f00ee 0x6cc196812307f9 0x13c20ffc1e7057e 0x7fc0f182018392))) (q (q (w 0x79c16581b3065a 0x78e1bf813303c2 0x78c0ec812304c5 0x6cc36581b3065a) (w 0x39401982488247 0x31c1d586ab02d6 0x1b7c091807704ae 0xc406381530266)) (q (w 0x39602581230dbe 0x1ecc3e841538042 0x83a0d9c07703b6 0xb4a0f1c4810f0a) (w 0x48c03b81e30366 0x31406380ad02a6 0x39607286df0182 0x6bc3e883531089))))) (q (q (q (q (w 0x4dc06080c5015a 0x48c03b82570756 0x30602586df018e 0x7920a9c20109ad) (w 0x48c03b82570756 0x7620d9c6df018e 0x84145803100b6 0x33202dc0e50246)) (q (w 0x7240d980b70586 0x394091805b00da 0x16e060813303c2 0xeac02d844d02a5) (w 0x2b406081e1018e 0x4cc03b82570dbe 0x942fb405b8246 0x62c0b385970026))) (q (q (w 0x71c040804b02ca 0x49c055402580b6 0x2aa012c189004a 0x9438f880f0f16) (w 0x59c159805b038e 0x7b413a402582ca 0x95c2ee80ef00db 0x19e2060c02500ee)) (q (w 0x1b437140e583da 0x1f4012807704ae 0x9601281150182 0x169a036c1b701d5) (w 0x61405540c182ca 0x10c06040eb804a 0x71c26481e901d6 0x10e02d80250062)))) (q (q (q (w 0x1dc12b80e50019 0x45c08a81e902ca 0x39605681da8183 0x29407283790239) (w 0x95c0b2811e81cb 0x3ac0b380250062 0x6a426b403180ee 0x44c072868d058a)) (q (w 0x4d432f80430062 0x3ac015871f004a 0x5bc060805b038e 0xb0c1334025804a) (w 0x12c066803f00ca 0x16c2f083890e36 0x9cc0e54031804a 0x17840e2837f09da))) (q (q (w 0xfe03b802500b6 0x1b7c06180310919 0xc602d81c5004a 0xa6c10280330ae9) (w 0xafc2e08289022a 0xe2438d820704ae 0x13cc03b804b019a 0xc4391803f06c6)) (q (w 0xe1433d837f09da 0x16c0e281350bc2 0x13b40138255004a 0x16c2f081c506fe) (w 0xaba013c077004a 0x13c2021c05b004a 0x1344140829b049a 0x12340218065045a)))))) (q (q (q (q (q (w 0xd841b184f3004e 0x1c6c0188723007e 0xdfc33d84ed0712 0x71403b8257070a) (w 0x16c2f0804b019a 0x9e0a38025804a 0x50a018c02501b1 0x212c29a403f804a)) (q (w 0xc3c13884128087 0x14ba02dc025034a 0x940bd4077889e 0x366012817c8183) (w 0x37a072c2d50695 0x37e29c828f042a 0x20b425d885b00ad 0xf6c06f84ec80af))) (q (q (w 0x5c402b800707ba 0x2e003800b0006 0xc202bc025060d 0x17c0b4800b01fa) (w 0x2c20b86788017 0x1822005c05f000e 0xfc276405f804a 0x3ae012812c81bf)) (q (w 0x5fa077c025032d 0x940c040fd804a 0x4760e18454822f 0x185a08fc0250c29) (w 0x941534123804a 0x4b601284a8824f 0xc5a09ac0250349 0x941a24143804a)))) (q (q (q (w 0x54e01286a4828f 0xd620b7c0250b45 0x12ec0184025804a 0x5f61a8871282f7) (w 0x11a20bfc3550245 0x5f6005817d04b2 0x18a0c0c38b0245 0xf4c02f406387aa)) (q (w 0x6163ff83be80bf 0xc20b7c3d502dd 0x15c0664189852a 0x65e00e80308317) (w 0x65a0d2c8210061 0x6436141b38706 0x48a0dbc23d05ce 0x211434f41c3870a))) (q (q (w 0x128c03381c58a7e 0xb6c23241c78a7e 0xfec09185750a42 0x193429f8271038e) (w 0xc020e3c53f04e2 0x14fc13880838106 0x9c403280828393 0x1c40e440838a7e)) (q (w 0x71c2798083038a 0x20e032811680e3 0xc20e2c37f0245 0x1fdc01841c78806) (w 0x2ce03c80b28393 0xc20e5c2a30061 0xe24091403d807a 0x78603d803083b7))))) (q (q (q (q (w 0x1fc05f86fb0639 0x3f205fc833057a 0x41c18a40fd831e 0x492011c0230802) (w 0x6dc28f4107818a 0x9c429483570ba6 0x11fc0628187035e 0x24c29b4107820e)) (q (w 0x41c108855d0582 0x41e17480d48127 0x147a092c12d0abd 0x1e415c412d84b2) (w 0x12c3b241e3851e 0xdfc2ac41e58126 0x14a40f2818704aa 0x15e00e805683cb))) (q (q (w 0xc20f2c38b03c9 0x79e0998387096a 0x19c29b86ab0cd9 0x5c408b84eb00ca) (w 0x112c28a801d036e 0x153c07380930936 0x12d427581e50246 0x7960f38133070e)) (q (w 0x1d94096c2330259 0x7428a8105057e 0xd6c00e825883cf 0x19e20ffc01d03ca) (w 0x14dc020802f07d6 0x13ac0c381e703fe 0x794049849b0266 0x153c1bd855883cf)))) (q (q (q (w 0x14dc3b2802704aa 0x7942948093030e 0xbbc0ac84b2804f 0x6d423f85591052) (w 0x126c0c3803904aa 0x79429483e50126 0x13ac1ee812c8073 0xe415f80310266)) (q (w 0x79c01381e50652 0x9c21d8030804f 0x7408040398266 0x19403385370072) (w 0x24c24d813309d6 0x4b60c980d88073 0x9c2ae843b0072 0x4cc27580930936))) (q (q (w 0xe60878122804f 0x9dc167833f0091 0x43e14980308127 0x66408f840d00c5) (w 0x13b2031c3d50062 0x75c356411f8ef2 0x54e0a981b482b3 0xa5a0c9c0210255)) (q (w 0x117408e4199837e 0x90c175826d00aa 0x144a02ac1b5035e 0x9542a8411d822a) (w 0x209c23841b58a4e 0x1b4415d852e837f 0x36c1b480e283cb 0xfc06640e385b2))))))) (q (q (q (q (q (q (w 0xaec0f2856283cf 0x7fe1c0819683cb 0x121a100c06501b1 0xb4400b407180e2) (w 0x7e41688148802f 0xb3411f414983ee 0x26411541f7850e 0xfe2101c1550376)) (q (w 0x5540dd8099034e 0x10c2c281ae8133 0xc3c02d875e8087 0x69e033812c80b7) (w 0x81631181850925 0x3e2074c0e90245 0x11c09140f98252 0x136094804c808f))) (q (q (w 0x48a08dc1290235 0x4ec0914115822a 0x4e609c81228277 0x3da0adc12902b5) (w 0x1dc409140f78252 0x83609488308413 0x48a107c5dd0245 0x7a409142118b4a)) (q (w 0x85616d812283d3 0x48a090c1290241 0x4dc091404b8096 0x47608e8122826f) (w 0x48a00bc129002d 0x7dc02241238ba2 0x13da094c08503f6 0x14140fbc5010656)))) (q (q (q (w 0x2ee08580ba83f7 0x22210bc0c309a1 0x9e422b408983f2 0x121a0fcc50108e6) (w 0x81c02a421d8cd6 0x2260fe808880ab 0x1dd200bc33f002d 0x7f60a087790c7a)) (q (w 0xc2103c3c50c61 0x170412a421f8f76 0x1c42ab422989c2 0x324122842480e3) (w 0x1a2064c34105f2 0x141a034c34105f2 0x94a0c8c4050322 0x8a4276422b8376))) (q (q (w 0x6a407482b28453 0x8b6038853081d3 0x4e402e819f0565 0x5b2074c0e90072) (w 0x60433c829b0276 0x4e602581c3022a 0xb043ae82150239 0x5bc1c8411d8096)) (q (w 0x794174828d023a 0x33409b81c503f6 0x11c00641378096 0xc1403280ab041e) (w 0x4dc0f781cf023a 0x3340c081dd0b16 0x4e40e183190096 0xa0c10a8204826f))))) (q (q (q (q (w 0x12c066867902e2 0x824107413b8386 0x714114813b0002 0x4dc082811d0302) (w 0x12c06681390386 0x1c1c023831c823b 0x2b40918211014e 0x2208ec1c3023a)) (q (w 0x2608e81e9038a 0x5fa08ec04b0391 0x4760e1811d003a 0xa6c0e280390455) (w 0xe6000804b0006 0xe409f87270255 0x85405580650392 0x6040e1811d008e))) (q (q (w 0x12c3fb80cd0012 0x3a426f80aa8073 0x260048039022a 0x141a01cc12b0061) (w 0x64430e4047880a 0x260ed80088097 0x141a074c44f0199 0x13fc28084f70ada)) (q (w 0x13ac0df84f2822b 0x89c08b411d89da 0x5cc415412389b6 0x4e6118830c826f) (w 0xaca09dc6590da2 0x1bca076c1a901da 0x6a43ab82b30692 0x63418882b282db)))) (q (q (q (w 0x5be12a8779057e 0x5ce0798213056d 0x7fa0bfc1b70c35 0x6ac159418187b6) (w 0x2140f1800c831b 0x1aa042c0cd039a 0x1ae042820b01e2 0x29c05280110099)) (q (w 0x2ac179804c8023 0x216004807301a6 0x3d40b6878b01ed 0x21406681ab031a) (w 0x1ac00880d101b6 0x1a434b81190702 0x32035c009003a 0xca40e680490ea6))) (q (q (w 0x29c01b800c810b 0x5dc00b808481a7 0x21606683810012 0x59414d81cd0019) (w 0x14e40b784f881ef 0x5e407b416d8a46 0x216042838101da 0x216042806b0349)) (q (w 0x594040868f0155 0x95415f81fc81ef 0x14e427c826f02df 0x2404280f70a46) (w 0x3411c8044810b 0x5c19480890092 0x3341c0800902ee 0x5c001816a802f)))))) (q (q (q (q (q (w 0x1d0200bc381067a 0x1a2c0b986eb0212 0x3b40bc816d02ca 0x34200bc009002e) (w 0x20403a80a500d2 0x14e40b784f8808b 0x5c0d280450a46 0x2403580850756)) (q (w 0x30c01b8334802f 0x2aa022c0d3001a 0x1ae004804d0dc6 0x5a03ac03301d5) (w 0x89c39340858302 0x22615281d7091e 0x340b0834f082d 0x1bd40b540ed8232))) (q (q (w 0x3b40018323048a 0x5a076c017054a 0x186a00bc0ed00ae 0x2441e80578232) (w 0x3b4089806c81db 0x240428017107a 0x21606681e1002f 0x13cc276840f09d5)) (q (w 0x2141ee84db094e 0x5c06680bf0702 0x2ac10b80a6810b 0x6040424037806e) (w 0x5ac06e811a810b 0x13436a800c817f 0x47206ec1190012 0x74085803107ba)))) (q (q (q (w 0xe040428009002e 0x13cc4228720810b 0x2084201830b0f12 0x2240a580ed819a) (w 0x2c1a681e1019a 0x3b401840899042 0x2240068653039a 0x208400b80090232)) (q (w 0x2144108197010a 0x3de03d81a48113 0x5c07b81c70459 0x21604480851042) (w 0x2112044c0b10a01 0x8b413781f10672 0x100c0e0807b0a62 0x21400b81ff0062))) (q (q (w 0x165c015868a81ef 0xe042cd85368227 0x75429f85230a72 0x4760b283db0226) (w 0xadc08486b702d9 0x3cc3a080f5002a 0x2408e80010006 0x3dc1ed8085002e)) (q (w 0x216c13780b4802b 0x3dc00a8299052a 0x5e1c38015810a 0x5c41081b30029) (w 0x1b0c0b2868a802f 0x622002c0050102 0x5c002801b070e 0x65a002c187002a))))) (q (q (q (q (w 0x56151800d0232 0x2cc1234017800a 0x140fd401b80f2 0x2ce0a08126810b) (w 0x1c1a6804d0ae9 0x140598084816b 0x21600480b50016 0x5c042801b0199)) (q (w 0x2ac03f80e8802f 0x14041e485050162 0x1d4055401b8006 0x6c0a080b300de) (w 0x6e00b80050012 0x5c00481cd0175 0xc1203ac01b000a 0x2c615180858306))) (q (q (w 0x194c085814f01d5 0x1d406681a30162 0x1400b80090036 0x6e05086d4802f) (w 0x1400b82a30365 0x1d63bc817a802f 0x81a02bc0570039 0x204018829f04de)) (q (w 0x15c0028081821e 0x1402b821f002e 0x15e00b817f002e 0x11443de80c90e55) (w 0x148a009c01300f6 0x96c0d7852f0582 0xc00983230462 0xcc07880a500c2)))) (q (q (q (w 0xeac040807d0156 0x1ee03e806101e2 0xcc0018013015d 0x1eec018852b0756) (w 0x2ac05280f100f6 0x1402b807d00c2 0xc52002c2b5002e 0x4e0298157073e)) (q (w 0xdec03482f70251 0x3440ba8012802f 0xa1c0398023002e 0xb9405580a70562) (w 0xa4015832305ce 0x4e002800d005e 0x8e3e280fd0925 0xa600283790651))) (q (q (w 0x46400640138026 0xa4009801480a7 0x561bc80048027 0xc0008009017e) (w 0xc6c00640138026 0x2543c540298652 0x2ac052809d01a2 0x403e80f10536)) (q (w 0xca400980690052 0xca40894029802a 0x15c18d829a80af 0x5c04f40578652) (w 0x3ec1bb401780da 0xb740de865d064e 0x16400b83730afa 0x5743c5809501a2)))))))) (q (q (q (q (q (q (q (w 0x2ac052809d050e 0x1f407886790536 0xca401480570002 0x4e00a8013000a) (w 0x1200ac1b70dc5 0x1bea002c01306fa 0x4e02980dd018e 0x3b402d80c70ce5)) (q (w 0x3341ed80210336 0x4c1c080050266 0x140048053016a 0x4cc09b816a8027) (w 0x56c0ef805c802f 0x941ce402984a2 0x9609980c7014e 0x1ac0e581110051))) (q (q (w 0x740998017004a 0xdec00280130012 0x4c00e8133034a 0x31c0264017800a) (w 0x1c03c86fb0156 0x62c0028009002e 0x140998013003a 0x764106816a800f)) (q (w 0xc0e68133044a 0x4e00280070012 0x4cc1b382ed083d 0xe04410801303c2) (w 0x140998009017e 0x4e00380030002 0x5e063803b014d 0xeac1c080ed0269)))) (q (q (q (w 0x4cc06683db0042 0x44062801306f2 0x240038001002e 0x400180bf000a) (w 0x140998009000e 0x32003c3830007 0xfbc0db80150036 0x4e06381508023)) (q (w 0x14099800700a1 0x14c2001c2b50006 0x159402e4005843a 0xec424c4007829a) (w 0x9da00bc009031e 0x88200dc1bb1002 0x58c0fa86ab0132 0x88a00ec0030632))) (q (q (w 0xc0aa81010cfa 0x61c3fd80d4804b 0x13dc014c00302fa 0x13604181008077) (w 0x141c27e83e10181 0x13fc01d820306f6 0xe32012c003004a 0x5f201dc3790702)) (q (w 0xb2c0c384f704aa 0x16a2028c48f0a0a 0x61c0018507020e 0x74032812c80a7) (w 0xec028805306f6 0x32c2f385050596 0x136c2478003004a 0x9617e848e803b))))) (q (q (q (q (w 0x941e4837b02b1 0x7406684db030e 0x202c1b2401d891e 0xc0b340258216) (w 0xc7200ec01d0077 0x5a4080867d00fe 0x1b5a028c00302aa 0x1de2029c2c305fe)) (q (w 0x24029848d002e 0x61c00bc7f7019a 0x3f2029c065003a 0x13b424e80578b62) (w 0x74004806500a6 0x21c12a40538fee 0x2b4066826f002e 0x5e05280ab0066))) (q (q (w 0x13b424e818300ad 0x740048053002e 0xe042c987f7019a 0x5e028801d0012) (w 0x5f40c380290751 0xa6004801d0006 0x14e054802f06b5 0x6c0dc80d704a5)) (q (w 0xa400181bb067a 0x4ac01f4057802e 0x52a01fc24f091a 0xfc270813107c6) (w 0xfc1e080de807f 0x7400b818700ae 0x5e01480cd0012 0x61c3ae87790109)))) (q (q (q (w 0x32c01480cd0b1e 0x5e00e8009002e 0xa6001837900a5 0xa0c19982bf0309) (w 0x33400d819d0372 0xc409f86ac8037 0xb0c02a40398072 0x139424684e909e6)) (q (w 0x58c35c801b0072 0x1fdc1bc8187019a 0x5c001837b0052 0x138403380228037) (w 0x334004801b0926 0xdec00e80290fee 0xa400b401b802e 0xa61bc80168047))) (q (q (w 0xc417081a70255 0x104017811a8073 0x61c3ae809b0012 0x5c00d80230052) (w 0x6c2c780cd0072 0x482017c0230052 0x1140ba80ab001e 0x19cc068839d006e)) (q (w 0x18c27980c90436 0xca4017848d09e2 0x33400b801d0006 0x8c01480090036) (w 0x5e1c1800f8076 0x136c27e805f0a09 0xe1c007401b891e 0x136c0a384fc803b)))))) (q (q (q (q (q (w 0xa608f80088047 0x332017c37d001d 0x59c26d804d0246 0x13f41f080e70006) (w 0x74004816709b6 0x18400640398006 0x5a400c800d836e 0x660018319033a)) (q (w 0x4bc09582ff0781 0x5c41f787f70062 0xdf40048167036e 0x5c01c80190006) (w 0x33200cc00f003a 0x3c0b3801b0022 0x2400e80190006 0x414100800c8037))) (q (q (w 0x1644065800900ea 0x3c0b3801d0032 0xbc00b801b0006 0x6c0658028802f) (w 0xc0b38019002e 0x3e0c3800f06fa 0x25a00bc13d0aad 0xc0a481550cea)) (q (w 0xcc14280a68033 0x104137823104b6 0x8442285310782 0xdec01384050032) (w 0x3c00483870702 0xd7c04882e68037 0x7600781330006 0xc008c01100a5)))) (q (q (q (w 0xa603383b0804f 0x840668193002e 0x2400d801d004e 0x5e217800f0266) (w 0xde400480290369 0x4cc0668381085e 0x5c028875d001e 0x128407f84888037)) (q (w 0x840cd801b0946 0x1440078133019a 0xb8200dc383002e 0x840668193034e) (w 0x6c008842f0266 0x460078003002e 0x4cc1c080510391 0x79a00bc011001e))) (q (q (w 0x4400781330032 0x5e00b80268033 0x66c02d80c7000d 0x8400181630022) (w 0x4cc00b87f7019a 0x10a003c019001e 0x184032811701ce 0x1fdc0db801302e2)) (q (w 0x2400c8133002e 0xc007800706fa 0x2da003c011007a 0x1c00781330006) (w 0x33408184f28023 0x129c24680110042 0x3c099819b000e 0xdac1264007830e))))) (q (q (q (q (w 0x1c001804f0342 0x3e003800301c6 0x9da008c2c102a5 0xc04980db05ea) (w 0x92c17d4013800e 0x6640aa82e305ce 0xd0c16740178006 0xc0ce80b905b2)) (q (w 0x12c1704019800e 0x1f142c3852e8037 0x8602384fe803b 0x9e32c813903a5) (w 0x182014c279006a 0x6dc0a2802f80de 0xee01481f28073 0x30c32986830289))) (q (q (w 0xf0401c81310076 0x41400380090026 0x7da01cc38106f6 0x1cc03780cd002a) (w 0x1c28280890156 0x1cc080403d820a 0x3ba01fc0070006 0x50401380350362)) (q (w 0x30c1d58077006b 0xf400380090ce6 0xfc06680390702 0x30c08580ee8083) (w 0xcec06c8065014a 0x1c004804109da 0xe41c0803d085e 0x3403780148073)))) (q (q (q (w 0xe0408280070072 0x1a0c2eb400d86f6 0x141c0fc80c30ca6 0x56004800709fe) (w 0xc41f1813b0b85 0x294053806f0066 0x1201cc0cd000e 0x160a081250cca)) (q (w 0xb242de840f094d 0x2f41d5800507c6 0x33400380390186 0x5c2002c0090652) (w 0x14017c1b7005e 0xfc066801501be 0x4c00680070006 0xdc23440058702))) (q (q (w 0x10fa005c00b0ca6 0x14006803f0b1e 0xc01740058012 0xdec002400d800e) (w 0x3441e4005856a 0x3e0028009001e 0x117c2fd80330359 0x194c0618037014e)) (q (w 0x2c0668007069a 0x2e002800700a2 0x4e26d802509f9 0x1da00ac00302e1) (w 0x1bc0558033004e 0xeac0038119002a 0x2c0078051019a 0xeac02880cd019e))))))) (q (q (q (w 0xe0c00280090016 0x194c1a680d28017 0x7200ac0070186 0x3340678229006a) (w 0xc1d5801300a6 0x3c0058015000a 0x11b2005c00d0012 0x1c0af84ad0052)) (q (w 0x8b4007c009032a 0x5f406780cc803b 0x8b400780ce804b 0xeac0098051019a) (w 0x2400a80050016 0x183c00b400f8706 0x9400e8319000e 0x1400183ab022a))) (q (q (w 0x54085800f0016 0xec1e040138012 0x45400980e10262 0x3c00a810b001a) (w 0x61c00280090016 0x392006c3790017 0x3e001800700e6 0x50a009c0210045)) (q (w 0xc420281f30bea 0x8b43fb80090026 0x3418c8019001e 0x57c00a80050016) (w 0xf800e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1589363),(2,127006613700790),(3,1589400),(4,1589294),(5,131954416025782),(6,129205636956342),(7,9187406396896109314080),(8,37783470306982682289438752),(10,1589393),(13,76171477274730072119910455),(16,1135035761843724352),(24,999542),(36,139103053611202),(41,128657290543218),(46,12081004712),(56,9298194958721318092879),(81,1139522869334130802),(102,14362787926),(124,1035927981061619759),(151,1135035761172635702),(152,1135035762783248462),(179,1499250),(195,33),(232,16443400306),(268,1035945575865442438),(288,1053955576194228362),(368,1135043461243691128),(457,13020700825),(549,15704957051),(712,136354878374007),(825,1589408),(827,139104597393546),(828,128656954998922),(881,106662762463366),(886,1139544862318362829),(977,139104395952301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x4e006800300a5 0x29c055808f045d 0x7c000802d0432 0xe6c1cc80a30482) (w 0x74402e841d0dda 0xc17182e50f46 0x8ba000c44b000e 0x1741a3810d0742)) (q (w 0x23c045808d0222 0x1b8c07c82190ce6 0x112c003800900de 0x19e2000c0010092) (w 0x2ac015867703a2 0x4c00580030002 0x1644018800d000a 0x332000c005001e))) (q (q (w 0x4bc00d80710022 0xb84098802100a6 0x3c2c880010062 0x540028003001a) (w 0x59c0c3800b06fa 0x600383930006 0x7ac000400383da 0x400182e68003)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h48 h79 h93 h94 h95 h109 h111 h112 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u89 := (R (R (R (R u93 (R Z1496 u77 77) 93) u94 94) u95 95) u125 125)
  have u85 := (R (R (R (R u93 (R Z1497 u77 77) 93) u94 94) u95 95) u125 125)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1023 85)
  have u25 := (R u89 Z1235 89)
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577541 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1742 98),(R (R Z3122 u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u79 Z557 79),(R Z2059 u112 112),Z3914,(R u79 Z557 79)⟩,⟨(R u82 Z1000 82),(R u63 Z2399 63),Z4075,(R u82 Z1000 82)⟩,⟨(R (R Z1367 u25 25) u155 155),(R u127 (R u119 Z2843 119) 127),(R (R Z1367 u25 25) u155 155),(R (R Z1367 u25 25) u155 155)⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1827 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z188 u66 66)⟩,⟨(R Z723 u94 94),(R u98 Z2157 98),Z3938,(R Z723 u94 94)⟩,⟨(R u85 (R u82 Z1108 82) 85),(R u98 (R u82 Z2583 82) 98),Z4102,(R u85 (R u82 Z1108 82) 85)⟩,⟨Z1425,(R u119 Z2895 119),Z1425,Z1425⟩⟩,⟨⟨(R u79 Z335 79),Z1901,(R u63 (R u48 Z3267 48) 63),(R u79 Z335 79)⟩,⟨(R u79 Z806 79),(R u48 Z2229 48),Z4019,(R u79 Z806 79)⟩,⟨Z1191,Z2682,Z4142,Z1191⟩,⟨Z1519,Z2995,Z1519,Z1519⟩⟩,⟨⟨(R Z509 u66 66),Z1988,Z3765,(R Z509 u66 66)⟩,⟨(R u82 Z914 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4038,(R u82 Z914 82)⟩,⟨(R u93 (R u89 Z1267 89) 93),Z2753,Z4162,(R u93 (R u89 Z1267 89) 93)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 Z3036 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1777,Z3177,(R u65 Z30 65)⟩,⟨Z594,Z2093,Z3918,Z594⟩,⟨(R u82 Z1011 82),(R (R u48 Z2459 48) u176 176),Z4079,(R u82 Z1011 82)⟩,⟨(R u89 Z1381 89),(R u127 (R u119 Z2850 119) 127),(R u89 Z1381 89),(R u89 Z1381 89)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u98 Z1837 98),(R u63 Z3233 63),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z2191 u171 171),Z3946,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1129,Z2603,Z4109,Z1129⟩,⟨Z1429,(R Z2933 u185 185),Z1429,Z1429⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1932 98),(R u63 (R u48 Z3272 48) 63),(R u79 Z344 79)⟩,⟨Z814,(R u48 Z2241 48),Z4023,Z814⟩,⟨Z1213,Z2693,Z4148,Z1213⟩,⟨(R u63 Z1571 63),Z3013,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z2006 u111 111),Z3866,(R u79 Z539 79)⟩,⟨Z948,Z2329,Z4044,Z948⟩,⟨(R u93 (R u89 Z1280 89) 93),Z2787,Z4166,(R u93 (R u89 Z1280 89) 93)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3092 u188 188),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1790,Z3187,(R u65 Z125 65)⟩,⟨Z601,(R u109 Z2109 109),Z3927,Z601⟩,⟨(R u93 (R u85 Z1057 85) 93),Z2499,Z4091,(R u93 (R u85 Z1057 85) 93)⟩,⟨Z1401,(R (R Z2880 u55 55) u184 184),Z1401,Z1401⟩⟩,⟨⟨(R Z296 u66 66),Z1852,(R u63 Z3239 63),(R Z296 u66 66)⟩,⟨(R u48 Z792 48),Z2200,Z3954,(R u48 Z792 48)⟩,⟨(R (R (R Z1155 u21 21) u55 55) u151 151),Z2623,Z4113,(R (R (R Z1155 u21 21) u55 55) u151 151)⟩,⟨Z1436,(R u89 Z2958 89),Z1436,Z1436⟩⟩,⟨⟨Z382,(R u98 Z1943 98),Z3495,Z382⟩,⟨(R Z829 u112 112),Z2257,Z4029,(R Z829 u112 112)⟩,⟨Z1224,Z2700,Z4154,Z1224⟩,⟨(R Z1629 u160 160),(R u63 Z3019 63),(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨(R u79 Z544 79),(R u48 Z2020 48),Z3901,(R u79 Z544 79)⟩,⟨Z961,(R u109 Z2361 109),Z4048,Z961⟩,⟨(R u89 (R u82 Z1322 82) 89),Z2795,(R u89 (R u82 Z1322 82) 89),(R u89 (R u82 Z1322 82) 89)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3111,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1798,(R Z3201 u190 190),(R u65 Z129 65)⟩,⟨Z616,(R u98 Z2145 98),Z3934,Z616⟩,⟨(R u93 (R u85 Z1069 85) 93),(R u34 (R u18 Z2551 18) 34),Z4096,(R u93 (R u85 Z1069 85) 93)⟩,⟨Z1413,(R u119 Z2886 119),Z1413,Z1413⟩⟩,⟨⟨Z330,(R u109 Z1887 109),(R u63 Z3246 63),Z330⟩,⟨(R u48 Z796 48),(R (R Z2219 u111 111) u123 123),Z3959,(R u48 Z796 48)⟩,⟨(R u85 Z1167 85),Z2652,Z4120,(R u85 Z1167 85)⟩,⟨Z1441,Z2977,Z1441,Z1441⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1979 u55 55) u167 167),Z3639,(R u65 Z441 65)⟩,⟨(R u82 Z907 82),Z2269,Z4033,(R u82 Z907 82)⟩,⟨Z1228,(R u119 (R u85 Z2730 85) 119),Z4158,Z1228⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 Z3029 63),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R u48 Z2031 48),Z3907,(R u79 Z551 79)⟩,⟨(R Z969 u81 81),(R u109 Z2365 109),Z4068,(R Z969 u81 81)⟩,⟨Z1341,(R u127 (R u119 Z2834 119) 127),Z1341,Z1341⟩,⟨(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R Z1745 u66 66) 98),(R u63 Z3125 63),(R u65 Z25 65)⟩,⟨Z558,Z2064,Z3915,Z558⟩,⟨(R u82 Z1007 82),(R (R u48 Z2456 48) u176 176),Z4076,(R u82 Z1007 82)⟩,⟨(R u89 Z1369 89),(R u127 (R u119 Z2846 119) 127),(R u89 Z1369 89),(R u89 Z1369 89)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1828 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z191 u66 66)⟩,⟨(R u79 Z755 79),(R u98 Z2160 98),Z3939,(R u79 Z755 79)⟩,⟨(R u85 (R u82 Z1109 82) 85),(R u98 (R u82 Z2586 82) 98),Z4103,(R u85 (R u82 Z1109 82) 85)⟩,⟨Z1426,Z2897,Z1426,Z1426⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1910 34),(R u63 Z3269 63),(R u79 Z340 79)⟩,⟨(R u79 Z808 79),(R u48 Z2230 48),Z4020,(R u79 Z808 79)⟩,⟨Z1192,Z2690,Z4144,Z1192⟩,⟨Z1520,Z2997,Z1520,Z1520⟩⟩,⟨⟨(R Z510 u66 66),(R u119 Z1996 119),Z3813,(R Z510 u66 66)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z4039,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u93 (R u89 Z1268 89) 93),Z2755,Z4163,(R u93 (R u89 Z1268 89) 93)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3037 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1780,Z3183,(R u65 Z32 65)⟩,⟨Z596,(R u109 Z2096 109),Z3922,Z596⟩,⟨(R u82 Z1012 82),(R (R u48 Z2460 48) u176 176),Z4080,(R u82 Z1012 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2852 119) 127),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u98 Z1839 98),(R u63 Z3235 63),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z2193 u171 171),Z3948,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R (R Z1151 u21 21) u55 55) u151 151),(R (R Z2615 u55 55) u179 179),Z4110,(R (R (R Z1151 u21 21) u55 55) u151 151)⟩,⟨Z1430,(R (R Z2935 u25 25) u185 185),Z1430,Z1430⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1936 98),(R u63 Z3273 63),(R u79 Z346 79)⟩,⟨Z815,(R u48 Z2242 48),Z4026,Z815⟩,⟨Z1216,Z2696,Z4150,Z1216⟩,⟨(R (R Z1574 u15 15) u29 29),Z3015,(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩⟩,⟨⟨Z541,Z2011,Z3895,Z541⟩,⟨Z951,(R u48 Z2341 48),Z4045,Z951⟩,⟨(R u89 (R Z1285 u81 81) 89),Z2788,Z4167,(R u89 (R Z1285 u81 81) 89)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3093 u188 188),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1792,Z3197,(R u65 Z126 65)⟩,⟨Z607,Z2114,Z3928,Z607⟩,⟨(R u93 (R u85 Z1058 85) 93),Z2512,Z4092,(R u93 (R u85 Z1058 85) 93)⟩,⟨Z1404,(R (R Z2881 u55 55) u184 184),Z1404,Z1404⟩⟩,⟨⟨Z300,(R Z1877 u45 45),(R u63 Z3240 63),Z300⟩,⟨(R u48 Z793 48),Z2205,Z3956,(R u48 Z793 48)⟩,⟨(R u85 Z1156 85),(R u119 Z2627 119),Z4117,(R u85 Z1156 85)⟩,⟨Z1437,(R (R Z2959 u123 123) u125 125),Z1437,Z1437⟩⟩,⟨⟨Z402,(R u98 Z1948 98),Z3606,Z402⟩,⟨(R u18 (R u1 Z840 1) 18),Z2258,Z4030,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1225,Z2705,Z4155,Z1225⟩,⟨(R Z1630 u160 160),(R u63 Z3023 63),(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨(R u79 Z545 79),Z2021,Z3903,(R u79 Z545 79)⟩,⟨Z963,(R u109 Z2362 109),Z4049,Z963⟩,⟨(R u89 (R u82 Z1323 82) 89),Z2799,(R u89 (R u82 Z1323 82) 89),(R u89 (R u82 Z1323 82) 89)⟩,⟨(R u98 Z1730 98),Z3112,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z1810 34),Z3220,(R u65 Z130 65)⟩,⟨(R (R Z718 u77 77) u94 94),(R u98 Z2148 98),Z3935,(R (R Z718 u77 77) u94 94)⟩,⟨(R u85 (R Z1072 u81 81) 85),(R u34 (R u18 Z2560 18) 34),Z4097,(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1414,(R u119 Z2888 119),Z1414,Z1414⟩⟩,⟨⟨(R u79 Z331 79),(R u109 Z1892 109),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u79 Z331 79)⟩,⟨(R u48 Z797 48),(R (R Z2221 u111 111) u123 123),Z3981,(R u48 Z797 48)⟩,⟨(R u119 (R u85 Z1171 85) 119),Z2653,Z4121,(R u119 (R u85 Z1171 85) 119)⟩,⟨Z1444,Z2989,Z1444,Z1444⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R (R Z1982 u55 55) u167 167),Z3661,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u82 Z909 82),(R Z2271 u112 112),Z4035,(R u82 Z909 82)⟩,⟨Z1231,(R u85 Z2736 85),Z4159,Z1231⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 Z3030 63),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z554,Z2044,Z3911,Z554⟩,⟨(R u82 Z997 82),(R Z2381 u112 112),Z4072,(R u82 Z997 82)⟩,⟨(R (R Z1363 u25 25) u155 155),(R u127 (R u119 Z2837 119) 127),(R (R Z1363 u25 25) u155 155),(R (R Z1363 u25 25) u155 155)⟩,⟨(R u98 Z1737 98),(R (R Z3119 u123 123) u128 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1746,(R u63 Z3126 63),(R u65 Z27 65)⟩,⟨Z562,(R Z2089 u45 45),Z3916,Z562⟩,⟨(R u82 Z1009 82),(R (R u48 Z2457 48) u176 176),Z4077,(R u82 Z1009 82)⟩,⟨(R u89 Z1370 89),(R u127 (R u119 Z2847 119) 127),(R u89 Z1370 89),(R u89 Z1370 89)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1829 98),(R (R Z3228 u94 94) u125 125),(R u1 Z207 1)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),Z2170,Z3943,(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u98 (R u82 Z2587 82) 98),Z4107,(R u82 Z1114 82)⟩,⟨Z1427,(R Z2911 u128 128),Z1427,Z1427⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1916 34),(R u63 (R u48 Z3270 48) 63),(R u79 Z341 79)⟩,⟨(R u79 Z809 79),Z2233,Z4021,(R u79 Z809 79)⟩,⟨Z1202,Z2691,Z4146,Z1202⟩,⟨(R u63 Z1560 63),Z3003,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z512,Z1997,Z3848,Z512⟩,⟨Z917,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z4042,Z917⟩,⟨(R u93 (R u89 Z1273 89) 93),Z2778,Z4164,(R u93 (R u89 Z1273 89) 93)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3071,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1781,Z3184,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z597,(R u109 Z2102 109),Z3923,Z597⟩,⟨Z1021,(R (R u48 Z2461 48) u176 176),Z4082,Z1021⟩,⟨Z1394,(R u119 Z2855 119),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1841 98),(R u63 Z3236 63),(R u65 Z233 65)⟩,⟨Z777,(R Z2195 u171 171),Z3949,Z777⟩,⟨(R (R (R Z1153 u21 21) u55 55) u151 151),(R (R Z2619 u55 55) u179 179),Z4111,(R (R (R Z1153 u21 21) u55 55) u151 151)⟩,⟨Z1432,(R (R Z2938 u25 25) u185 185),Z1432,Z1432⟩⟩,⟨⟨Z349,(R u98 Z1937 98),(R u63 (R u48 Z3274 48) 63),Z349⟩,⟨Z817,Z2252,Z4027,Z817⟩,⟨Z1222,Z2697,Z4152,Z1222⟩,⟨Z1606,Z3016,Z1606,Z1606⟩⟩,⟨⟨Z542,(R u48 Z2016 48),Z3896,Z542⟩,⟨Z952,(R u48 Z2343 48),Z4046,Z952⟩,⟨(R u18 Z1306 18),Z2793,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3094 u188 188),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1795,(R Z3198 u190 190),(R u65 Z127 65)⟩,⟨Z610,(R u34 Z2128 34),Z3929,Z610⟩,⟨(R u93 (R u85 Z1063 85) 93),(R Z2537 u81 81),Z4094,(R u93 (R u85 Z1063 85) 93)⟩,⟨Z1406,(R (R Z2883 u55 55) u184 184),Z1406,Z1406⟩⟩,⟨⟨Z310,(R u109 Z1880 109),(R u63 Z3242 63),Z310⟩,⟨Z794,Z2211,Z3957,Z794⟩,⟨(R u85 Z1158 85),(R Z2644 u123 123),Z4118,(R u85 Z1158 85)⟩,⟨Z1438,Z2965,Z1438,Z1438⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1949 98),Z3632,(R u1 Z421 1)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2259,Z4031,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1226,(R (R Z2721 u55 55) u181 181),Z4156,Z1226⟩,⟨(R Z1631 u160 160),(R u63 Z3024 63),(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨Z548,(R u48 Z2025 48),Z3905,Z548⟩,⟨(R Z964 u81 81),(R u109 Z2363 109),Z4066,(R Z964 u81 81)⟩,⟨(R u82 Z1328 82),Z2802,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1731 98),Z3113,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨Z184,(R u34 Z1813 34),(R (R Z3224 u125 125) u128 128),Z184⟩,⟨(R (R Z721 u77 77) u94 94),(R u98 Z2151 98),Z3936,(R (R Z721 u77 77) u94 94)⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2561 18) 34),Z4098,(R u18 Z1094 18)⟩,⟨Z1421,(R u119 Z2889 119),Z1421,Z1421⟩⟩,⟨⟨Z333,(R u109 Z1893 109),(R u63 Z3265 63),Z333⟩,⟨(R u79 Z804 79),(R (R Z2222 u111 111) u123 123),Z4011,(R u79 Z804 79)⟩,⟨Z1182,Z2678,Z4122,Z1182⟩,⟨Z1446,Z2992,Z1446,Z1446⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1983 u55 55) u167 167),Z3697,(R u65 Z447 65)⟩,⟨(R u82 Z910 82),(R Z2275 u112 112),Z4036,(R u82 Z910 82)⟩,⟨(R u93 (R u89 Z1262 89) 93),(R u119 Z2738 119),Z4160,(R u93 (R u89 Z1262 89) 93)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 Z3031 63),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z2053,Z3912,(R u79 Z555 79)⟩,⟨(R u82 Z998 82),(R u63 (R u48 Z2388 48) 63),Z4073,(R u82 Z998 82)⟩,⟨(R (R Z1364 u25 25) u155 155),(R u127 (R u119 Z2840 119) 127),(R (R Z1364 u25 25) u155 155),(R (R Z1364 u25 25) u155 155)⟩,⟨(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1763,(R u63 Z3135 63),(R u65 Z28 65)⟩,⟨Z575,(R u109 Z2091 109),Z3917,Z575⟩,⟨(R u82 Z1010 82),(R (R u48 Z2458 48) u176 176),Z4078,(R u82 Z1010 82)⟩,⟨Z1375,(R u127 (R u119 Z2849 119) 127),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1836 98),(R u63 Z3232 63),(R u65 Z221 65)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),Z2179,Z3944,(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2594,Z4108,(R u82 Z1115 82)⟩,⟨Z1428,Z2912,Z1428,Z1428⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1922 34),(R u63 Z3271 63),(R u79 Z343 79)⟩,⟨(R u79 Z811 79),(R u48 Z2236 48),Z4022,(R u79 Z811 79)⟩,⟨Z1210,Z2692,Z4147,Z1210⟩,⟨(R u63 Z1562 63),Z3004,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z522,(R u119 Z2000 119),Z3854,Z522⟩,⟨Z935,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4043,Z935⟩,⟨(R u93 (R u89 Z1274 89) 93),Z2781,Z4165,(R u93 (R u89 Z1274 89) 93)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3091,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1789,Z3185,(R u65 Z116 65)⟩,⟨Z598,(R u109 Z2103 109),Z3925,Z598⟩,⟨(R u93 (R u85 Z1051 85) 93),Z2488,Z4090,(R u93 (R u85 Z1051 85) 93)⟩,⟨Z1400,Z2859,Z1400,Z1400⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z1850,(R u63 Z3237 63),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u48 Z790 48),(R Z2196 u171 171),Z3950,(R u48 Z790 48)⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R Z2620 u55 55) u179 179),Z4112,(R (R Z1154 u55 55) u151 151)⟩,⟨Z1433,(R u89 Z2948 89),Z1433,Z1433⟩⟩,⟨⟨Z353,(R u98 Z1942 98),Z3488,Z353⟩,⟨Z820,Z2253,Z4028,Z820⟩,⟨Z1223,Z2699,Z4153,Z1223⟩,⟨Z1617,Z3017,Z1617,Z1617⟩⟩,⟨⟨(R u79 Z543 79),(R u48 Z2019 48),Z3900,(R u79 Z543 79)⟩,⟨Z960,(R u48 Z2345 48),Z4047,Z960⟩,⟨(R u89 (R u82 Z1316 82) 89),Z2794,(R u89 (R u82 Z1316 82) 89),(R u89 (R u82 Z1316 82) 89)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3096 u188 188),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1796,(R Z3200 u190 190),(R u65 Z128 65)⟩,⟨Z615,(R u34 Z2131 34),Z3933,Z615⟩,⟨(R u93 (R u85 Z1064 85) 93),(R Z2539 u81 81),Z4095,(R u93 (R u85 Z1064 85) 93)⟩,⟨Z1411,(R (R Z2884 u55 55) u184 184),Z1411,Z1411⟩⟩,⟨⟨(R u79 Z328 79),(R u109 Z1886 109),(R u63 Z3243 63),(R u79 Z328 79)⟩,⟨(R u48 Z795 48),(R (R Z2217 u111 111) u123 123),Z3958,(R u48 Z795 48)⟩,⟨(R u119 (R u85 Z1159 85) 119),Z2647,Z4119,(R u119 (R u85 Z1159 85) 119)⟩,⟨Z1439,Z2966,Z1439,Z1439⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z1958,Z3635,(R u89 (R u65 Z440 65) 89)⟩,⟨(R u82 Z906 82),Z2265,Z4032,(R u82 Z906 82)⟩,⟨Z1227,(R (R (R Z2722 u21 21) u55 55) u181 181),Z4157,Z1227⟩,⟨Z1649,(R u63 Z3025 63),Z1649,Z1649⟩⟩,⟨⟨(R u79 Z550 79),(R u48 Z2028 48),Z3906,(R u79 Z550 79)⟩,⟨(R Z966 u81 81),(R u109 Z2364 109),Z4067,(R Z966 u81 81)⟩,⟨(R u82 Z1329 82),Z2804,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1735 98),Z3117,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z187,(R u98 Z1826 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z187⟩,⟨(R (R Z722 u77 77) u94 94),(R u98 Z2154 98),Z3937,(R (R Z722 u77 77) u94 94)⟩,⟨(R u85 (R u82 Z1103 82) 85),(R u98 (R u82 Z2577 82) 98),Z4100,(R u85 (R u82 Z1103 82) 85)⟩,⟨Z1424,(R u119 Z2892 119),Z1424,Z1424⟩⟩,⟨⟨(R u79 Z334 79),(R u109 Z1898 109),(R u63 Z3266 63),(R u79 Z334 79)⟩,⟨(R u79 Z805 79),Z2223,Z4017,(R u79 Z805 79)⟩,⟨Z1190,Z2681,Z4123,Z1190⟩,⟨Z1516,Z2994,Z1516,Z1516⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R u119 Z1987 119),Z3756,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u82 Z912 82),(R u109 Z2307 109),Z4037,(R u82 Z912 82)⟩,⟨(R u89 Z1265 89),(R u119 (R u85 Z2742 85) 119),Z4161,(R u89 Z1265 89)⟩,⟨(R (R Z1657 u95 95) u128 128),(R u63 Z3035 63),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z2056,Z3913,(R u79 Z556 79)⟩,⟨(R u82 Z999 82),(R u63 (R u48 Z2390 48) 63),Z4074,(R u82 Z999 82)⟩,⟨(R Z1366 u155 155),(R u127 (R u119 Z2841 119) 127),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u98 Z1740 98),(R Z3121 u123 123),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
