import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2575691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 67624059232283) (lf 8121147507) (lf 16913309820)) (node (lf 5570224147) (lf 1876169) (lf 3244363) (lf 5570224147)) (node (lf 3468267126628559306774) (lf 16309182611) (lf 286750) (lf 3468267126628559306774)) (node (lf 15906218125) (lf 6510338135) (lf 13087752250) (lf 15906218125))) (node (node (lf 11208302727) (lf 106115557187765) (lf 136905574121688) (lf 11208302727)) (node (lf 30238650343447) (lf 14564270279) (lf 10939924496) (lf 30238650343447)) (node (lf 53328528777241) (lf 65426915254295) (lf 16912449566) (lf 53328528777241)) (node (lf 63225878470707) (lf 958565) (lf 12885729344) (lf 63225878470707))) (node (node (lf 1812062219) (lf 7084401006900703232156) (lf 139104060407996) (lf 1812062219)) (node (lf 819738705199775878) (lf 6241787981) (lf 10200793112) (lf 819738705199775878)) (node (lf 1466531) (lf 66526963769429) (lf 16241279011) (lf 1466531)) (node (lf 1482901) (lf 15906660555) (lf 16241279043) (lf 1482901))) (node (node (lf 17043571204103) (lf 12953460897) (lf 8658034753) (lf 17043571204103)) (node (lf 102814874558603) (lf 62128917192783) (lf 10469228572) (lf 102814874558603)) (node (lf 1384615) (lf 120960373571738) (lf 16241279022) (lf 1384615)) (node (lf 12282306713) (lf 134156727894194) (lf 14362214486) (lf 12282306713)))) (node (node (node (lf 1597575) (lf 103916399648923) (lf 7986896999) (lf 16912449638)) (node (lf 12013723795) (lf 1026937276964864194) (lf 3260771) (lf 12013723795)) (node (lf 1318945) (lf 7852433491) (lf 12482723870) (lf 1318945)) (node (lf 279249018239107086) (lf 6376054815) (lf 12483076154) (lf 279249018239107086))) (node (node (lf 13355835527) (lf 103916399665309) (lf 1702428837122293818) (lf 13355835527)) (node (lf 47832446984211) (lf 15638077641) (lf 105562780467216) (lf 47832446984211)) (node (lf 35736342700049) (lf 4353854987594686316566) (lf 12483584058) (lf 35736342700049)) (node (lf 133603213615283) (lf 2007269) (lf 133053792796736) (lf 133603213615283))) (node (node (lf 11476787339) (lf 4362592303) (lf 1056831) (lf 11476787339)) (node (lf 396334361072549896) (lf 13758980237) (lf 102264782405656) (lf 396334361072549896)) (node (lf 1482915) (lf 136903762043081) (lf 12214255662) (lf 1482915)) (node (lf 531458844581576742) (lf 1663147) (lf 14362001486) (lf 531458844581576742))) (node (node (lf 25840603750411) (lf 680003) (lf 3162371) (lf 25840603750411)) (node (lf 12550627467) (lf 53331750363153) (lf 102265050841116) (lf 12550627467)) (node (lf 102815948431499) (lf 1810525) (lf 105565330604086) (lf 102815948431499)) (node (lf 16711688373) (lf 68727597867123) (lf 1876064) (lf 16711688373)))) (node (node (node (lf 1335443) (lf 103366643826842) (lf 7986798647) (lf 136355683172466)) (node (lf 14161436819) (lf 118210990497927) (lf 3277173) (lf 14161436819)) (node (lf 53328528793629) (lf 14832804051) (lf 14362001438) (lf 53328528793629)) (node (lf 35737416622097) (lf 4722803383716721393744) (lf 133053390143546) (lf 35737416622097))) (node (node (lf 7305658333200028598407) (lf 139100906021021) (lf 4722929499901061201980) (lf 7305658333200028598407)) (node (lf 47832446984199) (lf 8560262142083443769480) (lf 9664462864) (lf 47832446984199)) (node (lf 88521223381137) (lf 118761685827734) (lf 639011) (lf 88521223381137)) (node (lf 133603213598867) (lf 531481387455791142) (lf 1597518) (lf 133603213598867))) (node (node (lf 13624500363) (lf 4228309039) (lf 974911) (lf 13624500363)) (node (lf 1269787) (lf 15906611405) (lf 117657945423896) (lf 1269787)) (node (lf 1482925) (lf 136903761928345) (lf 1597486) (lf 1482925)) (node (lf 12282388631) (lf 16980484269) (lf 835662) (lf 12282388631))) (node (node (lf 43433863667727) (lf 1728707) (lf 3326211) (lf 43433863667727)) (node (lf 103914386186389) (lf 14430150867) (lf 117658213859356) (lf 103914386186389)) (node (lf 11879686315) (lf 53332555702301) (lf 12214599734) (lf 11879686315)) (node (lf 16711688345) (lf 136905641320629) (lf 16643981408) (lf 16711688345)))) (node (node (node (lf 1543626759) (lf 35738222026781) (lf 576527280676700264) (lf 1543626759)) (node (lf 99516339658901) (lf 5436416071) (lf 3342715) (lf 99516339658901)) (node (lf 35736342749201) (lf 16443449557) (lf 835614) (lf 35736342749201)) (node (lf 106114751733905) (lf 1859683) (lf 13087801408) (lf 106114751733905))) (node (node (lf 92919001325703) (lf 139101174472877) (lf 139104127525053) (lf 92919001325703)) (node (lf 118207768879239) (lf 13758980235) (lf 133050571571216) (lf 118207768879239)) (node (lf 105563922071704) (lf 53332287348809) (lf 1335392) (lf 105563922071704)) (node (lf 12685058227) (lf 128108407095464) (lf 1876163) (lf 12685058227))) (node (node (lf 112710479126669) (lf 576496490592567344) (lf 8658067553) (lf 112710479126669)) (node (lf 32437673615379) (lf 423382350740144142) (lf 10201464856) (lf 32437673615379)) (node (lf 1368103) (lf 14832787611) (lf 827438) (lf 1368103)) (node (lf 16711606453) (lf 67627817787443) (lf 16912449614) (lf 16711606453))) (node (node (lf 7674638256168252850312) (lf 1679555) (lf 3227973) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 14295916691) (lf 10469900316) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 16980353229) (lf 133053121708086) (lf 11879686285)) (node (lf 1116998272785121432) (lf 9298276040563618513076) (lf 1876080) (lf 1116998272785121432))))) (node (node (node (node (lf 1138823) (lf 67623924949019) (lf 8121147495) (lf 917606)) (node (lf 5570256915) (lf 1745101) (lf 3277139) (lf 5570256915)) (node (lf 3468267126628559306766) (lf 8929188018558074372242) (lf 1335326) (lf 3468267126628559306766)) (node (lf 279249568330498086) (lf 6510338127) (lf 12482887738) (lf 279249568330498086))) (node (node (lf 13355786375) (lf 106115557187757) (lf 8389615731) (lf 13355786375)) (node (lf 47830836387863) (lf 15638012103) (lf 9664053264) (lf 47830836387863)) (node (lf 35736342732817) (lf 4353854988144777773126) (lf 1335342) (lf 35736342732817)) (node (lf 102816619602099) (lf 1876195) (lf 15369502784) (lf 102816619602099))) (node (node (lf 5033287691) (lf 9298023808194401697964) (lf 1139544861982818492) (lf 5033287691)) (node (lf 963853893275631750) (lf 14027432139) (lf 10939990040) (lf 963853893275631750)) (node (lf 1859747) (lf 66526963769369) (lf 16241680498) (lf 1859747)) (node (lf 2007221) (lf 15906463915) (lf 16241942642) (lf 2007221))) (node (node (lf 25840603766799) (lf 106115489988768) (lf 8657969249) (lf 25840603766799)) (node (lf 10537361547) (lf 53331750412305) (lf 10940022812) (lf 10537361547)) (node (lf 1450153) (lf 14765670554) (lf 16643981358) (lf 1450153)) (node (lf 16711606441) (lf 134156727763122) (lf 133055269191766) (lf 16711606441)))) (node (node (node (lf 1204363) (lf 103916399583387) (lf 7986896983) (lf 16241279088)) (node (lf 14161207443) (lf 1630279) (lf 3309923) (lf 14161207443)) (node (lf 18144022470681) (lf 6241853525) (lf 12885426206) (lf 18144022470681)) (node (lf 1450033) (lf 6375989279) (lf 15369453626) (lf 1450033))) (node (node (lf 11208417415) (lf 139100906021045) (lf 2072701) (lf 11208417415)) (node (lf 30238650327047) (lf 15638143177) (lf 13087408144) (lf 30238650327047)) (node (lf 53328528744465) (lf 118761685926086) (lf 12885426211) (lf 53328528744465)) (node (lf 102816619585683) (lf 531481937547378758) (lf 136352327729216) (lf 102816619585683))) (node (node (lf 13624270987) (lf 4362592287) (lf 1007735) (lf 13624270987)) (node (lf 10268893333) (lf 14832771277) (lf 105563317338136) (lf 10268893333)) (node (lf 1417385) (lf 119311441666201) (lf 12482723886) (lf 1417385)) (node (lf 531458844581576726) (lf 15235375275) (lf 786510) (lf 531458844581576726))) (node (node (lf 43433863536651) (lf 811075) (lf 3187075) (lf 43433863536651)) (node (lf 837755303000948874) (lf 62128917192721) (lf 105563585773596) (lf 837755303000948874)) (node (lf 12550774955) (lf 68725987057749) (lf 13087719478) (lf 12550774955)) (node (lf 16711590041) (lf 112434676543674628493180980) (lf 835680) (lf 16711590041)))) (node (node (node (lf 1597587) (lf 103366643761306) (lf 7986667575) (lf 138554706460786)) (node (lf 7748434236364146507923) (lf 109964519030918) (lf 3252619) (lf 7748434236364146507923)) (node (lf 18144022437905) (lf 16443416787) (lf 786462) (lf 18144022437905)) (node (lf 62126769446959) (lf 4722803383716721393696) (lf 136351925076026) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 106115557138589) (lf 139104664527069) (lf 84122371432583)) (node (lf 100615582834835) (lf 1663051) (lf 15369109520) (lf 100615582834835)) (node (lf 106113677893785) (lf 118211594469526) (lf 1335374) (lf 106113677893785)) (node (lf 6863008549520194945170) (lf 1908841) (lf 14362894422) (lf 6863008549520194945170))) (node (node (lf 86321394720907) (lf 4228309023) (lf 576527830432333886) (lf 86321394720907)) (node (lf 17044376608787) (lf 14832738445) (lf 10201333784) (lf 17044376608787)) (node (lf 1876141) (lf 977398781112287384) (lf 639022) (lf 1876141)) (node (lf 100617260679318) (lf 15906480301) (lf 917582) (lf 100617260679318))) (node (node (lf 6493974569610265067656) (lf 1859779) (lf 3309861) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 133605092925651) (lf 10469769244) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 68725987057693) (lf 15369420854) (lf 12684992683)) (node (lf 16711491737) (lf 139104664576181) (lf 16912449632) (lf 16711491737)))) (node (node (node (lf 2617368583) (lf 68723839311931) (lf 576527280676700248) (lf 2617368583)) (node (lf 117108525703317) (lf 5973286983) (lf 83572547584016) (lf 117108525703317)) (node (lf 53328528793617) (lf 16443482325) (lf 917534) (lf 53328528793617)) (node (lf 105564995944616) (lf 13060808269526108487714) (lf 12885540928) (lf 105564995944616))) (node (node (lf 110511187370119) (lf 139101174472861) (lf 139104597410012) (lf 110511187370119)) (node (lf 118209782161559) (lf 1663115) (lf 136349106503696) (lf 118209782161559)) (node (lf 811043) (lf 66526963769431) (lf 1335398) (lf 811043)) (node (lf 12148170901) (lf 1941731) (lf 1597542) (lf 12148170901))) (node (node (lf 112711552966797) (lf 576496490592567328) (lf 8658067521) (lf 112711552966797)) (node (lf 32437673615371) (lf 423382350740111374) (lf 133051108442136) (lf 32437673615371)) (node (lf 56628540203047) (lf 14832722075) (lf 1876014) (lf 56628540203047)) (node (lf 12953510057) (lf 134706483585203) (lf 14362083414) (lf 12953510057))) (node (node (lf 7674638256168252833928) (lf 1745091) (lf 3260741) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 16309215443) (lf 133051376877596) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 14832738461) (lf 136351656640566) (lf 15906250925)) (node (lf 1531963) (lf 9150688575524852891828) (lf 16241279077) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 4501284810151336230954) (lf 8121147479) (lf 16241279078)) (node (lf 12013707411) (lf 1876173) (lf 3342675) (lf 12013707411)) (node (lf 3468267126628559273998) (lf 5973385299) (lf 376862) (lf 3468267126628559273998)) (node (lf 279249568330498062) (lf 6510338079) (lf 117660227125306) (lf 279249568330498062))) (node (node (lf 10134610055) (lf 106115557187741) (lf 8389615675) (lf 10134610055)) (node (lf 47832447000599) (lf 13490512009) (lf 100065222246416) (lf 47832447000599)) (node (lf 53328528777233) (lf 4353854988144777773078) (lf 12215148598) (lf 53328528777233)) (node (lf 133602945179827) (lf 1908965) (lf 12885737536) (lf 133602945179827))) (node (node (lf 5033385995) (lf 4362592315) (lf 1056891) (lf 5033385995)) (node (lf 1253401) (lf 14832738507) (lf 10200924184) (lf 1253401)) (node (lf 10773348927599370633250) (lf 136903762043093) (lf 16644333688) (lf 10773348927599370633250)) (node (lf 16443220149) (lf 1859787) (lf 16644595832) (lf 16443220149))) (node (node (lf 43432789811215) (lf 581699) (lf 8657969217) (lf 43432789811215)) (node (lf 12550643867) (lf 62127843434513) (lf 10469359644) (lf 12550643867)) (node (lf 1908905) (lf 14765605018) (lf 16912449582) (lf 1908905)) (node (lf 16711606425) (lf 133605831098546) (lf 136353804124246) (lf 16711606425)))) (node (node (node (lf 1335435) (lf 102816351084699) (lf 7986896951) (lf 16643981424)) (node (lf 12013756563) (lf 47834058006599) (lf 3342691) (lf 12013756563)) (node (lf 18144022470673) (lf 6241820693) (lf 1597470) (lf 18144022470673)) (node (lf 35737416622125) (lf 53332555800657) (lf 12483084346) (lf 35737416622125))) (node (node (lf 13355901063) (lf 103916399599773) (lf 68727732084829) (lf 13355901063)) (node (lf 47830836371463) (lf 14564270217) (lf 9664315408) (lf 47830836371463)) (node (lf 53330676293657) (lf 972895731106496662) (lf 12886237248) (lf 53330676293657)) (node (lf 133603213631667) (lf 531481937547378726) (lf 138551351017536) (lf 133603213631667))) (node (node (lf 11476885643) (lf 4228341807) (lf 1007711) (lf 11476885643)) (node (lf 14563877013) (lf 15906513101) (lf 13087473688) (lf 14563877013)) (node (lf 1482921) (lf 136903762043033) (lf 12885426222) (lf 1482921)) (node (lf 531458844581478422) (lf 129757540335786) (lf 827470) (lf 531458844581478422))) (node (node (lf 43432789794823) (lf 1630403) (lf 3227907) (lf 43432789794823)) (node (lf 103914654638235) (lf 1728595) (lf 13087506460) (lf 103914654638235)) (node (lf 12550758539) (lf 53332555767837) (lf 12214452278) (lf 12550758539)) (node (lf 12953395353) (lf 139104933028083) (lf 917600) (lf 12953395353)))) (node (node (node (lf 873787397950750854) (lf 102816283967642) (lf 2039929) (lf 138555109113976)) (node (lf 86321931657363) (lf 117661100425350) (lf 3187075) (lf 86321931657363)) (node (lf 35736342749209) (lf 14295916693) (lf 827422) (lf 35736342749209)) (node (lf 62125695688721) (lf 4722803383716721328160) (lf 138550948364346) (lf 62125695688721))) (node (node (lf 92918464454791) (lf 139101174472885) (lf 139104664527037) (lf 92918464454791)) (node (lf 118207768879251) (lf 1486229663507824650) (lf 9664512016) (lf 118207768879251)) (node (lf 106113677893777) (lf 1777753) (lf 14362632278) (lf 106113677893777)) (node (lf 8929043885775664726162) (lf 66528037642343) (lf 786499) (lf 8929043885775664726162))) (node (node (lf 95118293049483) (lf 4228243487) (lf 8658067577) (lf 95118293049483)) (node (lf 17044376608779) (lf 44535523106831) (lf 15369175064) (lf 17044376608779)) (node (lf 1876149) (lf 1117012018828214424) (lf 14362001454) (lf 1876149)) (node (lf 12953510069) (lf 1135037413527748780) (lf 16241279054) (lf 12953510069))) (node (node (lf 7674566190327676371080) (lf 11953940565911115726914) (lf 3350935) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 118211795902611) (lf 15369207836) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 16980353237) (lf 12214648886) (lf 15906218155)) (node (lf 864791196094234776) (lf 139104933028053) (lf 1876070) (lf 864791196094234776)))) (node (node (node (lf 4764852231) (lf 35738221977629) (lf 576527280676601944) (lf 4764852231)) (node (lf 954862087519248530) (lf 5436416009) (lf 85771570872336) (lf 954862087519248530)) (node (lf 53330676293663) (lf 1761367) (lf 16241279006) (lf 53330676293663)) (node (lf 1466419) (lf 1089996469384528034) (lf 117660629778496) (lf 1466419))) (node (node (lf 92919001391241) (lf 139100905971869) (lf 139104597409980) (lf 92919001391241)) (node (lf 118209782145171) (lf 5436448843) (lf 138548129792016) (lf 118209782145171)) (node (lf 1368227) (lf 53332287348761) (lf 917539) (lf 1368227)) (node (lf 16443154611) (lf 1941707) (lf 917571) (lf 16443154611))) (node (node (lf 918828892453707914) (lf 4722659250934311682080) (lf 8658034801) (lf 918828892453707914)) (node (lf 102814874558611) (lf 423381800648753166) (lf 136349643374616) (lf 102814874558611)) (node (lf 100066833784994) (lf 14161633435) (lf 835630) (lf 100066833784994)) (node (lf 12953510041) (lf 133605898215603) (lf 15369683030) (lf 12953510041))) (node (node (lf 1812111379) (lf 1679561) (lf 3293509) (lf 1812111379)) (node (lf 18144022421519) (lf 14430134419) (lf 136349911810076) (lf 18144022421519)) (node (lf 12684992653) (lf 16980353181) (lf 138550679928886) (lf 12684992653)) (node (lf 67624059232307) (lf 9298262528114529304756) (lf 16242221170) (lf 67624059232307))))) (node (node (node (node (lf 1335431) (lf 103916399648939) (lf 8121147447) (lf 16643981414)) (node (lf 10403111059) (lf 1876181) (lf 3318163) (lf 10403111059)) (node (lf 3468267126078467915790) (lf 6241820755) (lf 12214255646) (lf 3468267126078467915790)) (node (lf 279249568330465294) (lf 6376054863) (lf 12483035194) (lf 279249568330465294))) (node (node (lf 11208351879) (lf 139101174472891) (lf 8255332411) (lf 11208351879)) (node (lf 47830836371475) (lf 14564335817) (lf 102264245534736) (lf 47830836371475)) (node (lf 53330676293661) (lf 4353854988144777674774) (lf 12482723875) (lf 53330676293661)) (node (lf 102816485367955) (lf 1941733) (lf 12885819456) (lf 102816485367955))) (node (node (lf 11476770955) (lf 4362592311) (lf 1056887) (lf 11476770955)) (node (lf 396334361072549908) (lf 15906480331) (lf 100065759117336) (lf 396334361072549908)) (node (lf 1417379) (lf 119311441764505) (lf 16912769148) (lf 1417379)) (node (lf 1499191) (lf 1859755) (lf 16913031292) (lf 1499191))) (node (node (lf 43433863553039) (lf 614467) (lf 8657838145) (lf 43433863553039)) (node (lf 12550627475) (lf 53331750395921) (lf 100066027552796) (lf 12550627475)) (node (lf 1400875) (lf 14094516378) (lf 102266795671606) (lf 1400875)) (node (lf 12953493657) (lf 2007157) (lf 138552827412566) (lf 12953493657)))) (node (node (node (lf 1597579) (lf 103366643826858) (lf 7986798679) (lf 16912449648)) (node (lf 14161240211) (lf 56630687948871) (lf 3285391) (lf 14161240211)) (node (lf 35736342749213) (lf 14564368595) (lf 639006) (lf 35736342749213)) (node (lf 35737416622121) (lf 53332555800609) (lf 12483166266) (lf 35737416622121))) (node (node (lf 13356032135) (lf 139100906021037) (lf 68727732084797) (lf 13356032135)) (node (lf 47832447049751) (lf 15638012041) (lf 117657408552976) (lf 47832447049751)) (node (lf 53330676293649) (lf 118761685926038) (lf 1597603) (lf 53330676293649)) (node (lf 133602945163411) (lf 531481937547149350) (lf 639043) (lf 133602945163411))) (node (node (lf 13624369291) (lf 4228341791) (lf 1007679) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 14027432077) (lf 10201186328) (lf 7969714099905612644488)) (node (lf 1876137) (lf 136903762026649) (lf 548910) (lf 1876137)) (node (lf 4353710854812276670486) (lf 16980484301) (lf 1876046) (lf 4353710854812276670486))) (node (node (lf 43433863536647) (lf 1663171) (lf 3293443) (lf 43433863536647)) (node (lf 86322065875085) (lf 12470512450370236071954) (lf 10469621788) (lf 86322065875085)) (node (lf 837764100167843978) (lf 68725987057741) (lf 117659958689846) (lf 837764100167843978)) (node (lf 16711688361) (lf 136905641320661) (lf 16241279072) (lf 16711688361)))) (node (node (node (lf 1105927) (lf 1548349) (lf 4722911483303528562776) (lf 1105927)) (node (lf 117108257235091) (lf 1646665) (lf 3244411) (lf 117108257235091)) (node (lf 53328528793625) (lf 14832836821) (lf 1875998) (lf 53328528793625)) (node (lf 106114751766673) (lf 4722803383716452892704) (lf 12885450816) (lf 106114751766673))) (node (node (lf 110510650499207) (lf 106115557073053) (lf 139104664395965) (lf 110510650499207)) (node (lf 100615582834823) (lf 1679563) (lf 9664593936) (lf 100615582834823)) (node (lf 106113677861009) (lf 53332287348821) (lf 786467) (lf 106113677861009)) (node (lf 1482931) (lf 136904835670185) (lf 1597536) (lf 1482931))) (node (node (lf 95118293082253) (lf 1581121) (lf 8658067569) (lf 95118293082253)) (node (lf 32437673631771) (lf 423382350740144198) (lf 10201382936) (lf 32437673631771)) (node (lf 1026919682631073954) (lf 14832787659) (lf 786478) (lf 1026919682631073954)) (node (lf 12282405017) (lf 1990771) (lf 16643981390) (lf 12282405017))) (node (node (lf 7674638247921714299016) (lf 1646787) (lf 3178821) (lf 7674638247921714299016)) (node (lf 8117414157133615939732) (lf 16309199059) (lf 10469818396) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 14832803997) (lf 12214730806) (lf 12685025453)) (node (lf 1116992775226982552) (lf 139104933028021) (lf 917605) (lf 1116992775226982552)))) (node (node (node (lf 10134560903) (lf 68723839311901) (lf 16712114409) (lf 10134560903)) (node (lf 1237015) (lf 14027399367) (lf 9663922192) (lf 1237015)) (node (lf 35736342732825) (lf 48934106488855) (lf 16643981342) (lf 35736342732825)) (node (lf 32439284441139) (lf 827491) (lf 12885688384) (lf 32439284441139))) (node (node (lf 110511187435657) (lf 139100905906333) (lf 139104597278908) (lf 110511187435657)) (node (lf 118209782145159) (lf 6241755211) (lf 85772107743256) (lf 118209782145159)) (node (lf 1400995) (lf 66526426882073) (lf 1335408) (lf 1400995)) (node (lf 1548469) (lf 1941675) (lf 1597552) (lf 1548469))) (node (node (lf 1171471) (lf 576496490592469024) (lf 8658034785) (lf 1171471)) (node (lf 10537361555) (lf 1712209) (lf 138548666662936) (lf 10537361555)) (node (lf 92370185240710) (lf 14765670602) (lf 917550) (lf 92370185240710)) (node (lf 16711688375) (lf 134156727894226) (lf 14362132566) (lf 16711688375))) (node (node (lf 1812127763) (lf 1745097) (lf 3342661) (lf 1812127763)) (node (lf 17044242358287) (lf 133605092909203) (lf 138548935098396) (lf 17044242358287)) (node (lf 15906349229) (lf 1135028616360984732) (lf 105565599039546) (lf 15906349229)) (node (lf 67624059232299) (lf 9298276040562678857908) (lf 16644874360) (lf 67624059232299))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155a30bc2fb0655 0xb5a30cc4b1032a 0xa2230dc2e10706 0x100c1d5461d854e) (w 0x6460c8825e8c3f 0x17c2310c15b0761 0x135a311c5eb076a 0xd0c26c46258686)) (q (w 0x17aa313c60d0bda 0xd52312c6070c4a 0xd2c1444629854e 0xed420184168c57) (w 0x92412385488c5b 0x18c612581048c5f 0x18ce28d82eb093d 0x72231ac40308a5))) (q (q (w 0xb0c30e4637848e 0x18ee0ad81828c73 0x13e231ec19304bd 0xcec20d463f8432) (w 0xbac09583968c83 0x1916126854c8c87 0x191e2b482530a15 0x177a324c0b90661)) (q (w 0x1792325c403080a 0x19363258607081e 0x193e20284130af5 0x193c2f284070add) (w 0x100c20385748c9f 0x15ec20886068ca3 0x46425846518ca2 0x9142a54653823a)))) (q (q (q (w 0x6c400a46558492 0x70c1ff46578282 0x196e0c981828cb3 0x197614f82a70661) (w 0x100c32fc3b5075d 0x198e05081048cc3 0x6ca332c253022e 0x5d421e4667836e)) (q (w 0xfb41f1417582e6 0x19ae125825c8cd3 0x19b62d682250b29 0x15fa337c1e702ad) (w 0x19b6336823b0462 0x16ce2d985350029 0x1482338c24504b9 0x52339c50b0476))) (q (q (w 0x160429480df01c6 0x171c00a467581ca 0x14b400a46778a8e 0x16dc00a452d8b32) (w 0x14a400a45398a72 0x5ec13145298b02 0x19ba33cc2390882 0xd1c315466f83da)) (q (w 0x143c1c485c88c57 0x3c00980ea8cf7 0xe2c1c385108cfb 0x9c41af467b8cf6) (w 0xea421d467f84de 0x101c2b64681874e 0x149400a46838bae 0xde414445258ad6))))) (q (q (q (q (w 0x15bc19d857a8d0b 0x151c33746878ae2 0x88c11386898c02 0x1a3621184308d17) (w 0x14d62ee853502ad 0x83a347c47704e9 0x10f2348c13f0282 0x19bc349c3a70752)) (q (w 0x151c0ab466f8d22 0x7b433785478c02 0x101428f469183ce 0x101c28f46958a22) (w 0xf8234cc5070d2f 0x1a761d1869b8752 0xcba34fc2270421 0x5040e946a185fa))) (q (q (w 0x9c419946a3827a 0x101c2f846a584da 0xfb41f046a78ae2 0x1aae1f684208d53) (w 0x1ab622e84630be1 0x1abe282824f0a95 0x1abc12a824d0a11 0x1ac616d850e849b)) (q (w 0x1ace2a9838b0a09 0x164235ac42308a5 0x141235bc4fb0432 0x153235cc50b0492) (w 0x1ae635c824b04aa 0x52358c1050d61 0x5235dc5230aa2 0x52351c6a50d46)))) (q (q (q (w 0x272299c5b10a66 0xdec07a46bd8376 0xe8c1d483de8d7f 0x1b0e12a81868d83) (w 0x178a0afc13d02bd 0x13da362c40f0812 0x1b1e2c6851901ae 0x1ab42f6845f0c19)) (q (w 0x155419d85628d5b 0x1b2e10f825a8d93 0x11e023804900e5 0x572024c2f10659) (w 0x594158415d82c2 0x6dc0df82108d9b 0x1b460b381888d9f 0x147a24ac49508d1))) (q (q (w 0x2369c52107d2 0xdfa234c46b08d2 0x85c12d446b8622 0x1b5e0ad81888dab) (w 0xe760a183a30739 0x1b662e5838b0a25 0x143a36dc15b0391 0x1b6636c8383070a)) (q (w 0x72236ec21904b5 0xdd434241a18342 0xd9a342c35f06eb 0xfea36fc0e705fa) (w 0xd6410946e18632 0x1b9604f81cc8dc7 0x10ea373c0e706c5 0xc0a374c441038a)))))) (q (q (q (q (q (w 0x6740e446eb8626 0x1bbe18d84408ddb 0x1bc6137827106cd 0x1062379c227087d) (w 0xbec1b346f587ce 0xac01783328def 0x1be618b82888057 0xd8a37dc14b03f1)) (q (w 0x5941dc42c5858a 0x5840af46fd8842 0x5237fc1d302bf 0x98a261c4cd0986) (w 0x125423b44cd837e 0xffa23bc2750002 0x3ca24ac437038a 0x7da02ac055046e))) (q (q (w 0x74a380c26302c6 0x6b410a4703835a 0x1c1e11182128e0b 0x1c262a983870aa9) (w 0x1082385c3ed0875 0x119c2d6470d876e 0xbac1cb470f88b2 0x1c4e17d832e8e23)) (q (w 0x1c561bc82b706c9 0x96a324c62b0c91 0xe4a38bc44f088a 0x1c662268445067a) (w 0xcba38dc1650841 0x182a38ec3330542 0x1da38fc42705f6 0x402390c2cb05a6)))) (q (q (q (w 0x3440804723889a 0xb1616283668e4b 0x1c9e046820901d5 0x1ca61c480a30201) (w 0x114a395c1ad07c9 0x116c365472d8802 0x6f41ed83fa8d97 0x1186230825a8e5f)) (q (w 0x852398c46508a5 0xb8416c47338796 0x6f40e2820e8e6b 0x19603281028e6f) (w 0x93e12780d70201 0x1ce61da83430839 0x1cee12980af0201 0xe4a39ec16d0e09))) (q (q (w 0x444272473f86d2 0x1d0e08b84c48e83 0x9d23a2c3730725 0x1094229447f88fe) (w 0x3943a081008e8f 0x94c2a4474181a2 0x18b6316855e8e93 0x15742af83b50c3d)) (q (w 0x1d3612981ca8e97 0x15723a7c3bb07bd 0xb4197462d8c5a 0xc6c3a747518656) (w 0xcaa3a7c3bd06be 0xe423a9c7510526 0x6b42a44755866a 0xd7a3abc24d04a6))))) (q (q (q (q (w 0xa24163c2d1058e 0x1d3e2ad85510e9e 0x8123acc2e10721 0x79426242058436) (w 0x1d7614783228eb7 0x55a3afc3810645 0x1bf426283f103e6 0xa3c3af8335067a)) (q (w 0xbb42ad85230aa6 0xfc62ae840f0e9e 0x15523afc1110729 0xa241e982fb07e2) (w 0x156c2a8874f05ee 0x1d742a943f18aae 0x103c1c083f10d92 0xbb42ab82fb0aaa))) (q (q (w 0x14121f8c55d0e9e 0xacc16b474f84a6 0x11e623c82748ec3 0x1d8e17087550ea5) (w 0x2d43a1c7430a09 0x148e2a88523002a 0xda42a986b30ec5 0x154414482b706be)) (q (w 0x1d8e2ab855f0ab6 0x155a3b2c0a10201 0x2bc3a0476788c6 0x114c212854b0a0a) (w 0xa241c082c50e9e 0x1554207855b0aa2 0x1d8c2ab85490aba 0x1c2a3a0c55f0ece)))) (q (q (q (w 0x1d042b2876986ea 0x1d061f8855b0aa2 0x1d6a3b5c1df0d71 0x1dac28281110e52) (w 0xa2416280d10aaa 0xdec272855b0aa2 0x154414482b706be 0x157c3b387630ab6)) (q (w 0x9d23a0c5570e82 0x11741c8447d88fa 0xadc1af475b85c2 0xcd43ad83690ec7) (w 0x155c2a986b30ea6 0x157c2ad85510512 0xffa3b3c7410ac6 0x1db61ef83e5037a))) (q (q (w 0x1d6a30fc28f0c3d 0x155c2a987090d92 0x1d9c15b835f06d2 0x157c2ad85510512) (w 0x105a384c7410ac6 0x105e1da840308ba 0x13123a0c11d0a09 0xcd41a1832f016a)) (q (w 0x1bf418b835e8eb7 0x3a41b34767878a 0x1dc6147861a8edf 0xfbc1ef855b0ecd) (w 0xa3c1d547678e12 0x1dce30d855e8757 0x154c3a98555051e 0x15742a8835f0566))))))) (q (q (q (q (q (q (w 0x155c384831b0632 0x1dde1e2835e8eeb 0x1dd4384831707be 0x1d5e3ab85048e13) (w 0x157c2aa83b50c3d 0x15742a885530ea6 0xf7c1cc87670ac6 0x141230fc7090eea)) (q (w 0x1d7c27247098e92 0x1d7e08881008e93 0x15223b3c2250421 0x1d723a7c74f0ed6) (w 0xa2c16d475d881e 0xe76139839c8ed7 0xfea35ec0850d79 0xea41fe43fb8752))) (q (q (w 0xa56136829487fb 0x5ba0dac1410369 0x9c4181416f827e 0xa4e13682928607) (w 0x6ca1fcc3a907f1 0xea432c41b38282 0xffe1d483fe8cb3 0xee231cc26f0c71)) (q (w 0xe9c1ea43b9874a 0xf560a08666874f 0x1baa0aec13d02b9 0xea4370466784e2) (w 0x1bae1d4872e8dc3 0xfaa24ac31b0929 0x99c15a43a18742 0xbbe13482ee856b)))) (q (q (q (w 0x19921cdc13b0735 0x118c32143eb870a 0x199634586908c87 0xc9a345c4630e21) (w 0x119c1c946918702 0x1cbe1c183968e23 0x402032c38b00c9 0x118c1c84385870a)) (q (w 0x1ce622f87388eeb 0x1ac23bcc41308a5 0x11bc00046b18cf6 0x11c6238800088df) (w 0x512000c46d0001 0x11ec13a414588e6 0x11b624b842884eb 0x2214c4990851))) (q (q (w 0x124c23c40018926 0x11e6247848888e7 0x11ba13ac48f04e9 0x121c23e446f890e) (w 0x11c623a847088f7 0x5209ec13d0029 0x50c00a41498292 0x4fe09f80148287)) (q (w 0x520a0c1410029 0x140c00a4147828e 0x11f629d801488eb 0x52243c5430029) (w 0x138c00a44898a7e 0x124e2a28014891f 0x55a00ac4a10029 0x340ab4007800e))))) (q (q (q (q (w 0x460088156801b 0xe6a0abc52f02ad 0x1baa135c39f04d6 0xea424a439b8626) (w 0x50e1398142873f 0x11d20abc5b902ad 0x16ec23e44758a1a 0x121e2e1848688fb)) (q (w 0x123a244c5bf0911 0x1714249448f89da 0x5625580148927 0x19ba24ac4070c6d) (w 0xe2439d4497844e 0x12861c187348933 0x1ce2032c11b00c9 0xe1c3ae44ab8806))) (q (q (w 0x34003814089c7 0x1404586fe89db 0x140e10d86708117 0xf92297c0a50649) (w 0x1d3229dc3e10626 0xa2c16b453f815e 0x151611b82628a87 0x1aea2dcc4710909)) (q (w 0x18de0068011000e 0x1102337c40708a5 0x2bc08246eb844e 0x2f405f86ba8e6b) (w 0x34417683628e73 0x1cee0518729064a 0x18da3a6c1dd0989 0x1dee2ad81e903de)))) (q (q (q (w 0xcc23bec313087d 0xfa420b477f813e 0x1e0e17683228f03 0xcbc3a880870d75) (w 0xd7c1b1804f0f0b 0x1e2621384528f0f 0x114a3c5c0a30209 0x10ea3c6c55d0812)) (q (w 0x34424c478f87ea 0x22e048808a8f23 0x15223c9c1c507f5 0x1e5612986b903ba) (w 0x11023cbc0290665 0x18da3c9c43b0f26 0x1d642af46378ab6 0x7b40f386368f33))) (q (q (w 0x1e761f983e08f37 0xb5c021801908e1 0x204177401985b6 0x12123cfc323064e) (w 0xc9c04082ef0032 0xa5c13a40198646 0x1e7c17684830c3e 0x15842a785590646)) (q (w 0xb5c02182b48103 0xb2403a404385b6 0x15343cd84c484eb 0x1d0a164c1270242) (w 0x1572241c5230172 0x12162b184530806 0x1e1a291c28b0661 0x38c1bf474385f6)))))) (q (q (q (q (q (w 0x47412d47878dee 0x9f413f87868f37 0x1e1e17d861f0576 0x13923cfc17302dd) (w 0x38c37b42c98592 0x1e8e05d87128f43 0x3a43d2c2bb06c9 0x1ea617083968f4f)) (q (w 0x1dca3d5c2270425 0x1574147835f0566 0x39410847738aaa 0x1ebe1b487988f5b) (w 0x14123b9c7730d92 0x7141ff47b18222 0xa3c3c187728f67 0x1554242844b0aba))) (q (q (w 0x44439746c98d92 0xd8c07284e50a0a 0x8c416483968e5f 0xf4431683e7087e) (w 0x158c2af82e10f26 0x157c170872f05e2 0x108c2b284270a96 0xb2624286c90ac2)) (q (w 0x1aec05c85430659 0xd8c1af80e70566 0x150e3d3855f05c2 0x85410981b90369) (w 0x1cbe14883308c5b 0x156c2a883cf0512 0x1aec19a84230aca 0x1584213854b0f4e)))) (q (q (q (w 0xbc435d80b90f26 0xd0c262854305fa 0x152c3d382c9066a 0x158421184270aca) (w 0xb2636484850ac6 0x27c24183850a09 0x34430f82a10666 0x1d0c1b1835f009e)) (q (w 0xb2636482c905f6 0x27c28280d70ebd 0xb841c88335065e 0xbec1be84e50abe) (w 0x109c21285610aca 0x1ec41ca438586d2 0xdf4272855f05c2 0xda42b084230aca))) (q (q (w 0x852241c4850592 0x13122a1c2910cae 0xa2c195834b0956 0x15743b683990e96) (w 0x158c2ad861f04fe 0xcaa3a5c55f05f6 0x1d5617083690eaa 0x1aec07487610ded)) (q (w 0xa2c14887990eb6 0xb843a583750eaa 0x152c24182fb0abe 0x15441648369070a) (w 0x1b2424285630ab6 0x5b407082128593 0xd940478302870b 0x88c0b582128907))))) (q (q (q (q (w 0xb261648556890b 0x1aee1bd83770511 0x1582364c2e10729 0xb842af474b8f1a) (w 0x1d6e21c82128eab 0x1d7e1a483450511 0xa223b0c04d02dd 0x1dce1a8834f869e)) (q (w 0x187618b82cb0c39 0x18da241c48306bd 0xf3c144478d837e 0x1d543a447998882) (w 0xd8a3a4c36906fa 0x8ec220475581be 0xf4411784408f63 0xfdc115843e8f6b))) (q (q (w 0x110410583cc8f6f 0x1ee615b8715079e 0x83c109808d0369 0x1ef61df84350f77) (w 0x1ef422082170f35 0x1c6c3bd81e30a9a 0xb243da87b70c6e 0x108c2b284270a96)) (q (w 0x155c3a485570ac2 0x1d2c21185650a0a 0x28c34847498ac2 0xd443dc834e8ef7) (w 0xe74147877b098a 0x156c2a885550aba 0x1ee21a7c3350592 0xd3c3af87bf873a)))) (q (q (q (w 0x1ebc164855b0aa2 0x15942a58749066a 0x1d2c2258423084e 0xd3e2b085570a0a) (w 0xff23a4c1ab03a5 0x8fc22041c5838a 0x8fc31b474b87a2 0x103c2ae47af847a)) (q (w 0xbec30f47c18aaa 0x103c2aa87c38692 0x1f16164834f0aba 0x187c3e3c2a30655) (w 0x10442a447c985f6 0x1e1c197855d0e72 0xf9239cc74305f6 0x1ce43e047cb8602))) (q (q (w 0x1da239cc34f0f8a 0xfc62ad855107e2 0x1f023e2c3490f81 0xfc43e284210f92) (w 0xb241a7873907da 0x1ce6096871087e3 0x15323e0c17f087d 0x18dc2728239024e)) (q (w 0x1c2a3d7c1bf0f5e 0xb1c3af47c586f2 0x6b410842c785f6 0xbec3e383748f93) (w 0x156e2ad85510e86 0x1f0e1a787c30591 0xd44262877b0a09 0x155c3c183350c3e)))))))) (q (q (q (q (q (q (q (w 0x1574147833507e2 0x1f0c2aa834f0592 0x1d7c16387c48ef7 0x1e0e1f88452858f) (w 0x11ca2aec28f0ab9 0x10c04084810672 0xf5c2a785590aba 0x10c1c680808087)) (q (w 0x150a021c3d70aba 0x195c37b83e50796 0x1d4430f832b0f0a 0x15443a182fb0f0e) (w 0xb843a083948103 0xcf426281f10a9a 0x152c04085550eb2 0x155c3c18565084a))) (q (q (w 0x157c164834f0ef6 0xdbc1b580428103 0x2041b487430aaa 0x155c1f8877b0aca) (w 0x1ebc12d4043869e 0x49c1ca4081842e 0x20421f837d09ca 0xcf426281f10a9a)) (q (w 0xb842ad85550722 0xfb4210871b0aae 0xb24021834f0ef6 0x5fc3c640818abe) (w 0x2041b4870b087e 0x1dec02183ed0e36 0x1bf2021c2c9069e 0x10f2040c27f07ea)))) (q (q (q (w 0xcf429742c987a2 0xdd43c78288869f 0x10e0218552871b 0x24a1e5c39b0885) (w 0xfa43464097812e 0x11ce113820e87e3 0x89c13181970cc9 0x150e074873c8a5f)) (q (w 0x152e17f80bd065d 0x8521f7c3ef07bd 0xc043aa454d8362 0x154634584a28a9f) (w 0x157a2acc3f3087d 0x10e2ab804308c6 0xff22adc2250499 0x77c384455d8632))) (q (q (w 0x4d42a8461f8086 0x156c27245518212 0x65c251455b86e6 0x13140ea86430c6e) (w 0x10c12987950a92 0x1522251c50502c6 0x18de12981170e9a 0x42402184490725)) (q (w 0x112431b83928c87 0x98a282c5050086 0x10c282855b0946 0x77438444a38abe) (w 0x158c1a184c50a0b 0x128e02184a30e9e 0x156e2b285570c86 0x156c1b9855109c9))))) (q (q (q (q (w 0x15942ab84a30abe 0xd0c30f85628947 0x10c28284c50946 0x1cfc1b144a38aae) (w 0x139639f8364898b 0xcc2282c3730e21 0x10942b345518ed6 0x157e03881028ab7)) (q (w 0x5122b2c19304b9 0x1e220a2c18d031e 0x6e410a418d8812 0x34292418f8426) (w 0x84a30fc5730022 0x1c30f463781ca 0xc6418783de8c3f 0xd94047835e8c87))) (q (q (w 0x661c380188ccb 0x141a30fc5730c3d 0x65c2a2468b823a 0x1a360d882108a8b) (w 0x1f2a226c44d0ee9 0x1c462b585250cae 0x1d06109808d041d 0x1d0e0f381ed0c3d)) (q (w 0xd8a3a6c12509c1 0x6f40da474f86ea 0x1d6604481408eab 0xf941ef81bd0365) (w 0xcbc15082928ed7 0x1dd617e82938666 0xf923bdc2fb07c9 0x6f617d83df037a)))) (q (q (q (w 0xbec0de81b307c9 0x85411081b48f07 0xb441d342218426 0xec614583b08f0b) (w 0x129a3c3c1930ce1 0x56c1d744a7832a 0xaac1518330875f 0x71621b81c48f13)) (q (w 0xadc1b282d10799 0xe9e0bf83a6886f 0xec23c6c1930309 0xc441b243b182b6) (w 0xc0a3c7c76f0606 0x56c2f547958622 0x1f0e05281cc8f5f 0x10f41ab82070799))) (q (q (w 0x10e437147c58876 0x10fc10483648dc7 0x1f141de83bf0dc6 0xf841ef809107aa) (w 0x115c3a3420987da 0x19c038849e8dc7 0x143c03184ac8f8b 0x1acc02147c58f8a)) (q (w 0x18be31786468d67 0x141a323c4630f51 0x4123e3c25504a2 0x1ebc2b847cb80e2) (w 0x87c0c9866a8f5f 0x17cc279859f08ae 0x1b0a10fc5ed0a26 0x104c192466b8326)))))) (q (q (q (q (q (w 0x46c25447cd815e 0xf323e7c59f0a16 0x7cc27683d302d6 0x9f414282b706a6) (w 0x4743584285836e 0xa3c1708071015e 0x91c2e786b30a2e 0x17d42ee85e90b46)) (q (w 0xa240f885730bf2 0x2441ea828506a6 0xcd43ae424784e2 0x135c209834e850b) (w 0x1ac62ef85eb0aea 0x10442e5834f099d 0x10a1a7c56d0b92 0x94425146db8db6))) (q (q (w 0x15bc20886db0c5e 0xd44358834f050a 0x67410482fb048e 0xf7c36c864305da) (w 0x7bc276424787c2 0x13e2142c1b7090a 0x1b6e2c7851b01ae 0x146428787710a25)) (q (w 0x1f3a3aec5110a36 0x1f46084807b0ca6 0x180c3e9c40f0a7d 0x1b643e881048fab) (w 0x1d5e3e387568faf 0x84a3ecc2fb07bd 0x6040be83cd06ba 0x1f5c3ae418182d6)))) (q (q (q (w 0x27c01280770f8a 0x14643b8850e8ebb 0x16723ebc5110a36 0x96c0828569015e) (w 0x42410f870f0fae 0x1d7401880cf00be 0x10c35e86d90c5e 0x85c11681770db2)) (q (w 0x84c0a081f50c5e 0xacc1ae82bb050a 0xe940db84ed02d6 0x57404883d504e2) (w 0x15dc3ea851a8063 0x142c36584e082bb 0x1382142c1030a42 0xa143e8850b024e))) (q (q (w 0x1f4410f42858cf6 0x144a10fc2850a26 0xa162b885db0fa6 0x14420aec15d0bc1) (w 0xb8408182db051e 0x4241a7828502ba 0x87c0f882630d62 0x1f120aec6b30cf6)) (q (w 0x1acc0ae805f00ee 0x84c06880e50eae 0xc41e6817f02f6 0xabc15487d90302) (w 0x5ac37e827f0546 0xf540db83a509da 0x824123871b0842 0x2441768271033a))))) (q (q (q (q (w 0x84a018c3e107be 0x1094102415d874e 0x166c038850a8303 0x340038486840b) (w 0x145c008421f8bfa 0x340038528848f 0x1c23a42858b16 0x91e1238517001a)) (q (w 0xa121a7c61f04a6 0x1f1c38442858022 0xfea33dc1dd0c5f 0x1104358c43d0636) (w 0x34008852c8d7b 0x1962365c5a3000e 0x1ae237ec3e10a76 0xbb4271467b8cf6))) (q (q (w 0x1c26048836689c7 0x83a322c6450afd 0x1ac43da470f837e 0x1eea358c22f07a2) (w 0x1bbc1fd4757845e 0x1d7601d80ce8ddf 0x1c3a3e0c7c10875 0x1bbc1fc470f836e)) (q (w 0xb8c17585d28ddf 0x1f1e25585a685c7 0xa4a322c6550c89 0x112420d465585fe) (w 0x9442aa445188a2 0xfb421e47d18ade 0x1f56147856c8fa7 0x1a423ebc0670949)))) (q (q (q (w 0xcf434847db814a 0xcbc3a880c08fbb 0x1f8607183648fbf 0xfc06747e38576) (w 0x1f9e11886368fcb 0x10f23f4c04f01d5 0xd8a3f5c3f70456 0x8f421f47ed81ca)) (q (w 0x1fc61b484408fdf 0x1fce28484250a41 0xcfe19d833f09a5 0xcfc26e833d0be1) (w 0x176c1a184d0867f 0x16ca19fc33f0bca 0xa8c3a946a38d46 0x8cc12347f58656))) (q (q (w 0x7a412347f7846e 0x42c3b247f983de 0xe941a984208ecb 0xd4e14083a9050e) (w 0x144a1d2c36906c5 0x194e329849f025e 0x1fee2bb82e10ad9 0x187a3fec0d70205)) (q (w 0x15b230fc1970332 0x49c12e47ff80e2 0xc6c0e2425d8432 0x1d0e0ee8742838b) (w 0x140a329c6530f9d 0x44276445b88b6 0xfc622a83f089db 0x128a281c3890f99))))))) (q (q (q (q (q (q (w 0xe2439a44a38db2 0x191e1c186468e6b 0x1ac2364c4630d91 0x113c39146b182a2) (w 0x192600486488e47 0x2023b6c6c10ed9 0x9243c64081850e 0x141609385048f1b)) (q (w 0x96a22ac4550e59 0x9240c2472d88be 0x60612281808f9b 0xc8a122c3890f15) (w 0x117c1cb4389870e 0x1f3e124863c8f17 0x1cd2276c15709d9 0xe0c364480184a6))) (q (q (w 0x1b261bc87b88707 0x1cb222ac42308a9 0xde43df472d825a 0x1efe23287ce8f73) (w 0x13fa00cc40f0031 0xa123e7c5f30222 0xffc1f042858b16 0x943cb43ff8a76)) (q (w 0xc00280ea8a77 0xe26147838881d7 0x1e5e2ec828f0c11 0x1852401c2e105b5) (w 0x932402c609076a 0xb942e541fb83f6 0x4424948078962 0x20262ff8007001a)))) (q (q (q (w 0x10fa228c34308a1 0xc4c197480b86fa 0x203e1ba843e901b 0x1bf2408c0870421) (w 0xd5c1954813835a 0x17f41f48600902b 0xfa410f46018bfe 0x3400884930cee)) (q (w 0x50a1f4c601000e 0xe8c003800d0022 0x205e0d184ec8c03 0x84240cc0110279) (w 0x18da384c0e70e12 0xa3c00c4637844a 0x206e17d87508033 0x207606a80d308e1))) (q (q (w 0x91a40fc0e506c9 0xaec3b748218332 0x208e1ce83cc8edf 0xf82412c1ad041d) (w 0x114428948278386 0xe6c1ac843e88a3 0x1a9415086f88737 0x1ac237cc32f0666)) (q (w 0x20a6111816b104a 0x14240ea824703be 0x1144260482b83f6 0x1474369851f0cf6) (w 0x7ec2848223104a 0x91c415816b03be 0x1ae40fd850903aa 0x11440ed86b888a3))))) (q (q (q (q (w 0x14ee17d853a88a3 0x1382228c4510c5d 0x65424f467b86fa 0xe9617683a48da7) (w 0x1802415c28f0a1d 0x1d42416c1d903c6 0x15762ae83fd0626 0x1bda417c22b0421)) (q (w 0x130a418c04d00a2 0x1c26a800d0022 0x1c09f44c389aa 0x18041ff48338022) (w 0x14ca41ac1df03b6 0x173c008800d000e 0x17440ad856c906f 0x1abe35780429073))) (q (q (w 0x134241dc4110c09 0x14e241ec0af0142 0x20fe0068011000e 0x49609281210935) (w 0x21060fd840d0341 0x15ba0d0c1fb0341 0x20f641e84c70146 0x44e08981170961)) (q (w 0x20fa421c00d0029 0x1c23e483f8bd2 0x21162fa800d0022 0xd8a10fc011043d) (w 0x211e17d82c50df2 0xaae15182ab0c2d 0x212614f82a70c2d 0x1b8a425c38b05b9)))) (q (q (q (w 0x2bc0e646e383f6 0x213e0c98258909b 0x2092376c6ed041d 0x85c427485182d6) (w 0x215603885ca90a7 0x17ba361c0710d85 0x114242bc5f30d6a 0x95422848598496)) (q (w 0x21760fd845290b7 0x217e2f3880b09e1 0x218620684130bc5 0x66a431c6d908a5) (w 0x9ec3b6419b82c6 0x1d82432c27304e2 0x98a3b0c3cd0d92 0xa3c16d4867832e))) (q (q (w 0x1bee0a886fa90d3 0xdae1b7836b08f5 0x1b9a1b7c21704b1 0x36c234447b8602) (w 0x11a6212885c81b7 0x176a435c1fb10c5 0x8dc29a486d823a 0x21c60f6853490df)) (q (w 0x3ca437c23310dd 0x119412f487382f2 0x976233825c90eb 0x21aa43bc46710b9) (w 0xfb421f4879884e 0x21f621385e290f7 0x1f4a43fc2390a69 0x64c22d488187a2)))))) (q (q (q (q (q (w 0x7260fd81c888b7 0x1d1a06cc0d901b5 0x7ec2ed84590db2 0x177a06dc5850bce) (w 0x36e2b780db0822 0x16140fd879b0a21 0x1442441c5db08ce 0x220c2ce4885823a)) (q (w 0x167432788769107 0x21de2c286d90bb6 0x7f42ef815b0929 0x15542b785e510ee) (w 0x7f62ce85851106 0x114a24ac37d10f5 0x1b640fd849510c2 0x13c410b85db08ce))) (q (q (w 0xfb42f144958432 0x7f424a842710be 0x167444182170432 0x36c215856f0b0a) (w 0x12561da85e083fb 0x161242fc23510fd 0x117c32786d910ba 0xe8242ec5db0bca)) (q (w 0x9ac1a084790922 0x117c1d68419083a 0x67c0ad85e50856 0x176c3278427092a) (w 0x17942c2855501b6 0x193c0e4419f8ade 0x16142aa856f02b6 0x67e2ef885d033e)))) (q (q (q (w 0x7bc42f88810a69 0x6842f141c983d2 0x15bc208815b0392 0x155406d81fd0bbe) (w 0x6ca06dc19f0b0a 0x20f4288419f8122 0x6ce233879a8343 0x726233821b0f0d)) (q (w 0x10f20c6c1fb0319 0x1e720fec1c3037e 0x18f42f041a5834a 0x119c2c281fb0aaa) (w 0xe861b483828683 0x22142ce83410bb5 0x14421a0c59d0bb6 0x14d223cc59d10da))) (q (q (w 0x7540ed886f10ce 0x147a248c0db0682 0x188224ac57b0932 0x12642be45e3851e) (w 0xf6c1ee80308c43 0xf6e209853e8063 0xa3614683390d21 0x142c02182050209)) (q (w 0x12b417084b68673 0xcec30642e385c6 0xbae1ca839305d6 0x15d21eec4570bd9) (w 0x141a22bc413081e 0x191c2cd453f8ffe 0x20f405284c08f0f 0x28c3e5479b863a))))) (q (q (q (q (w 0x55c00688328f3b 0x20ce36085fc8fff 0x15a210fc5fd043d 0x217e102885d9002) (w 0x142a430c7a90a35 0xdb423f485f90be 0xa3c1d7436d86e2 0xebe03887fc86e3)) (q (w 0x97a23fc1670f99 0x119c31e47cd8496 0x1ff60b482128c7b 0x20ba436c05701f1) (w 0x14ca437c00d102e 0x210a43bc0e901ce 0x1b52421c0070022 0x1b5608e84670496))) (q (q (w 0x21fe30784250b1d 0x21b2440c4270ba9 0x1d1c2c7486d847e 0x26c07a47478c1e) (w 0x8f407b437786ee 0x56c36148838132 0x221602980748d87 0x1462169c2d300e9)) (q (w 0xcec20e48878822 0x104c2f1488988ce 0x177c208856e8bc7 0x44247488b88ae) (w 0xe0a446c00d000e 0x8f4142488f824e 0x102c302423d847e 0x1222362c6c50bbe)))) (q (q (q (w 0x224600680070022 0x3d2449c12709dd 0x13aa44ac24302fa 0x109c2bf48978222) (w 0x5c60b887fe9133 0x226e20684090ae9 0x20ee44d883b0af1 0x1a4244ec11109d1)) (q (w 0x127244fc28f0676 0x2022450c1110236 0x146a451c239046a 0x1b4e0c381030da6) (w 0x183a452c13704c5 0x1482453c46308b2 0x1d3424f48a98f9e 0x1c4284474d9142))) (q (q (w 0x129c2c748a18b06 0x22ae213851c894f 0x151a443c8870a0d 0x184a456c285084a) (w 0x1642309c427084a 0x184e30985950846 0x12b6287811b0959 0x175a457c10d09e5)) (q (w 0x88c43348b1880a 0x22d624c85129167 0x22de08e81170995 0x22e608e812d0981) (w 0x45c24d81970985 0x44425f48bb8236 0x48427048bd822e 0x2242090c8bd0982))))))))) (q (q (q (q (q (q (q (q (w 0xebc26448918bf2 0x9121d7c4bf099e 0x1ea42f048bf80e2 0xd0c2eb48c18b92) (w 0x1e742f248c3899e 0xd0c2c9479d89ba 0x231e3ff8472918b 0x12cc4214817902e)) (q (w 0x12fc095849c9193 0xd0c30a4125824a 0x231426444bf89be 0x13bc1b985d8918b) (w 0x230c170862686e7 0x1302465c393072a 0x126a095c11b0256 0x2336095849f022e))) (q (q (w 0x147a458c8b10b91 0xc74202885b0f3a 0x1cfc08b873a880b 0xc7420288b08e77) (w 0x1aa627686a8880b 0x45c06281df0809 0x15341e3872a880b 0x30c045c08b010e)) (q (w 0xcf408b873a8187 0x2142202c40510b6 0x1c941b3454d8446 0x1cee321876c8e4b) (w 0xf1432c831b06bd 0x190a32cc6fd07c6 0xa441aa86bb0eee 0xccc197829301d6)))) (q (q (q (w 0x219432c81d1108e 0x1ea232cc2fb0d82 0x17262e485e1067e 0x77c2e481df0cb1) (w 0x17262028117018a 0x21ca248c1350921 0x1512130c23704c2 0x100c2c94545826a)) (q (w 0xa0c1aa46598b1a 0x15340ea88348dfb 0x17262e4876d835a 0x1dde20084030c09) (w 0x182a3cec4090c21 0xdca41ac60f08aa 0xdce1c9839705c2 0x21ce2ea84550bb1))) (q (q (w 0x1dde3bb879d0c0d 0x20da3cec8730bad 0x1832439c8910f52 0x1e743d48835906a) (w 0x45c2e481df10b6 0x1e7417088349163 0x20d620486028f3b 0xb843e5809f0aa1)) (q (w 0x1ad22a8c8c300e2 0x77c25f86110eee 0xd0c2e480c510b6 0x1c37f45c99162) (w 0x1c40c46b589da 0x1c920abc00d02ae 0x230417d877b078a 0x74404f811710b6))))) (q (q (q (q (w 0x8e416441d1880a 0x1c7e38f858e8593 0xcbc19982a106a9 0x178425585e486ab) (w 0xdd43a545e58bbe 0x211c35a82a101d6 0x1b04149832f0666 0x7540e886a505f6)) (q (w 0x77c2f285c903b6 0xf443f841d1880a 0x230c45188090706 0x7540ef81db0c4e) (w 0x45c06281d10686 0x1bbc16441d18b92 0x76c439823907a2 0xcfa150c1d503be))) (q (q (w 0x77c19a86270aa2 0x45c062885b0542 0x7460e882a18b92 0x1016370880d07f5) (w 0xf1c0d281db0ffd 0x89c41286930a9a 0x7462e481d1034b 0x1ac40ea81db102d)) (q (w 0xa822a6c2270d26 0x218428741d183a2 0x151412342a183a2 0x127c0e881d503b6) (w 0x31415081210256 0x77c28f412b83a2 0x4ae0e8812b0686 0x210a0e8c6350a31)))) (q (q (q (w 0xa8608d84b303ce 0x18d2259c61308a5 0x18d426b4551884a 0x10940ef84dd10b6) (w 0x4ac0ee84c909be 0x179622a84da8b93 0x76c261837d0e95 0x172409581dd03aa)) (q (w 0x22f442d83ae8b93 0xebe09585c90982 0xeba2e4c87d0b09 0x77c26e43af83ba) (w 0x179235ac1dd0256 0xebc35a885b0eda 0x151a2f2c12b09be 0x13d444646b58846))) (q (q (w 0xd94235836689eb 0x1b0621185e688d7 0x130a2f2c1dd0bc9 0x7740ef81db1052) (w 0xebc09585e503aa 0x136419e85e08257 0x180c20785e083bb 0x17960e3879a875f)) (q (w 0xd0211ec2310479 0xe1c43444918922 0x1b860448810870f 0x2132377c2530ec9) (w 0x9240c847258826 0x1d9620388888323 0x1f0a3cdc8bb116d 0x117c20d47c3880e)))))) (q (q (q (q (q (w 0x96612482588fe3 0xbaa1c5c38b0f95 0x9440e742eb8702 0x1f2e1ad82128703) (w 0x1b4a406c45104b5 0x94c39246d390b6 0xdc620783708e4b 0x6ca12ec1fb04b9)) (q (w 0x9541c541b38496 0x1d861e787609023 0xe1a40bc4ed118d 0x20ac28c481980ce) (w 0x163414785829053 0x210e21384c89057 0x9c41ef484d89b6 0x19f633e86f090c3))) (q (q (w 0xb9603382e5070d 0x21a625e86090bb2 0x161a439c1ab0281 0x105a2c2c5850676) (w 0x22bc28948898676 0x179a3a6c74d0962 0x183a2f3c5f30676 0x42c279488d8846)) (q (w 0x216c3bb88569147 0x128e3b684a30256 0x161c21286350bd5 0x128c357812b049a) (w 0x128c357812b0be6 0x1db620186e2849b 0x154630185510b1d 0x934357812b0be1)))) (q (q (q (w 0xbec1af424d8946 0x215e04f88108947 0x9340d2854d0499 0x100c37a82c8834b) (w 0x17ac2f8883f0c46 0x4ac0ea81db0bda 0x69612681a50d5e 0x14d4404833b107d)) (q (w 0x76e455850883ab 0x9361428427043d 0x153630284270b19 0x188e2c384270bdd) (w 0x182c37ac4270b1d 0x178419d85ec90b7 0x109c2c948ab8c1a 0x1612458c611115f))) (q (q (w 0x188c458833b10fa 0x16162c2859290fb 0x1bda45dc23910cd 0xc641aa48bd8576) (w 0x152c0d780bd07c6 0x2f4350435585fe 0x14b43df84888a97 0x22dc45c850a9183)) (q (w 0x16b43c085a8916f 0x231e0d286b89187 0x230e2d288c30b4d 0xe5a259c6450965) (w 0x694463879d116e 0x4b4264479d867e 0x57c38148cf8afe 0x30e3ce80c311a3))))) (q (q (q (q (w 0x163c2c684ab0991 0xaec27244ab83f6 0xdca46ac33f11a7 0x1d1c46a833f01c6) (w 0x235632680c30956 0xdca262c3010989 0x235446084c501be 0x12ac0d286af0e8e)) (q (w 0x193419f879d0186 0x1e02061c1a5116e 0x169c2d685a90686 0x114412584cb0b4a) (w 0x10dc0ae424b834a 0x3a415d816d1046 0x2f437f415d873a 0x57446043738356))) (q (q (w 0x30c0d283730086 0x92e0d288b70496 0x1ae402185431181 0x69412588b706aa) (w 0x1ddc259424b8186 0x13c46044ab834a 0xbec1aa836306be 0x12ac0d2839306d2)) (q (w 0x22dc12586af0186 0x1db4313404f834a 0x13c4628625097e 0x1e0433b404f8496) (w 0x1d22061c48708fa 0x30a0afc0b302be 0x30e027815f02ba 0x13e41b480e10f49)))) (q (q (q (w 0x146a125c7450726 0x183c1258355823a 0x13c0af80c30912 0x1a8a061c1a51186) (w 0x57c0ae85b30176 0x30e061833b009e 0x57c2a181431025 0x15fa027c04f0186)) (q (w 0x30e2d285ad0eda 0x196420181c90c11 0x5760d280c308a6 0x30c0ae811d03a1) (w 0x30a0aec6af034a 0x13c0d286af0f7e 0x92e08e87f28393 0x1914061815d0392))) (q (q (w 0x1692061c1a5009e 0x1544307415d8c6a 0x13c0d286450186 0x30e3d4859a809f) (w 0x726109822f10dd 0x12ae26583430185 0x5a443744b3916e 0x3a40f081c98392)) (q (w 0x13162d1815f0a5a 0x8440d583850281 0x131425943858462 0x10a259c04f034a) (w 0x12cc46384c58f7e 0x11fe23f82148aa3 0x84c10881ab027d 0x138428683848b67))))))) (q (q (q (q (q (q (w 0x154408e8127009e 0x38427043858966 0x138406e84748c4b 0x49c08e83850c4a) (w 0x1ce21c2c4b30aa2 0x146028836506d2 0x146c02886d50425 0x6942d3862709b2)) (q (w 0x13c0e481e1070a 0x1362028c3850bf2 0x16cc10b872d02be 0x231c02884890026) (w 0x1461c281a50b4e 0x57e07480e70911 0x12aa028c38500a2 0x231c02181a50f7e))) (q (q (w 0xd0419d88d2870b 0x1440d283850176 0x814401859a870b 0xcec1a083310516) (w 0x160a255c0c3066a 0x1efc25544b39102 0x231c02181a5070a 0xdf43d2438580a2)) (q (w 0x142c08884eb0957 0x47425584e08aa3 0x6941c28551024e 0x2ec3504385809e) (w 0xcec1a183410996 0x6942968787066a 0x15c11f80f28957 0x2540eb81e10022)))) (q (q (q (w 0x194c285811109d6 0x14b42558109116e 0x14402781a50b46 0x231c26284ab870a) (w 0x76c1be854e8aa3 0x47423a84e103a2 0xe142558551024e 0x13e02888c7009e)) (q (w 0x132a0e8c2e10b35 0xcec1a183410f46 0x109c2d480c3066a 0x13aa061c57f02ba) (w 0x30c285811101c6 0xe1644b850a82bb 0x30c0ae852d01be 0x14402784c50187))) (q (q (w 0x13820aec1a5118e 0x37c27044ab81c6 0x49c08e84ab08ea 0x69402780c302ba) (w 0x1cfa027c051118e 0xaec37b83651156 0x231c31a84270c16 0x13c30180510b1e)) (q (w 0x146c2af85d28187 0x231c02180c301a2 0xf141b34043809e 0x182c0d7830107ca) (w 0x12242c78635084e 0x13e410c84608187 0x10c24480c301be 0x163c0d285a7118e))))) (q (q (q (q (w 0xd54027860300a2 0x10e0d2804f0b4e 0xe14093811d09c1 0x14608e8474809f) (w 0x30e2cd811d0a1d 0x14620aec37d06c5 0x14b21c2c5a5023a 0x924229405180a2)) (q (w 0x114e2b181a50b56 0x114c32688bd0eed 0x92439844538086 0x12ae0d285ab0ac6) (w 0x1ddc05e81af0dfd 0x114c24984ab0c9a 0x1e3a229c0430c1a 0x12ae005873d0576))) (q (q (w 0x13f412e81930ac5 0xaec30a836506fa 0x16ac2558593084a 0x85c2b2856284bb) (w 0x97422785c50b66 0x18340d285ab08a6 0xe0c2eb44ab8086 0x22c4180836306d2)) (q (w 0x183412e84930956 0x97622981a50086 0x12ae2eb83a10f4d 0x12ae25588bd1161) (w 0x2f41b988471161 0x114c12e84ab0926 0x976021860d0bfe 0x6cc28f437381d2)))) (q (q (q (w 0x16ac2c984fd0432 0xdcc07181b3834a 0x124a1b9c25d0086 0x974021837301ce) (w 0x114c06f81b288a7 0x97402183730926 0x97608e851e8367 0x69402185ab0366)) (q (w 0x1e5c212882a8087 0x23404783e48367 0xdce21285d8811f 0x114e3f988a100e2) (w 0x4be097812d0935 0x126e28b811d0b45 0x211a255c2b31095 0xf4c41144c5817a))) (q (q (w 0x9b419543d382d6 0x2f43ba426d84e2 0x154617e86e68a2f 0x7340d0c5e50341) (w 0x1e40bc805c8abf 0x16fc144456380ea 0x4c3b545a38bf2 0x1f0a2d9c27304e2)) (q (w 0x85c12c45c59072 0x33c0e0809c84b3 0x1d840b98822813b 0x132408f84e88bcb) (w 0xa40128330823f 0x464087849c8053 0x175c20185d0893b 0x15c433785f08c4b)))))) (q (q (q (q (q (w 0x134c08985128c4f 0xa8441f4113919a 0x30e06185ca8543 0xe4a31ac6d90dc5) (w 0x4a425843938db2 0x20fa094c12f09a6 0x45c1c1412f899a 0x180c2088576899b)) (q (w 0xe5636c83948c8b 0x18d2337c5450d11 0x69435346898806 0xa4432446a18db2) (w 0x1a9e36c88ca8d47 0x167c279810f0a25 0x1b64080404f809e 0x25405a80ce8203))) (q (q (w 0x143c170851a8d5f 0x1b8e05f872e8dab 0x119e23184670b4d 0x169a397c8930b35) (w 0x9242b2463f8c7e 0x12d40ad84a48acb 0x189e36c8626896b 0x344081c6d90205)) (q (w 0xc4418b87528e63 0xc5e41c865a8623 0xf7645383dd0be5 0x40a377c6d90ddd) (w 0x1b64331473980e2 0x1384091849e8cc7 0x138639785ca8247 0x1cbe27c81270bd9)))) (q (q (q (w 0x15c212ec25d0be1 0x1804354468b8d16 0x1f2402688248d53 0x48e24e81228e7f) (w 0x1276203840d0c21 0x12742bc84010af5 0x41636c8104893b 0xe5a191c6d90645)) (q (w 0x1b6408343978db2 0xe4636c8390820f 0xca2193c6d9064d 0x1b6419243298db2) (w 0xb6636c82d8864b 0xb5a16dc6d905b5 0x1b6416e42d78db2 0x184636c863085bb))) (q (q (w 0x93a22ac6d908a9 0x1b643bc424f8db2 0x63636c818c8c63 0x1e2a282c6d90a09) (w 0x1b6423447458db2 0xce636c833888d3 0x4aa369c6d90da5 0x1b640d2412b8db2)) (q (w 0x10e36c8042834b 0x2182272c6d909c9 0x684283427384e6 0xbb419141a1907a) (w 0x1d1e0ad83808db3 0xca23a4c2ed0649 0xa3c194476185da 0x1dd615982d88edb))))) (q (q (q (q (w 0x4123bcc28f064d 0x7a43dd478180c6 0x14c07a4787844e 0x184603886108f17) (w 0x20ea0fac1c303e9 0x344080478f838e 0x1e7608e87be8f2f 0x15e4223812b0b52)) (q (w 0x4ae2f7851d0f1e 0xee23c7c07105b5 0x47428e43b98f12 0xc1c04184768f47) (w 0xc3403e8476860f 0x1584095860a80fb 0xc3619d83908257 0x87a23bc45910c5))) (q (q (w 0x151410fc1ed03ce 0x46c08884b909f6 0x1e8e3d185a90a3a 0x1e96067861d00f5) (w 0x1e8c26d81170a39 0x1ea603881068f47 0x208a3d1c7a30bdd 0x2bc08342cd859a)) (q (w 0x175432385ee9007 0x204e19a87a30c16 0x1d7a415c3c90429 0x1794220483b856e) (w 0xd941788289079e 0x17f42e1837506be 0x197e0ad865e8bcb 0x97a41ec0711095)))) (q (q (q (w 0x111422781930f46 0x5dc0be807a90c3 0x21be39c86b282fb 0x119c2f684650b3d) (w 0x7cc0f587fe88cf 0x22dc08a859e9103 0x225e03181029127 0x13ca453c46710c5)) (q (w 0x119c2cf85870dba 0x494094859e9163 0x1f041ab83cc824b 0x59441b83d102ea) (w 0xfb41ef820903b2 0xc5c2a941298d56 0x1eea0b2c44f02ce 0x113c0b2855310a6))) (q (q (w 0x175421385830fd6 0x166c233883703c6 0x109c2c187eb0ba6 0xf320b2c1290baa) (w 0x5ac3da822f0f96 0x1754213858302ca 0x1c3c41b41658252 0x16c421983750e1a)) (q (w 0x20da18bc3d10b9e 0x1edc3aa843383c6 0x83c3a08317087e 0x1754213858307a2) (w 0x1c6c41b43178252 0x160c18b84350456 0xf4409485d5084e 0x4a60b283bf02ca)))))))) (q (q (q (q (q (q (q (w 0xf4441688390759 0x5961cc85d10896 0x64c0b2836f0fa5 0xe74227859b08ce) (w 0xe7435585530766 0x1c5a094c5d30252 0x1ae44534165822a 0x13440858510862f)) (q (w 0x176a1b7c4f103da 0x124428884f10222 0x13c407286ce875b 0x79c26885110216) (w 0x8941b7410b875a 0x42c29a819904c6 0x11e408483ad1166 0xdbe11282128217))) (q (q (w 0x12bc2ed811b0a21 0x94067410b8216 0xcc03d807901de 0x3be0fa8420804b) (w 0x6820fac0910369 0x73413184af026e 0x15bc0c1818b032a 0x60e2aa87d11116)) (q (w 0x177a0c5c1e710e1 0x15542b7819582b6 0x15ba0c1c183075b 0x36c3e8888b0dda) (w 0x60e0c18167075a 0x1f44445855f0add 0x60c06d82230316 0x36e2aa856f032a)))) (q (q (q (w 0x155406d87bf0b39 0x1cdc21e40db8216 0xd641f241838456 0x36c2f0418b8422) (w 0xbf417d81b481b7 0x98c0b18170832b 0xb9c174868e875b 0xd7c3f4836285cf)) (q (w 0x216408786dc85d3 0x1ae40ef81a4886b 0x1ab40d244798892 0x45408241a583be) (w 0x2f405f848883bf 0x12461ed8512817b 0xe4a257c40d10d5 0x7fc33844d18676))) (q (q (w 0x7fe2228071030a 0x7fa278c25308a1 0x1adc2b241ff8326 0x7fe0fd81fe8a6b) (w 0x133213ac2c304e9 0x1e8c391455386d2 0x155614482910efe 0x207a2afc33b0c8d)) (q (w 0x1554333456f86fa 0x204c2fe867f0626 0x34428e835f0cca 0x208c1e7837d06ca) (w 0x182c43085608aab 0x155421f823b0b52 0x121e1be8665090e 0xdf4243874b02dd))))) (q (q (q (q (w 0x110411d85a8890f 0xdf42b083bd03fe 0x182c2ea85910f46 0x1f920ffc4870a3a) (w 0x23143f844878262 0xb6403886b28aab 0x1a14159858305c2 0x162c1be867f089e)) (q (w 0x76c3be85db8b1e 0x188c0ff842706fa 0xdf433f87988bbf 0x7fc21385df0b16) (w 0x19961de83648bbf 0x176c311466786fa 0x176e33381db06ba 0x213404f8039019d))) (q (q (w 0x188c08e87290e46 0xd7c18782f10b92 0x3c407681db0bb6 0x113c33380d10cea) (w 0x8f4215866d06fa 0x3b6189843a8073 0x4742c186470b1d 0xcd43a8887c81e3)) (q (w 0x76c076862301e2 0xe34215866d0cea 0x162c1be867f0072 0x3b40ae40f18506) (w 0x177c1be803901e2 0x208a01cc1ff084e 0xa241e782b702de 0x19fc2ef823f0072)))) (q (q (q (w 0x7fc213858b06fa 0x3b60b2884c8073 0xe413f879303e6 0x8f4215866d042e) (w 0x76c0ff842706fa 0xfea078c37d0882 0x59601c827f0386 0x15fc12f81930d65)) (q (w 0x163c227844503de 0x188c4268427022e 0xdf43a583f7049a 0x7cc0ed81ff02ca) (w 0x1d2c0b283f7049a 0x5be405816586fa 0x1722189c27d0d45 0x7842b383130932))) (q (q (w 0x8f42c580d10cea 0x10ac3368623023a 0xe41be816f0cca 0xe60ff842701e2) (w 0x10ac10b80ed0cd9 0x10fc01c81ff084e 0xe60ed816506fa 0x3b6227844504bd)) (q (w 0x11fa078c0dd01e5 0x5960c9844f0e62 0x110a0b7c4450321 0x9540824191840e) (w 0x8f602885b683ff 0xe5a106c20d0de1 0x45c26b412d825a 0x144a12fc5190bd6)))))) (q (q (q (q (q (w 0x11fe45b84d31126 0xe961c983a50649 0x176e26f842309b5 0x17b2161c2c30599) (w 0x64c2d642cd83ba 0x1c428c45df8c1e 0x126e24d85e88ccb 0x199e17188070bd9)) (q (w 0x19b62c684250c11 0x19c60b086cf0ffd 0x1f6a33ac4f1020d 0x11e42a446a3867a) (w 0x956228825504a6 0x1cb20c5c18b0881 0xb43814451842e 0x180434d402d805e))) (q (q (w 0x6b438281730ce2 0x1caa23cc1bf02c2 0x19c609f814304e2 0x1f2234dc8250dc2) (w 0x11e60d681d308f2 0x22e002808b11a1 0x166c412819304b1 0x95435983c70ba6)) (q (w 0xf3212cc1a508ce 0x11e4105817f06ba 0x70c1d480070e56 0x6b40e9816107c2) (w 0x74c0b0800710a2 0x6b41f081c30752 0xf84074813c87c3 0x9c40e984790116)))) (q (q (q (w 0x9660d682590e56 0x9542e9884f0b35 0x95435981a508ce 0xefc0c543e1842e) (w 0x5340f183c707fe 0x209a0c5c825035a 0x20da0fcc1f9078e 0x62c0fc81d910a2)) (q (w 0x1cfc412869b016e 0x6940d6825907c2 0x7e622788be8317 0x1ea12cc1510ead) (w 0x1c40b243c78272 0x9fc1fa880e82cb 0x9fc178874e87c3 0x1a6e10b871687eb))) (q (q (w 0x1ade144875f0dc5 0x146a36ec1b70369 0xcec3f846e18f7e 0x113c38c88b08ddb) (w 0x1c5e0ae804e8e1b 0x12a238cc2310f59 0x48c275850b021a 0x12a608e85f28247)) (q (w 0x224a1efc3ed07bd 0x1428b40c5818a 0x145e22386a089d7 0x18ea232c4650ac9) (w 0xa1c1f0456584a2 0x117e22f804287c3 0x5ba124c2490cb5 0xa1c1fa41198232))))) (q (q (q (q (w 0xa1e136875282df 0xe5a136c26d0fe9 0x9fc18843f588c6 0x18ee20583268623) (w 0x1d1a012c1310049 0x103c3bc465b8822 0x107622e841c8d43 0xc1a129c2530715)) (q (w 0x1ae419c426984d2 0xce613d83e0860f 0xc4a1f0c41508bd 0x94436b43138502) (w 0xc4613d831084a3 0x1a20ac34d1035 0x1f0a22ec1ed03ce 0x1bb424a445f82b6))) (q (q (w 0x8bc1158600892b 0x15dc32385708daf 0x79c09983ac8e47 0x8d611a85588e53) (w 0x146c28c88290cc1 0x41a2acc5110a3e 0x1a4c40b472b813e 0x1c4290473f844e)) (q (w 0x17cc21285868e83 0x1d3e46785868e8f 0x1d4e09088a309a5 0x218a3aac89501ed) (w 0x6c41f24757880e 0x28440842ff85fe 0x97612e85aa8ef3 0x16942d587c70995)))) (q (q (q (w 0x1efc2f6477d8b3e 0x159c208858c8eff 0x21ec0bf870a8f27 0x1abe31586ae8f33) (w 0x1eb628586b910e9 0x174a3dbc8550a25 0x64c3d647c78f7e 0x1f2617082da8f5b)) (q (w 0x1f4628d80710ba5 0x1fba049c0b50125 0x1e541b343f387e6 0x2bc28c479586ca) (w 0x29442647db8aea 0x9023f2c773064e 0x1fa60df824d03de 0x1fae2b384270af1))) (q (q (w 0x5540a781530499 0x1fbc22587e48fdf 0x120a3f2c5c3066a 0x1fc614182b706f2) (w 0x1f9618e86130fca 0x1f963f2828f0c09 0xd241ce82b70bc9 0x4b22f2c5c30ebe)) (q (w 0x1dcc311884d05c2 0x15e40d285a90fe2 0x17942e4860b0fca 0x1fbc30984450b86) (w 0xe4120412d866a 0x1104374804d02e6 0xf3c1bc87151046 0x191a2f2c613056e))))))) (q (q (q (q (q (q (w 0x17943b983350e9e 0x4b42138581034a 0x109c311858f0fde 0xa3c2c645e5825a) (w 0xe2348c44b0d22 0xe6309837d0fc6 0x120c41183cf0ebd 0xd7c1b2830f009a)) (q (w 0x1e7c411430f8576 0x120e15b83cf0882 0x172442680a50d21 0xcd43f7875f0ee6) (w 0x109c2f287eb0b02 0xc3c24145e5825a 0x1794311430f86f2 0x16043f78613061e))) (q (q (w 0x4b6259812d084e 0xde438a804d0905 0xadc30983cf1046 0x160421385c2809b) (w 0x1e8c43c88ce861f 0xda4259885b0706 0x6fc0f4843f0c46 0xfdc225844503d6)) (q (w 0xf443f443f78c26 0x184c144838d0672 0xe4187804d0fde 0xcac3b885c88673) (w 0x1f0441182b306ae 0x184c1e8812d02ea 0x213426681da8907 0x12cc20f8482899b)))) (q (q (q (w 0xa8c1db854d049a 0x216c1fb86230672 0xce622586a28547 0xede274888f0afd) (w 0x107e3d185350b51 0x111420f8427076d 0xede31183690072 0x216c1db81f10999)) (q (w 0x1acc259862306d2 0xf440b98441089e 0x5ce30983f7049a 0x216c01c83b705d1) (w 0xc0c22786b30966 0xe3413f8295000a 0x184c1fb824d07a2 0xa563f7830f009a))) (q (q (w 0x7c442683390c45 0xa2c3f585c9052a 0xbf4372832e852b 0x112c14a8291028e) (w 0xc3c026838d025a 0x5cc41182bb0fde 0x184c359815b07a2 0x1fac22783f7049a)) (q (w 0x2e407742958a9a 0xbf422081470472 0x3be198832b06ae 0x12cc15987710c45) (w 0x153414a80ef0b92 0xa8c42d830f025a 0xf440b988230576 0x3be30983f7049a))))) (q (q (q (q (w 0x4b62bf84270b51 0x11141db88530881 0x1acc0968613089e 0x216c22780ef034a) (w 0xfdc12683d10966 0x18f435940ef8c26 0x47a0a3c623089e 0x47e01c87a3084e)) (q (w 0x4b408f814710b5 0x3be07781f303de 0x36a08fc55b0af9 0x1f62096c341034a) (w 0x9020a3c3750746 0x54c1a9869303e2 0xdf41ba814702aa 0x51e07783ed04e6))) (q (q (w 0xf7c33481b70c01 0x93622583aa82e7 0x16942f5888f09ed 0x8241cc824d0c06) (w 0x1aa40f481d90252 0x1c6c1d982ab025a 0xa0407783ed0d56 0x138427285ca849b)) (q (w 0x29426b4295888a 0xa541c483250aea 0x5cc176835706b2 0x112c0a681e903b2) (w 0xeec104414d81de 0x4b40a686a903c6 0x93419a83510692 0xa04077836907a2)))) (q (q (q (w 0xdf407787d3028e 0x7bc1be8240829b 0x10e40fe80ef0d52 0xd24386812c82e7) (w 0x4240be81248483 0x90412d84ca824b 0x5cc11f8239024a 0x11141a882a7055a)) (q (w 0x51c1408369089e 0x4a2092c14d042e 0xda42d3859f0706 0x5ce227844504b6) (w 0x5cc084817d0245 0x1aac15782a9042e 0x1c6c3548239047e 0x10e40fe83ed024a))) (q (q (w 0x53407781470502 0x137c21284c88247 0x51e0e885a6824b 0x6cc09683490c2d) (w 0x1e820a6c0ef0516 0xdcc2c141738576 0x171c212858082fb 0x8fe0f8812483a3)) (q (w 0x7c409281170fe5 0x90412585ac8483 0x109443f83830e8e 0x48c0be83690e8e) (w 0x6cc30b812c8483 0x8fc2bf424b8516 0x160a11fc11d022e 0x1d1c3f9823f0706)))))) (q (q (q (q (q (w 0x48c120887f06d2 0x53c0a988ac8247 0xe240be423f82aa 0xbb4096844b0cda) (w 0xcd409182b706be 0x8fc0e88773069a 0x1fcc08b81f88483 0x49422787470d66)) (q (w 0x21fa0fcc24102fa 0x20ec251424185c2 0x48c07781f9025a 0xf920fcc23f03a2) (w 0xd8c3ac80870286 0xbec3a882bb065e 0x9043a3424d8946 0x5340be82b305ae))) (q (q (w 0xf141f7814d8512 0xadc07781d1047e 0x5f417b814c82fb 0xadc07781d1047e) (w 0x112c36c835e829b 0x4b43a3833d029a 0x48c0e881f9049a 0x7e4125812501de)) (q (w 0x114c401417d81de 0x79408f844f0fe6 0x934096844f0d66 0x3440be81d103f2) (w 0x3bc091814d06ca 0xd7c0d08748823f 0x78c10483c10896 0x1d7c0968773066a)))) (q (q (q (w 0x9cc38583cf0e36 0x48c34080ef07da 0x6fc354414d823e 0x1e6443d8681029a) (w 0x3be0778123023e 0xc8c28187d50fb5 0x47e1918829064a 0x4b2091c3b50839)) (q (w 0x53619a833b1036 0x33a078c09501e1 0xfb438d417d8382 0x69411d8700837f) (w 0x7460df86a88383 0xeb20fcc0050ca9 0x8fe10882130352 0x1f2120c8b50ae1))) (q (q (w 0x73400d8069053a 0xfac08080c9018e 0x119c1cb83930582 0x14ac2cb85a10d72) (w 0x1acc05080c50686 0x15a42d584cb0d72 0x1a619d87448037 0x84a03ec73b0ea1)) (q (w 0xd8c3b587d9073e 0xbcc14340c585f6 0xe42063c27f068a 0x1d7c15b84a306d2) (w 0x16ec2fa8447066a 0x191420885d105c2 0x36c206812b0ca2 0xe0a064c1c70826))))) (q (q (q (q (w 0x5cc23e80b504be 0xda413e86ab06fe 0x206c126828704da 0x19142e880c90e26) (w 0x36c17d85bb0ca2 0x103409581c70826 0x194406384110bd6 0x4ac0e3841301b6)) (q (w 0x1f0c2f840c7881a 0x362064c57109a6 0x7ec082810100c2 0x694278857880c3) (w 0x121410f41c78d72 0x71c09581ca83f7 0x6942bc84db0142 0x14740ce808d03f6))) (q (q (w 0x87a046c1a50dba 0x225a095c1371166 0x4ac25c410d821a 0x72e2b081c7021a) (w 0x8940f387290f75 0x6942fe81cb09f6 0x15e412886048397 0x59c25c8063034a)) (q (w 0x3442b0812b042a 0x23628e808d0396 0x6942bc81c70cc5 0x1e8c046851d09b6) (w 0x147403885d4811b 0x1d9a046c561011a 0xa6c347412b81ca 0xe0c3c7830b057e)))) (q (q (q (w 0x1c417086470942 0x2ac08180d90c16 0x147403887a3020a 0x71c2fd85c10a82) (w 0x2342c881a50af2 0x2362ea85ef0ac2 0x158430581930f99 0x2342d487a308ce)) (q (w 0x1dd41b3408d8a3a 0xc7c16d40ab8e62 0x23206cc64705c2 0x49443141c78dee) (w 0x7ee104808c8397 0x72a104c8b909a5 0x2320e5c4df08b2 0x6643cd421f8ef6))) (q (q (w 0x98c21f81c38386 0x92e084837d0476 0x70e08481c304c5 0x134c10484cb0982) (w 0xc642a787de84a3 0x7bc3d983f905e6 0x94411b82330986 0x132c260824b034a)) (q (w 0x130a128c4d30412 0x8dc1cf823303de 0x132c26082510386 0xf520e1c4d30412) (w 0x1be41f180890352 0x9460d284d505f6 0x176c263875709b9 0x137c22c862f04a2)))))))))) (q (q (q (q (q (w 0x9461bd81a509a6 0x101c26f862f08ed 0x92c2ed81a5098e 0x9ce26982090996) (w 0x9cc17d87ed0395 0x131c26e840704a2 0x130412581a50c5e 0x82426581c309a6)) (q (w 0x70e10484cb03d2 0x4240f7879b04c5 0x13040d281c30e02 0x134c10484cb0212) (w 0x101c31788628387 0x8dc26181ef09ba 0x4940d284c70466 0x137c22c81c3044a))) (q (q (w 0x82426584c10496 0x134c090811309a6 0x147c3a285128387 0x15dc23185708397) (w 0x6940b582588413 0x94624a82408497 0x147c25d811b0be1 0x9fe1ed857084e7)) (q (w 0x18cc18642818c82 0x94413982810a26 0x1ab421e819d07ce 0x3441b4820f0c9e) (w 0x19e41d681f102f6 0x36c131823f1166 0x92c0a882270d26 0x94406d417b834a)))) (q (q (q (w 0x7c4327817b0212 0x12442b8420f834a 0x34434f819d0dda 0x7c432780db041e) (w 0x1344120420f834a 0xda4356870701a2 0x83c1f386f302ea 0x5ec08481a501b6)) (q (w 0x2bc3c0417583e2 0x5d42bd851f0976 0x18bc35980db03e2 0x5ec09b8109034a) (w 0x7dc1f682c882eb 0x92c0ba814b02a2 0x7bc39f414b834a 0x172a0a8c14b03d2))) (q (q (w 0x155c2f584b11032 0xefc39b41758cce 0x69437986eb0f7a 0x147c22f851882f7) (w 0x1c3a0fbc4c10a0e 0x69438081fd077e 0x133a0fec151044e 0x83e2b685d70b8a)) (q (w 0x6840fe81090209 0x36c0a886b303ee 0x1ebc06441fd834a 0x7f4038820e8193) (w 0x36c0a886b303ee 0x2942bb4151834a 0x9540a840a589b2 0x36a0a5c14b092e))))) (q (q (q (w 0xf940464151870e 0x7f61eb86bc83ef 0x83e2c784630b0d 0x89e4488463107d) (w 0x9062f584630c05 0x232113c1e9044d 0x7bc113424b8cd2 0x5ac3c3422788ce)) (q (w 0x94616483ed034a 0x2341288841041d 0xf7411382c907da 0x694104824102b6) (w 0x112435986ad08ce 0x15b430f87d68413 0x824431420f834a 0x7e60fc808c844f))) (w 0x1f12120c209095d 0x82443c4251832e 0x4e7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,2312449737063961360003637638086690),(13,614076294640189573401684738079),(18,534852967607865303783185719431),(20,118761685377159),(21,118211594215559),(22,1094484123408851079),(24,1121529912039489715),(28,133053390495867),(33,1116993321895460961),(35,6494024117452704669832),(36,972895731307823254),(38,133054665801851),(39,12886179873),(40,7084207325725359611937),(42,58337054090517623562469515),(48,963137300016918435932225585169),(50,3579024168757156331537),(52,544988887064903712),(62,76171477315281166639186055),(64,139104932790485),(69,133603213631635),(70,1982578),(71,133605830647955),(73,64987511238522682488291475),(75,64383048328715367900954771),(78,534854175943384603354314457224),(82,819738702582046743),(85,63471557364638282770800654),(94,968374535333167216),(97,12885540897),(98,614091710067986900375898898578),(99,974903),(100,74960116115549764865998895),(108,34155733464320174276665358),(109,14362787926),(117,102265051635847),(118,67624327577632),(119,16711630971),(120,56826413324833400894414988),(128,279240771163602966),(129,279240771163602958),(130,279240771163570190),(131,279240221072211982),(133,14362001441),(134,2287607951366847414289),(137,10201727009),(140,553978491448844305),(143,819720009273761874),(144,85772108308513),(145,545000433682014296),(146,1135009370880303128),(148,9335174016364390080590),(149,106115422896285),(150,14362820694),(151,7121235940555579719776),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,122105197422654854925770786),(163,105559626489920),(164,873797843311214726),(165,139102583791803),(166,8965955363578688839769),(168,7896026175310087708686),(171,1026919682631073959),(174,139102315061402),(175,102814740168816),(178,3793251339715486237786613404139551),(183,1139528917520498842),(184,1026919682966642856),(185,133605092466827),(186,9664462935),(189,1139543761397227707),(190,7969808679346279465096),(192,562985691509047338),(193,1139540460647653546),(197,133603213631566),(198,70376462540859),(199,102816485294234),(200,76473561164703736450670763),(202,968389930576674995),(205,12886352044),(207,950361788171845811),(208,117659959230487),(210,1581239),(217,1135009368933851207),(218,1089971177462849682),(222,133605831139509),(223,1139547611231617193),(224,76473708544979550105477272),(225,118207700803608),(226,134706416558269),(227,118211057238130),(228,76472970648196653763477643),(229,1116941091468476446),(232,76473745663674070930456748),(234,9150548929847785488473),(237,133053390217246),(238,963853890657984601),(239,2398355969803246813198),(250,1089987120515678387),(251,124258908258418),(252,118207567519858),(253,1139547610090487922),(254,9335169523759611019379),(255,211686776753012750),(258,105557411618831),(260,129),(262,107214934532267),(263,7121253957695216934927),(271,124259243802738),(272,73147133372170714242826386),(275,8188248126),(282,1139544311153041589),(286,7195094960148791214113),(287,73450656126184428645122202),(288,67077927297079),(290,3210012709596625575950),(291,98967590600734),(292,508942495175229478),(293,1139547609016713330),(294,1094495670227361986),(295,265729972281516054),(296,869292046471782415),(297,2914833287466285522966),(298,63),(300,9335142475223409205418),(302,136352327729185),(303,10201382945),(304,7121240444704224657556),(308,2028471242300489109506482273075206),(309,23757471843),(310,128107601912018),(313,7919788091),(314,7564079388915934544008),(319,819707914578444319),(322,837768498281513018),(326,4353868498393367126038),(329,118211594076294),(336,477899263172476094639711199263),(346,181424519471114),(353,133054934393002),(354,14094540954),(355,76473745663674070997852354),(358,117657945636953),(361,66800826302568819349110920),(363,43985767317574),(364,43985767317518),(365,43985767284750),(366,43435675926542),(369,9664471121),(370,4169428079254035619857),(371,117269494288329120636485649),(373,74958123619489625705545745),(375,1522279351851835410),(383,1094498968694907027),(385,1089988771796639890),(387,105557411495958),(392,14832820437),(393,118210990121095),(395,12885901430),(402,531473140380483606),(403,531473140380385302),(404,531472590289027094),(415,136353804386393),(423,819754099772031039),(426,61579161247777),(437,122408351372412926619615298),(438,123314123386407213708361757),(439,869297543829495962),(440,3837386685927263756335),(442,1139536064882999490),(443,7859033637662647066764),(448,4353679326865904680982),(449,508960090381475872),(450,105559962165281),(451,463918595744325646),(452,4353895520541424107599),(453,2914864812663677116438),(454,76473745632148872733720770),(457,576514084792107040),(458,576514084792041504),(459,576514084523606048),(461,9335169510015715664027),(462,1982691),(463,136355885326525),(464,995357646566055968),(466,381324222079993291746180333590),(467,138554371571901),(470,8412584595705812050080),(471,14362271856),(472,7342335622723857211439),(476,128107534418070),(483,515041091276016255618669183112),(485,76473708738656327737770163),(489,1089983823323029677),(495,1139547611231699154),(496,100614307520609),(500,76171477310752275358351477),(504,563016481593065532),(505,1139544311152943261),(506,508960090113048608),(509,1117027414004367540),(510,1135041812513849524),(511,9298276039463032750258),(514,9150688575523980214422),(522,1121529912307687559),(523,544999334170386520),(532,1837536825943408698),(537,1121496924610199630),(538,576496490391003165),(539,124258572648602),(550,4538408002222931247184),(552,6973414248747798872089),(553,1135009368933523471),(554,68727597850686),(555,12214788183),(557,4612194960923368480800),(558,1026926829456531591),(560,544971293200973856),(562,508942496047685664),(564,70377133752379),(565,1135019269840666778),(566,1783493630414962746),(567,14942159955973048975366),(568,15089733908562725388294),(569,1139516821147631786),(570,80273610948638),(572,1094477526070411414),(573,133605428256915),(574,80273610948710),(575,12886147105),(578,106115422855322),(579,65289410557456870878118033),(580,80273610948720),(583,702641815480746012),(585,1116972981198831736),(588,391843406298734618),(589,15369502753),(590,136355683680375),(593,133605428486346),(595,837748699420827695),(596,1134975280180633631),(597,914274159763382286),(598,79171347398689),(602,819734300173066256),(607,9298275989428407902297),(610,8966144558747664728211),(625,950316152130297935),(626,7453178230496528367648),(629,14429905043),(630,1026919683100868776),(632,516151),(634,810742502202245148),(642,563003285641371677),(651,136352394829920),(657,118761685434439),(658,819735405792378934),(660,837749804301860922),(662,864771402066083904),(663,76471679376098848704438396),(665,80273610948686),(668,80273610948704),(669,133605092352135),(671,100059182391311),(673,133603213631627),(674,106114483200145),(675,1135006073687965820),(677,118761685704851),(679,133605428011155),(680,120960708993171),(681,8153969840669130481689),(682,614074480144515895448176435258),(684,136353803452446),(686,9298262528113656627335),(687,4464621025927757422624),(689,515044717463179285298995609736),(690,463901001410535466),(695,139101778436253),(706,1117010367815032890),(721,116561924391024),(729,133603750527158),(732,12507189738243388162054),(749,1135040157205880856),(751,1135012667535532079),(753,3800470679781707800623),(755,1135024762164027481),(768,124806650757288),(776,2914878323462559227926),(777,138554706968699),(780,79172421287985),(781,508960089509019718),(782,1026942225639678146),(784,76169041809058652980764698),(785,133053390217312),(786,16643973198),(787,9150404786069051277374),(788,1117012018828288152),(789,8412692696941886718105),(790,8929066404872709161106),(791,1491007),(792,576527828351696951),(794,68727396507707),(795,106115422830749),(796,1026940026280878283),(797,517962341498273814),(799,864776897878794299),(801,133605831155925),(802,12214788208),(803,508960090113040416),(804,8412683683694915035271),(805,14362288247),(806,16644751479),(808,16644489335),(809,12886081569),(811,8965991420966902775942),(812,136351925067834),(813,463901001544753174),(814,118211527385238),(815,36574359983907315428810799),(816,544997684231585830),(818,56080395001871),(819,1179729),(821,4169256920475211390990),(822,138550948356198),(823,9298028294199628144764),(824,73449143448125039587704966),(825,851266649557827614),(826,247715023680618510),(827,1134987379708313724),(829,139103052218396),(830,13087752348),(831,1802435),(833,136351656632398),(834,9335079437474352136386),(835,1117010367546597430),(836,563016481458937915),(837,100059920646177),(838,1094478076094660755),(842,136353804115998),(843,136347428249630),(844,136351656632350),(845,103912103747616),(846,16309330098),(847,1139516821147631770),(848,463919145969901590),(850,14430003350),(851,9150269678078552408096),(855,4624921765511848427887129443590280),(856,1139547061408456877),(857,507950),(858,9297969755651815989363),(859,616563056268892237742038507655),(860,1572927),(861,1026942224498704541),(863,7563885732483294199948),(864,1135024762096869462),(865,3800385093794521276447),(866,16242098295),(867,102265051201563),(868,139103389196475),(869,864790096045736000),(870,7969930299079226892424),(871,12550840474),(872,770149624295243790),(873,5312873983303705903118),(874,6510223390),(875,1139535512979595432),(877,102265051283483),(879,118211057508499),(880,35737282281502),(881,972895730502393991),(883,120960373448851),(887,247715023881977881),(888,1597594),(890,102262836715632),(892,8412710711340798935190),(893,136352328163480),(894,1117012018358452376),(895,100617260548230),(897,1094477526070509718),(898,1094477526070542490),(899,869297544030929050),(900,111063292403859),(904,73450582312183234219262006),(905,133605160050838),(906,16980222106),(907,1139526167331815457),(908,139100771729565),(910,118211594494102),(911,968389930844643440),(912,8154384215269987958920),(913,819703515995095072),(914,47832447107103),(915,851278746333962378),(917,680077630673993742),(918,4464548950739855573017),(919,85769423691809),(921,1022428728394137754),(922,3210012722241076453390),(924,2914864812663677116442),(926,1094477526070411403),(927,9334921798841533825192),(928,1134975281120272399),(929,106114416058422),(931,138550948356192),(933,139102986281117),(934,10470162465),(936,118761685926023),(937,85772107784223),(938,5111711971772808855189187672096916),(940,873796744135131270),(941,9335119975917305544858),(942,65289410570967669760229511),(943,9187505488733838868674),(944,950324398400258070),(945,14765670605),(946,4464580493531110973495),(947,869297544366366874),(948,76473745663678469782438082),(950,4353895519991332724758),(951,14094393483),(953,9187505488733100589209),(955,16644980855),(956,2914833287466285522969),(958,136352327991360),(959,52780920594464),(961,8966135551548611543186),(962,138554371711148),(964,128107534688406),(965,66496823744058005491163275),(966,508942495175229454),(967,360331405596942367),(968,698105774689484831),(969,102266796171322),(970,1089988771125084306),(971,698092029250625558),(974,508960088569274399),(978,310374242490502703344517289643383903584392),(979,14765482123),(980,2914864812663609966614),(981,1139516821147566234),(982,7084058666799642968094),(983,100062000963623),(984,1139540462862344349),(986,139102986395821),(987,6442835983),(988,139104462938299),(989,8929070911221921120426),(991,62126769430560),(994,9664061455),(995,42885315944480),(996,508960089508986894),(997,995407130697097386),(998,576496489652813855),(999,1134992876326101023),(1000,7516577807),(1001,1139547611231781052),(1004,134156727894231),(1005,100062403944471),(1006,4353868498392762753046),(1007,7969961829223346929810),(1008,120959836332171),(1009,14765236363),(1011,139100771664029),(1013,1089973376619864118),(1017,138550948356126),(1019,869298643206905886),(1020,136902151077918),(1021,100062068351030),(1022,846779545893945483),(1023,1026919682631098536),(1024,391843406298734606),(1026,1135043453861634153),(1028,1116991675178483832),(1030,576496490458120222),(1032,355810211233259542),(1034,995414279334748358),(1037,133605160050823),(1038,123615100178952994481725446),(1039,120959836577949),(1040,7121253957703136583710),(1041,133056746307754),(1044,5839052830),(1045,111612981035162),(1047,1139513522210095258),(1048,133605092581515),(1049,15369650290),(1050,7986897008),(1051,98967590600782),(1052,100060793004071),(1054,355825057190502431),(1055,98967590600800),(1057,837753101829955608),(1058,98967590600806),(1059,1094500068206264470),(1060,133605092892873),(1061,355825057190371342),(1067,680086977596620831),(1070,58035154348193384763744270),(1071,7084369427269700411424),(1074,138555110088899),(1075,869298093786661009),(1076,9297807599673260302383),(1078,76472675437228434505547921),(1079,355818457570467866),(1081,7158178974346951868550),(1083,102814740168782),(1085,1139547611231649980),(1087,138550948356208),(1088,1121521663084945561),(1089,76472675473257231524511897),(1090,62870046285209169762017416),(1091,12214788126),(1092,4464634545523806445655),(1093,14362787959),(1094,138546720432240),(1096,98967590600816),(1100,864793391291850816),(1101,12214788211),(1102,6862891410292029530143),(1103,36574359938868021761269782),(1104,102258474082319),(1106,869298093987930257),(1108,138548935098401),(1109,136353804058713),(1111,1116994970424639603),(1113,869297544030847121),(1117,1139516820207960209),(1119,26297051441430848226975769),(1124,810742502202146832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c0f781e9106d 0x1a62140c251034a 0xa0403881a503d2 0x9440f788c8850f) (w 0xa04038869700ce 0xa1c4108287041e 0x19e128828100e2 0x83e28680710b61)) (q (w 0x133c05088390399 0x9460d2862f0a1e 0x130436a83430395 0x14fc12880710a3e) (w 0x42409b87b7034a 0x19e3e281e900ce 0x2320e5c2fb0119 0xf8c04641a98352))) (q (q (w 0xa061eb83fa84a3 0x232143c3d707f9 0xf5c0da42958cae 0xa6e1048396836b) (w 0x23214ec2090725 0x82420d42a387da 0xaa61048418854f 0x232155c3d70605)) (q (w 0x8241ca42af8602 0xb261048430857f 0x2320d6c1ad0119 0x6bc04641b18362) (w 0x96e104825a835f 0x232174c3d70739 0x1c0c04642f38e7a 0xbee104863085ef)))) (q (q (q (w 0x1ee2163c2c70119 0x8240c6430187ae 0xc0e321808c831b 0x232185c54f0119) (w 0x6f4046430d8f06 0x8861eb8220837b 0x712187c7110119 0x1a3404641c587ae)) (q (w 0xc8e1eb86b0863f 0x232195c3ff0119 0x1f6404643399036 0xd061eb83e8867b) (w 0x2321a2c7d30119 0xf5c2ae435390ca 0xe46418808c86e7 0x2321c9c7690119))) (q (q (w 0x211c04643959092 0xe761eb8822872f 0x11a21d5c87b0119 0x11ec04643b38412) (w 0xeee104880c876f 0x1a9a175c20905d5 0xf5c3dd43d58412 0xf761eb86c487b7)) (q (w 0x10121f1c3d70eed 0xf5c30943e587ae 0xfae1eb862287d3 0x1392021c2090085) (w 0xf5c0ed43ed8412 0xfbe262808c83b7 0x2321e9c3d707a5 0xf5c24e408f811e))))) (q (q (q (q (w 0xfe6251808c87ef 0x2321fdc5b30119 0x8243e640318062 0xffe382808c87fb) (w 0x10d21efc3df0119 0x8241d244058412 0x62e0c5808c874b 0x232203c6710119)) (q (w 0xf5c161441988f2 0x106e1eb862c8587 0x176a20ac4150119 0x22c046441d87ae) (w 0x107e34e808c8117 0x962016c02d0119 0xf5c3ca425987ae 0x1361eb804c8863))) (q (q (w 0x2320e8c1d10119 0x8d4046424d849a 0xfce1f9808c846b 0x1faa11fc23f0119) (w 0x824313443587ae 0x6fe0df808c8413 0x23201cc3d70071 0x5cc046414d829a)) (q (w 0xbfe17f808c82e7 0x23221fc5430119 0xf5c0fa44458e26 0x1f603e808c83eb) (w 0x232062c0c50119 0xf5c0bd408d8a76 0xf5e31f858e82f7 0x89a223c1310d7d)))) (q (q (q (w 0x12fc2f94449881e 0xb261f382c888b3 0xafa1f3c40d044d 0xda414e445f85be) (w 0x119e19a829c88c7 0x1bf2234c29d0ae1 0x119c2b8427d84fa 0x12942a2874288cf)) (q (w 0x46c2b484e7098e 0x15c43458111022e 0x5dc12144778a0e 0x90e15b881e82ef) (w 0x8fe09a8225047d 0x175a23cc0ef044d 0xe142f542a98552 0x24007823c870b))) (q (q (w 0x11ee00986ae847b 0x120e0f381ed0019 0x123e29c8111091d 0x5629c811b0029) (w 0x89a248c0b90a71 0xdf43a9449589e2 0x12760908512892f 0x14ba24bc49706fa)) (q (w 0x9042c344a18856 0x69423b811107d6 0x902251c1090942 0x128c27484a5884e) (w 0x42425081a508ee 0x12840ed84948947 0x69423b840d0946 0x42424b874d009e)))))) (q (q (q (q (q (w 0x128623b8462892b 0xb8400c83090711 0x23c04483968033 0x1492047c30d043e) (w 0xb143af83390ede 0x87c0d881cb0ad6 0xce2184c573011e 0x11dc074830f08ce)) (q (w 0xc361b48573011e 0x15c419c83350941 0x14941c880c48713 0x87c0d883090712) (w 0x3161868573011e 0xcd410fc7230ad9 0xd8c074830f0672 0x15cc23b808f018a))) (q (q (w 0x20442a440c58396 0x141c23b809f0ada 0x152429f884a8613 0xc24199828b0ada) (w 0x72c1fc82b30a0e 0xcd423b84688613 0x139a184c30906d2 0x5cc2b38507049e)) (q (w 0x71c04385250ede 0xce4222809f078a 0x11dc0e580c50612 0x1c43e48570818b) (w 0x15b42bb8549051e 0xc2606280db0aea 0x3dc0dd80850369 0x11dc10f40858422)))) (q (q (q (w 0x6941a741bb8d0e 0xc362058316843f 0x55420f819f1065 0xc3e19e85dc833f) (w 0x5540a787bf0d95 0x1acc24d85f902a6 0x9cc0cf433d8d72 0xcf40d2873f0b16)) (q (w 0xd3e0a7815502a6 0x1cfc1a7840d033d 0x15cc0a9814f02aa 0x11320cfc33d034a) (w 0x21141708417085a 0x6542ff81d50b9e 0x1ad420f88330062 0x67c2a3833d034a))) (q (q (w 0x89c0aa8153029e 0x87c19e40318bf2 0x53e0aa8153029e 0xe8c2068413061d) (w 0xcf40d285730752 0x54c0a7803082a7 0x89413140318bd2 0x1460288538829f)) (q (w 0x18520a9c1310f15 0x5423a41558bce 0x67e1dd850a832b 0x120a0eac6610b25) (w 0xc060813300aa 0x61a02ac031034a 0x152099c2db1072 0x69400180c10196))))) (q (q (q (q (w 0xe4113400381c6 0x306018828880ab 0x18aa065c0310c71 0xc41ba421f8062) (w 0xc3e01886488513 0x32008c0310021 0xc4003400d8062 0xcf6018838c800f)) (q (w 0xb1a1a7c0310ebd 0xc430e42c78062 0xe2601886ba86eb 0x13b21c6c0310ee5) (w 0xc434243a38062 0xeee01886f88753 0xe5a1c9c0310725 0xc43ff43978062))) (q (q (w 0x72601881c8878b 0x22021f7c03107dd 0xc43d244178062 0xeb601883ac883f) (w 0x55a0b8c03102e1 0xc422e41578062 0x113601886b6885b 0x8fa0e8c03103a1)) (q (w 0xc423d423f8062 0x119e018848288bb 0x822018c031011d 0x23e0d2857109e2) (w 0xc1404185b905dd 0x1b414786a10652 0x20e08281010082 0x16d2104c39f04a1)))) (q (q (q (w 0x16f413382650c36 0x78c00342658b5e 0x3a40b6841a84cf 0x14842a9841c85df) (w 0x45c2f943058be6 0x107403881ff073f 0x108c33b80b90a42 0x2d41824469813e)) (q (w 0x22342ec84690aa2 0x108c22783e90d66 0x11a619a832e860b 0xa4406086d1086d) (w 0x171c29080710662 0x56c23482f1066a 0x182422782e90d66 0x19dc2ec84230afa))) (q (q (w 0x108c182846905fa 0x12f4019809c860b 0x40c08684df0212 0x113c14184ff0dde) (w 0x302086c423066a 0xcbc19882f10522 0x1c419a85c7021a 0x113c35984230bb2)) (q (w 0x148407380e501a2 0x1c4395842307d2 0x39c33b85210bb2 0x113c359830501a2) (w 0x436211857d07d2 0xbba141c0e90835 0x4361f4810d0016 0x10dc10983a70799))))))) (q (q (q (q (q (q (w 0x1162177c16d0576 0xf4c003826703c2 0xbc406086cf056e 0xbbc33b86e30ea2) (w 0xfa417484230b8e 0xbbe19a810d0a96 0x13fc290810f10dd 0x176417780d101ca)) (q (w 0x113c08681a50b5a 0xd8a086c42307d2 0x2232177c2f10622 0x108c0d285ad0f7e) (w 0x108c0d285ad0952 0x113c35984230a42 0xe9e08a8778860b 0x2240fa83bb0aa1))) (q (q (w 0xfa410a818f0836 0x10720c7c2b7060a 0x1acc10f88a90ef2 0x15f42e3844f0ea2) (w 0x3942ec82b7060a 0xaec073867706ba 0x63c21183e90a42 0x1b7c1828282831f)) (q (w 0x16b2141c3e9031e 0x108c227822103be 0x1ea20efc41d07d2 0x148403881df01a2) (w 0xcc42ec809f0d66 0xbc406082910626 0x113c14186770ea2 0x1b7c21183050b8e)))) (q (q (q (w 0x14820efc3e9031e 0x34407284ff0dde 0x107420d83e90846 0x15f42e381df043e) (w 0x63c36f8423060a 0x22a432341df87d2 0x223412185d90be6 0xe74211810d05a2)) (q (w 0x4360ef83e9031e 0x18220c7c1170539 0x1acc182857d02b6 0x17620efc423089e) (w 0x59c0ef81890e82 0x434211844f0d66 0x77e1ab83ba821b 0x109c22788a10d65))) (q (q (w 0xa4403884748443 0xd3c19e83310252 0x15440c1843b07ca 0x1acc1e483bd02f6) (w 0x884086844f03be 0x1cfa094c2b704de 0x1dc09c819900ce 0x17402f87c50ac6)) (q (w 0x1de332883880cf 0xc3c31481390ac5 0x30417883a88307 0xd3c191806683bf) (w 0xc4c14880370562 0x1f14004865d0f12 0x1acc004830103be 0x884094856f089e))))) (q (q (q (q (w 0x1c42994037821a 0x1b7c359803708ea 0xde22782210252 0xfac094c343031d) (w 0xd8c284884306d2 0x14a417e8087016a 0x63e21380ef115e 0x21dc3ac882b0dbd)) (q (w 0x77e038820f0a66 0x39c36f80891055 0x63c35981df08ea 0x19a0c7c037089e) (w 0xda424a87b708be 0x5ac1e4856f06ca 0x2e400f80050836 0x63c05f844f0d66))) (q (q (w 0x77e0868301006e 0xd6403383750fbd 0xefc105844100cf 0x2fc004800502d6) (w 0x63c35980b9003e 0x434180844f006e 0x19a105c1df01ca 0x66c039406781ca)) (q (w 0x1743e2805f0272 0x82c12c806702f6 0x43418081df01ca 0x7c05f8009000a) (w 0x63c22786b30172 0xadc1ce401f806e 0x20743774067879e 0xdb4094413984ca)))) (q (q (q (w 0xa5c09c858704ca 0x13a40b787150182 0x3ac21a85091086 0x22bc29385890072) (w 0x2fc05c801f01de 0xdc0c78009002e 0xe7200fc10d084e 0x3a43d380378eb6)) (q (w 0x7c15d822102da 0xb842d1401f821a 0x9e428685330156 0x2413b827104f6) (w 0x25e17a80968253 0x148209cc0130479 0x72c199417b873e 0x77e0ec8266831f))) (q (q (w 0x89a105c2550891 0xb341f6422184aa 0xe7211ec5ed063a 0x1ed40b583d106b6) (w 0x9660f181d9000e 0xbca0c8c3c30321 0x1b6c08042678f2e 0x169c28d811502e6)) (q (w 0x2f404f826704aa 0x6942d3851b022a 0x2ee12a80bb09b2 0xaec3d3816d006d) (w 0xde44686f501d2 0xaa05dc0bd0176 0x6b417b86ff0396 0x114422140bd8176)))))) (q (q (q (q (q (w 0xc0c18c84d90782 0x17b415b80c1043e 0x111438e82890752 0x3bc43f871f0c1a) (w 0x6942d385bf017a 0x146a05ec2550176 0xccc1d4828b0956 0x4562e985bf0e3a)) (q (w 0x1f9c171805d078d 0x17b40c8819b05b2 0xc4c1f286fb055a 0x304226865d0dc6) (w 0x174c0d282b3056e 0x21cc00f888d0176 0x1bd40d180370b7e 0x9641cd405d817a))) (q (q (w 0x1742b783650e4e 0xbc401b85bf10e6 0x223437a801f022a 0xf5202ec0bd0176) (w 0x1cbc37183130692 0xda41be82890bda 0x1740d285a70b7e 0xdc2df8873111a)) (q (w 0x60a02ec0bd0dea 0x12dc0b38067089a 0xcc428d81190312 0xac017802705e2) (w 0x6942d385bf0042 0x1c643598037003e 0x1740e98159111a 0x95405d80bd0dea)))) (q (q (q (w 0x84275813c8043 0x2f401b805d03a6 0x1782010c5bf0176 0x10142d340278932) (w 0x39c2c7851b034a 0x902017c0df09f2 0x15dc073858f0dea 0x21c0fc4037805e)) (q (w 0x15dc28d80d1004e 0x17b2013c037005e 0xbe27c851b0222 0xfba013c0df004e) (w 0x9c1d78645106a 0x17612a825a806f 0x95428d838b0d65 0x146c08b85ec810f))) (q (q (w 0x13642e980870177 0x9c1cb809f016a 0x2940ee83a4810f 0x21c2f08027006e) (w 0x99403082e6814b 0x58c0bc889080c3 0xfc03c807503d6 0xe2403084b70262)) (q (w 0xb7c19b805f0db6 0xafc14e81050202 0x163c1b485f70a7a 0x2bc12a851b0026) (w 0xd8c2f680a50a36 0x21c2f082af004e 0x7c42d3405f8aee 0x2ec26c85ed023a))))) (q (q (q (q (w 0x224202fc05f0a36 0x1860f381ed0a8a 0x146c05780bb0749 0x12dc08d82ea814b) (w 0xdc05284d900c2 0xabc013836306d2 0x22ac2f685e10a36 0xbc1274061810e)) (q (w 0x2bc2c7806109f2 0x18604385e10a36 0xf5c10d815d0c1d 0x1842d3811d08c2) (w 0xabc013851b0bda 0x18612a860d0b1e 0x169c128821b0591 0x183c15781a5035e))) (q (q (w 0x15dc02f8060810f 0x163c43f808680bf 0x17b4455829c80c3 0xd8c1b480610496) (w 0x17c0d7802707de 0x4742f64061855e 0x169c03080878a36 0x7da02fc05f034a)) (q (w 0x4c00282950e66 0x9c157836700be 0xdc113405f8016 0x18612a805f0dea) (w 0xeea052c0370441 0x1b9c00280130eb2 0x9c048800b058a 0x1f4439a40bd80c2)))) (q (q (q (w 0x1acc08ac2550a36 0x49c2f081ab0aee 0x95427c85a70bda 0x4c634d83da8233) (w 0x4c410383c30879 0x169c2f6812706ce 0x52c446815d09f2 0x69c05e80a5111a)) (q (w 0x9c04880610356 0x20ac1b340bd80be 0x1182093c0bd004e 0x7cc11e413184aa) (w 0x85c1ab81310c1a 0xd941e1843a827b 0x9c17e85e1027a 0x844417816b1122))) (q (q (w 0x52c2d380bd042a 0x2234013812705fa 0x1cbc2d3412780be 0x9c093869f0e32) (w 0x49e02f888d017a 0x46209ec0b50775 0xc6c143814b06fa 0x2f4048805f0dce)) (q (w 0x1d6414940bd834e 0x466002800b0026 0x9c10880bd0122 0x49c0e283628123) (w 0x9c048805f014a 0x7cc45f84d8804f 0xbc12a86b30bc2 0x8ac14088910a36)))))))) (q (q (q (q (q (q (q (w 0x22340938231045e 0xbf404885d300be 0xdc113802705f2 0xbea013c06104aa) (w 0x954080403784aa 0x18605a832e80bf 0x612048c255030d 0x9540c440a584aa)) (q (w 0x40612a8104817b 0x41a081c2550205 0x9540e6410584aa 0x49e12a81ce820f) (w 0x1920b9c25508a9 0x994000406584aa 0x5e6132846e8003 0x1cb20c1c26508e1))) (q (q (w 0x954359418584aa 0x62612a8244830f 0xdaa0c8c2651039 0x954055419b84ca) (w 0x68e12a87388157 0x4ca064c2550191 0x95402a413384aa 0x66132801880ab)) (q (w 0x20e13282550105 0x4a20d5c25507cd 0x95423c412984aa 0x7164088186835f) (w 0x12220e6c0e507fd 0xe4410a41cf804e 0xdfa0eec1cf02be 0xd8c16287ab0622)))) (q (q (q (w 0xc0e5815f0722 0x7760ee81cf0362 0x7740afc15f072d 0x89e16582d283bb) (w 0x12dc09b827507f2 0x16fc10f85ed00ca 0x8c2e98339011a 0x1362032c1cb0666)) (q (w 0x6942bb80650dde 0x27c02f406583ba 0x34427c802f00ca 0xa72017c51b01ca) (w 0xda426c85ed0176 0xe5c1b183350172 0x77401781cb0672 0x72c2318362805f))) (q (q (w 0x19608e8339066a 0x2ee0d680bf03a5 0x141430782b70751 0x1bbc26c8313043e) (w 0x19406880e509f2 0x17b401785a70b7e 0x2ec2bb8339066a 0xae28d81cb0056)) (q (w 0x174c28d80870389 0x169c015815f013e 0xd542d3402b805e 0x2c001402f8bda) (w 0x2e3a9849c8007 0x227a032c413024d 0x115c08f40878806 0x6e1fb801a8177))))) (q (q (q (q (w 0x88208fc6830551 0x102c110415f906a 0x74e2328186835b 0x8820eec3e30441) (w 0xb54193422b9136 0x72c1b1423d8202 0x91617f80308483 0x16b2125c03304e9)) (q (w 0x137c454811d0cde 0x17cc08d84bd022e 0x344081424f8a42 0xa64160826884a3) (w 0x966326822084ab 0x142212dc3dd0441 0x16b2132c57f023a 0x2aa133c521023a))) (q (q (w 0x9a603880ab85c2 0x50c138820d03ed 0x4a429c420d827e 0x3942e3820f092a) (w 0x61c21186f10cfe 0x834204813f0442 0x10c2db412988fa 0x14b40c085c707be)) (q (w 0xfec0fb81a5033a 0x63429482710286 0x4fc0b381290a52 0x108c110412988fa) (w 0x19fc1be867c827f 0x7de20082208303 0x402106c5550b25 0x64c1fe406d80da)))) (q (q (q (w 0x9de05a849084eb 0x5f605c803302f9 0x147a13cc89d0a11 0x21213dc4dd022e) (w 0x125c110803901ca 0x4240b9817b0ce6 0x694090811704ae 0xdf41f981c0810b)) (q (w 0x9ec04281210212 0x69423b81170d2e 0x5ee072823e82e7 0x44c0b982210fe6) (w 0x1a5c13d80850242 0x2160d28477022e 0x41a0b9c7f30441 0x15143fc41c182b6))) (q (q (w 0x45c04281210226 0x151409740858386 0x41e3d781068243 0x48604281090241) (w 0x145c083c1a5020d 0x144c050812103de 0x21426981a508ee 0x41c0c34121830e)) (q (w 0x20fc05081e90a2e 0x4840cc81970a26 0x21426981a508ee 0x7b4042c1130016) (w 0x8cc11b8546820f 0x4be45280848243 0x7c44048341054d 0x20fc018838f081a)))))) (q (q (q (q (q (w 0x8ec11982370c02 0x2140d28477025e 0xfc4404412f820e 0x484300803103e2) (w 0x85c11d8233046e 0x4bc08381a5010a 0x4240a78085114a 0x79c1d1812a8243)) (q (w 0x2140908197020e 0x11dc2528030825f 0x79c3008285034a 0x65c0838085025e) (w 0x44441f41078242 0x1462090c4f5048e 0x424433412f8d12 0x41c04281ed0242))) (q (q (w 0x9e4097851a829f 0x147c45d88b31152 0x4240f681f10242 0x4be0838513010a) (w 0x8e40f88747011d 0x482047c085029e 0x214047819783da 0x31c31a408f820e)) (q (w 0x44427c81a508ee 0x65c13c82391152 0x53c0838085011e 0x88c0cb408f825e) (w 0x53c0838085011e 0x212047c08503ce 0x54286410783ce 0x56004800f0026)))) (q (q (q (w 0x21405a80030329 0x1fda001c08f0e9a 0x1d3411b81ed0542 0x38c06f8194825f) (w 0x4bc042414f8e9a 0x3020cbc107011e 0x33c01d80230092 0x2e4216805b043e)) (q (w 0x65c07b80fb029e 0x543a680850212 0x2e43ae4023811e 0x984233403b8696) (w 0xcb417e8263032a 0x53c067812f054a 0xe241a5803b0006 0x543a680850212))) (q (q (w 0x560118107011e 0xe04280b90005 0x199c3e282db0959 0x33400183310516) (w 0x23c0428015030e 0x186403181328047 0x12c428981a5030e 0x8c198828b0bda)) (q (w 0x21400a80cd011e 0x23c33340038006 0x50419540038006 0x31c11040158286) (w 0x1e416780728047 0x194c125821e8077 0xc08483f908fe 0x12604683390012))))) (q (q (q (q (w 0x1241c4834b08fd 0x24001804f0672 0x13c18983888093 0x16e004800308fe) (w 0xe41a681f704b9 0x11fc02780e50092 0x90c02740498006 0x1c540bb40638006)) (q (w 0x111c07c809900c6 0x87c02c807b0092 0x13c02d80090212 0xc23f86530066) (w 0x1c14886cc8093 0x2402c80570182 0x16c014807480b7 0x1240be80cf0136))) (q (q (w 0x13c32980b90066 0x126001810908fe 0x194a02dc2650b0d 0xcc23f40638006) (w 0xce2031c00300c6 0x5f40b181710586 0xa418980c10076 0x18c05c80cf0136)) (q (w 0x124004804f08fe 0xee08480030ca6 0xdd41a380cb103d 0xec02780490012) (w 0x152031c00308fe 0x32c03183f90802 0xdd41a6834704ba 0x12423f804f0076)))) (q (q (q (w 0xd8201dc0030012 0x142024c2fd01be 0x13c01d80490fc2 0x9cc02d40498006) (w 0x14407181c70006 0x156001804f0076 0x71c02a84090709 0x13c01d805101c6)) (q (w 0x87c24340558006 0x4c05a80950712 0x11fc024837b00aa 0x1260018653009e) (w 0xbf406f8717049d 0x17ca02ac003009e 0xaec028406384ce 0x124001803b00aa))) (q (q (w 0x3e404c817680ab 0xa7c40a805302a6 0x30401f807500e6 0x12c15c8377043e) (w 0x13c23f810900a6 0x10ac13780030ca6 0xe2401f845c80e7 0x6e43aa407586f6)) (q (w 0xbf4049807501ee 0x4240398051012a 0x194c027847f0076 0x1ce215826f0006) (w 0x1cc07180df00a1 0xc027804900aa 0x43c28440498076 0x2d40fc405589d2))))))) (q (q (q (q (q (q (w 0x109c02a889880e7 0x12c44240558072 0xe24028803f072a 0x9040e382c5027a) (w 0xec08480e50396 0x4e4329804f08fe 0x3ca025c0490006 0x1ff203ac0990452)) (q (w 0x8b4078805101c2 0x12401d810900ae 0xc329804f08fe 0x1e6109804880af) (w 0x4340f081ab08ed 0x3402580790462 0x11fc02780e100ea 0x15c08480490006))) (q (q (w 0x12c0b180468097 0x38403a800d007a 0x13c23f80490212 0x3602b80030ca6) (w 0x4401e8163083d 0x2d404a807501ea 0x424006805101ba 0x13c23f80490076)) (q (w 0x15c00181390ca6 0x440d38096801b 0x254243803d0182 0x87c22e80dd016a) (w 0x34029805900a2 0x13c329813900ae 0xec001810908fe 0x52400a40038092)))) (q (q (q (w 0x50c01c8030801b 0xee19a85228023 0xf600084810569 0x142a023c0e90391) (w 0x13ca00dc59f0036 0x8f414d404986fa 0x173429882548097 0x74025829d0536)) (q (w 0xc9402f81010082 0x1a842e5801d864e 0x174402585ea8083 0x20a431d40418082) (w 0x76c11040418082 0x14e44582208097 0x47a02bc0af0611 0x1662e885d7076a))) (q (q (w 0xd441c683cf0725 0x1e6190829a80eb 0x1ee13581830919 0x4b201bc0370215) (w 0x6041a94085872e 0x24e13a8186811f 0x25e1f182730b1e 0x88204cc4990259)) (q (w 0x25e1f180971132 0x96204dc6590441 0x185427e837d0482 0x1b1a05ac0d701a2) (w 0x100c0e5860902ba 0x2d411080d10c96 0xf8205ac0970136 0x1b400040cb817e))))) (q (q (q (q (w 0x354069846d0b06 0xe5c0ae809f09d2 0x165429380d10396 0x13a40c884288003) (w 0x1b61f080170a4e 0xcec03684e302b9 0x4096858301a2 0x164c2c385950b1a)) (q (w 0x161a036c097016a 0x159c2c783b50eca 0x1634000812d00da 0x605a80970b26) (w 0x172036c0cb072d 0x600080b50402 0x21604f80af0109 0x2d6057876d0bad))) (q (q (w 0x61a066c071030d 0x3342e980cf8f7e 0xfe2000c0010206 0xccc1c4828b0956) (w 0x1b406580eb0e3a 0x932036c1cb07c2 0x191c1c1833506d2 0x2fc15d85288197)) (q (w 0x34e1cb81c709d6 0xf206ec1c50b05 0xe1c16e82bd008a 0x37403f80ff015a) (w 0x344069812d0366 0x160c2c685270856 0x40c2298186807b 0x4215809b007a)))) (q (q (q (w 0xaec249403d812e 0xe5c0e380bf0262 0x25c12c80d107de 0x401e821b084a) (w 0xacc41e8186808b 0x3ac1c4828b07f2 0xe5c149871d0666 0x72c047805f013e)) (q (w 0x334036407f8bae 0x100c2f5808f0c4a 0x964212822100fe 0x25c01e8425008a) (w 0x1cc008403d8002 0x10bc0c240118172 0x8840088125041a 0x1944215858706fe))) (q (q (w 0xb1415d82ef0b26 0x72c1cb81c70482 0x34401e80970002 0x161c2c2801c8023) (w 0x1944008812d015e 0x17c008c03d0ace 0xfe41bd84e8803b 0x87c2c382b70a0a)) (q (w 0x28422284c9066a 0x404b801d013e 0x26401e85670b02 0xecc01e85670022) (w 0x6000803d0ca2 0x4603480cb0259 0x25c2cd85a7028e 0x42cf85ab0b32)))))) (q (q (q (q (q (w 0x400182588003 0x1c5c0b18024803b 0xc9c194833505da 0xe14147865308fe) (w 0x15a012c0030216 0xc085847f03c2 0xacc3b0835e807b 0xf401282df05ae)) (q (w 0x193408585cb051e 0x1f8c02883850006 0xfcc3a5883f0616 0x1d1c027810f0092) (w 0x408e801d00aa 0x3f40a38386803b 0x167c19d85a50d42 0xc2cd810b0b56))) (q (q (w 0xcec00c8888804b 0x400e80248033 0x88404988348003 0x40200ec00101de) (w 0x1e4080402581b2 0x116105812c807b 0x1c41288857072d 0xf417083ae8093)) (q (w 0x884024812d00e2 0x74000818701de 0xb1c1368420807b 0x74a024c1cb0546) (w 0x1242ec80518436 0x160c2d880010ba6 0x7401e85d1008a 0x17ca01ec00101de)))) (q (q (q (w 0x16dc2c3804900a2 0x79426940458bda 0x4b420780830146 0x172c00e85eb008a) (w 0xf6000803d0a6e 0x116062888b035d 0xe0201bc003006d 0x42c05784130406)) (q (w 0xdf43d840498006 0x1a644d827280a3 0x1ea036c839024d 0x69403440798276) (w 0x694062805280d3 0x212029c02300d2 0xdf4277406981a2 0x904080807108a6))) (q (q (w 0x2004038806c80f7 0x344225807b025a 0x109c034820301ae 0x87c02884de80d3) (w 0xe241fc87630782 0x3ac14940518396 0x72c222871d00a2 0x2840d280850062)) (q (w 0x2bc096809f0d4a 0x17c0298425084e 0x14c0c381a500d2 0x15b402b88108063) (w 0x109c01880c5025a 0xc60d2818700a6 0x21b444181ed1089 0x97c363866d06fa))))) (q (q (q (q (w 0x61c024865b096a 0x42c05781090236 0x3440d284770006 0x12602982030062) (w 0x1242f5865b030d 0xc08580af0406 0x14c0d2803108ee 0x7b400385328093)) (q (w 0xc2c3f182350e96 0x114c26784ef06fa 0x44408b810500e2 0x11dc001810b015e) (w 0x109c0c38049034a 0x412003c03100a6 0x1240c380070f6e 0xc0858477015e))) (q (q (w 0x882003c1a50062 0xc600381a50f26 0xcbc145834d03a9 0xfc04e40498666) (w 0xbc425380c1026e 0x2ac048821f05fa 0xe400f8583009a 0xc42c785870b02)) (q (w 0x27c2c6818702b6 0x28426480af025a 0xe600381a50ace 0x56c2c781cb0091) (w 0x4b404f858d030e 0x159c05084c9015e 0xe60038039034a 0x61c01c88110b05)))) (q (q (q (w 0x21c2c14039800e 0x2bc07785930b1a 0x6942b380030216 0xc400385870072) (w 0x12a018c507000f 0x18201cc40d000e 0x44287403f85fa 0x4600386d50a36)) (q (w 0x144c00881af0a3d 0x1c01c81a5110e 0x1c28681a50062 0x8e07780228023) (w 0x12a01cc0030215 0x12600380390826 0x140420980190a1d 0x146428f851b0072))) (q (q (w 0x4400385130092 0x3bc01b8010800f 0x1e0d28031000e 0x19ea008c18d0a11) (w 0x1444098824d0432 0x48c19a833b0072 0x1424063851b0022 0x146428f85130a1a)) (q (w 0x5cc00380010a16 0x460038001018e 0x42018c0790bc5 0x116c29040118046) (w 0x1e4406d40238a36 0x1260b08156806f 0x1c2bf801d0a11 0xfa025c00700b6))))))))) (q (q (q (q (q (q (q (w 0x254155403f869a 0xdf40ae80f7062a 0x85c1d083aa809b 0x144c28d850f08ca) (w 0x7428340518a16 0x7600880070ad2 0x1c28380450001 0xcc409640458022)) (q (w 0x9404f83350516 0x142c18386470f1e 0x51c00382050b36 0x61c00385a70b3e) (w 0x8842048518804b 0x1c01e804b084e 0xfd200ec01d004a 0xb8428f8043029a))) (q (q (w 0x8a021c51b0a1e 0x1424289804300a2 0x740228025007a 0x142a00ec007030e) (w 0x1a1c32340238dc2 0x15400c40258ada 0x1a5401c8513062e 0x143c280801d0006)) (q (w 0x1c000851f0a32 0x600380010a36 0x4423b81e508fd 0x600e80070002) (w 0x40a003c3e10a71 0xf0c1e54011803e 0x15bc38c837d02ba 0x6600080e50462)))) (q (q (q (w 0x200ec6370001 0x5ac000403d8352 0x1160b680008087 0x2025c0e90001) (w 0x394000405181ce 0x156112800080a7 0x202bc2130001 0x8c4000405b8422)) (q (w 0x18610a800080bf 0x2034c1b10001 0x5a4000406d840e 0x1fe117800080f7) (w 0x2041c7070001 0x1e9c000408585ee 0x23e3648000810f 0x2048c4850001))) (q (q (w 0xc7c00040958f6a 0x2663f38000812f 0x204dc6cf0001 0x1c24000409d8ede) (w 0x2b623980008147 0x2063c3b70001 0x22cc00040cd8f96 0x35e1e9800081a7)) (q (w 0x206cc36f0001 0x62c00040dd8ece 0x38636b800081bf 0x2071c4070001) (w 0x106c00040e58832 0x3a60b2800081cf 0x2016c02d0001 0x10fc00040eb8d3e))))) (q (q (q (q (w 0x3c6095800081df 0x2079c14b0001 0x21cc00040f58602 0x3e60e6800081ef) (w 0x207dc6df0001 0xac000408b8116 0x11e02380008057 0x52000c17b0001)) (q (w 0x72c12281bd00fa 0x960128576802b 0x146428f833b0245 0x2d4303407d8a36) (w 0x2ec343833b0a3e 0x124a05ac65101b6 0x6dc0da4007800e 0x169c098860c8177))) (q (q (w 0xabc10480c681fb 0x6d40fa8118818f 0xeb2075c0eb01e6 0x21a444640ff826a) (w 0x88408686c10846 0x15407f41019136 0xa439040558202 0x10c4235836504fa)) (q (w 0x6d409480dd006a 0x7b40cc83c9008a 0xf140c380eb0202 0xfb406440298086) (w 0x2c07d80db067e 0xf140f6802900aa 0x3ac0c380430792 0x10c0f783c48053)))) (q (q (q (w 0x2c02040298052 0x7b40d080d9067e 0x22414980db1136 0x7d4073800500c2) (w 0xa404880610746 0x1840f783a2800b 0x1601480050122 0xa621883130251)) (q (w 0x67c06d80b504fd 0x1dfc1c187c6806b 0xd407d80290036 0xd9417683690512) (w 0x13c02283c906ce 0xd60c3821700be 0x217200dc78d0035 0x36c0cf80e900e2))) (q (q (w 0x3ec014801a8083 0x1641448041003e 0xd41e483d906ca 0x13c44d8317008a) (w 0x59c10b806d00be 0x17c02780fd030e 0xf0c0fe401b842e 0x6c02d81b50146)) (q (w 0x217c06d401b800a 0x20141b885d88053 0x108c446857d0c12 0x1da01ac10d0d82) (w 0x64c12480a50aca 0xd601a82208083 0x6e00d81871136 0xcc42cf828b0f91)))))) (q (q (q (q (q (w 0x132c06d809f043e 0x15a43bc837104a6 0x8142cd83b5030e 0x19c28585a50b56) (w 0x15600d8187000a 0x1543d6818704ea 0x39a02ac187000a 0x15600d8055004e)) (q (w 0x15438b81f500c1 0x226c01a801b000a 0x105c265401b830e 0x10c10281ff0142) (w 0x142b4850b0036 0x7cc3654035830e 0x284265805700fe 0xd42cd88110ad2))) (q (q (w 0x6c00281870a16 0xd40c980ec806b 0x136201ac1870456 0x10c2e983a7082e) (w 0x169c2bb851b0036 0x39c01a8187000a 0x176200dc035004e 0x177c29086090d86)) (q (w 0x6c11584230afa 0x13200dc005030e 0x424027847f00be 0x108c03180278006) (w 0x16002801b0456 0x1200dc7bf0a15 0x188429040058136 0x8ac211810d0d82)))) (q (q (q (w 0x2b201ac00501a2 0x13605e81670176 0x34400880370009 0x132008c0050456) (w 0x3cc115801f00a2 0x14640ad8035000a 0x4401181870022 0x14fc0814011830e)) (q (w 0x3440c380110a0e 0x1141ce4011800a 0x191c2f940238576 0x6600c8098806b) (w 0x191c3c7809f0075 0x1e1201bc2e11022 0x114011805702fe 0x11a01dc0870096))) (q (q (w 0xdc299404783c6 0x113402380378a72 0xba4047834f0102 0x73a026c18709d6) (w 0x23c0b7844d008e 0x1342e981a301a2 0x11e0c3801105d2 0x10841a782b701ad)) (q (w 0x77c05f83730772 0xec01b81e303b2 0x44023818709d6 0xde023810d02be) (w 0xbc406083130ef9 0x16ac2cf83e10156 0x15a01dc1a50b36 0x21c02580230872))))) (q (q (q (q (w 0x33c01d4023808a 0x4401b801f01ea 0x7e01b83e30442 0x69400f8021062d) (w 0x7e01b83e30022 0xdc00f810d03b9 0x6240f284ca803f 0x860d282050b3a)) (q (w 0xf4404a80cd0739 0x10ca01bc04300fe 0x77c07b818701d2 0xdc0ef81cf0022) (w 0x7c0c380230042 0x3b2010c01103b2 0x108c01085ad0bbe 0x440d2818704b6))) (q (q (w 0x157c2ce4021803e 0x169c2cd85ab0b3e 0xee0d28093006f 0x3b2023c21d00b9) (w 0x3540bc8047028a 0x5c4088103014e 0x174c2f084f9039e 0xec2fb853d0fa2)) (q (w 0x61c00c8023006e 0x8400f8011034a 0x5e00f83dd0442 0x22342ec81550069) (w 0x8400b825b0846 0x69400d4017803e 0x5c28d81870022 0x9c029804e8023)))) (q (q (q (w 0x34c09040178022 0x19d200cc1090e9a 0x1f3a00dc0af040a 0x3cc01c840b027e) (w 0x4400280530006 0x4743db8674803f 0xe423b80af0036 0x1406881870022)) (q (w 0x4fc0314005803e 0x5c0d280390816 0x1600281a50022 0x1421180170a41) (w 0x5c1868038802f 0x108c0d640178022 0xe400180f30a42 0x1600b8011000a))) (q (q (w 0x166a008c3830a65 0x132c28585690ef2 0x27c06880e4802f 0x37c0c388110206) (w 0x37c0c38071000a 0x1efc00b401b800a 0x14015847f030e 0x5e23f8016803f)) (q (w 0x15b4010c1c10ba1 0x1462011c1870c22 0x61c01185070382 0x5c00f81a11116) (w 0x142a00bc18708fe 0x7e23f80170036 0x7c00d80cf0a35 0x1e200bc01708fe))))))) (q (q (q (q (q (w 0x10440e0401f80d6 0x9a42f540238142 0x9e0c385190ba2 0x144a011c023030d) (w 0x14015850f0196 0x134c13484ce806b 0x72c01380350046 0x8e002802b030e)) (q (w 0x860c388110041 0x5c0d280230189 0x222c0104023800a 0xde00b81a5006b) (w 0x130441487dd0a25 0x14fc0c484c68077 0x36c0c3803b006e 0x694011888b0342))) (q (q (w 0x1ec0414023802e 0x44c0028000806f 0x600b80230016 0x74407083d10689) (w 0x400281eb037e 0x400281fb00ea 0x9dc1b480108017 0xac126809d0023)) (q (w 0xd340e58445007e 0x5e0028001082a 0x1ebc3db866b0bd9 0x15da011c5130b3e) (w 0xee283856904ea 0xe0a014c029030d 0x178c135848b0336 0x148428c850f051a)))) (q (q (q (w 0x1401180350a2a 0x5c44580db030e 0x7c2f1400b8016 0x144c28786d5070e) (w 0x2bc3ed80a90162 0x36c0c380050016 0x4540c3400b802e 0x5c06d800b003f)) (q (w 0x2005c1870076 0x932005c00b03ca 0x422283390022 0x4600281cb013a) (w 0xe6405c83b10665 0xadc1d48015001a 0x9c008821f0696 0x72c0158073013a))) (q (q (w 0x2c3288001000a 0x1e740144015830e 0x144a00bc1870046 0x36c00f801700fa) (w 0x560058651002a 0x15d429f87fb02a1 0x542b880c50ada 0x8200ac005030e)) (q (w 0x63c2ac4017815e 0x2dc04281590036 0x3bc0458007005a 0x4002800b002a) (w 0x87c1bc8762800f 0x72c01580730022 0xe1a005c001000a 0xe40618147040a))))) (q (q (q (q (w 0xe140c380070b3e 0x1ebc3924015800e 0x11dc0c38015023a 0x10200ac0070072) (w 0x14c0c3806102ce 0x14640ad8065033a 0x2a4018401b830e 0xe1c035806f0036)) (q (w 0x142c01c802f0daa 0x13c0c384770a32 0x1c0618005000e 0x38a00ac0150a26) (w 0x400280b3016e 0x2140eb80488037 0x3e402280430036 0x13c00a8001000a))) (q (q (w 0xc0054007800e 0x2005c00701e6 0x119a00ac00703e2 0x14006804b006e) (w 0x1d8a00dc001000e 0x234019821f044e 0x274015800d0022 0x1400181cb00e6)) (q (w 0x400381370016 0x31c04b400d802a 0x1a00fc00500d2 0x6a010c001085a) (w 0x1c0488021003e 0x146c414865e8037 0x61c28385190a3e 0x7e00381a50ca2)))) (q (q (q (w 0x194400f80170375 0x69400680db002a 0x79c00c400d800e 0x14c000800703da) (w 0x3400a800b0036 0x1464172851a8017 0x1f14400849f0a1e 0xb1406886d2801b)) (q (w 0x9c008815b043e 0x3140e580730056 0x1f1400080050006 0x1c0d281870016) (w 0x61c005800c8007 0x36c0ba8015004a 0x1c0d2800b0006 0x10c0f683c48007))) (q (q (w 0x1d34078801d007a 0x2c00080050006 0xe0048001800e 0x2002c2710001) (w 0x4c0004007801e 0x2e13780008013 0x14c2db848f0155 0x24001800506ce)) (q (w 0x83c0058001000e 0x2428684890b62 0x61c00080070006 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h79 h92 h95 h109 h111 h112 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1457,(R u63 Z3019 63),Z4152⟩,⟨(R u1 Z421 1),(R u98 Z1737 98),Z3665,(R u1 Z421 1)⟩,⟨(R Z747 u143 143),(R u109 Z2109 109),(R Z3961 u79 79),(R Z747 u143 143)⟩,⟨(R u82 Z1121 82),(R u63 Z2388 63),Z4052,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1527,(R (R Z3118 u123 123) u128 128),(R u65 Z117 65)⟩,⟨Z518,(R u98 Z1827 98),Z3899,Z518⟩,⟨Z790,Z2180,(R Z3980 u79 79),Z790⟩,⟨Z1248,(R u34 (R u18 Z2561 18) 34),Z4071,Z1248⟩⟩,⟨⟨(R u1 Z205 1),Z1547,(R (R Z3227 u125 125) u128 128),(R u1 Z205 1)⟩,⟨(R Z559 u79 79),(R u34 Z1916 34),(R Z3919 u79 79),(R Z559 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2235,Z4011,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u92 (R u82 Z1328 82) 92),(R u117 Z2732 117),Z4097,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨Z305,(R u92 Z1649 92),(R u63 Z3271 63),Z305⟩,⟨Z652,Z2019,(R Z3940 u79 79),Z652⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R u109 Z2324 109) u111 111),(R Z4031 u87 87),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 Z1428 92),(R (R Z2960 u123 123) u125 125),(R Z4120 u120 120),(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1479,(R u63 Z3029 63),(R Z4157 u115 115)⟩,⟨(R u65 Z446 65),(R u98 (R Z1745 u66 66) 98),Z3771,(R u65 Z446 65)⟩,⟨Z777,(R u34 Z2125 34),(R Z3965 u79 79),Z777⟩,⟨(R (R Z1155 u55 55) u151 151),(R u63 Z2401 63),Z4057,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z127 65),Z1532,(R (R Z3149 u45 45) u53 53),(R u65 Z127 65)⟩,⟨Z528,(R u98 Z1837 98),Z3903,Z528⟩,⟨Z794,(R Z2196 u171 171),Z3986,Z794⟩,⟨Z1268,(R u98 (R u82 Z2587 82) 98),Z4076,Z1268⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1562 63),(R u63 Z3236 63),(R u65 Z232 65)⟩,⟨(R (R Z590 u28 28) u140 140),(R u98 Z1938 98),Z3924,(R (R Z590 u28 28) u140 140)⟩,⟨(R u82 Z903 82),Z2257,(R Z4017 u87 87),(R u82 Z903 82)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u119 (R u117 Z2742 117) 119),(R Z4103 u103 103),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1668 1) 34),Z3317,Z314⟩,⟨(R u109 Z664 109),Z2029,Z3945,(R u109 Z664 109)⟩,⟨Z1057,Z2329,Z4035,Z1057⟩,⟨(R u92 Z1433 92),Z2966,(R Z4134 u112 112),(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1496 u95 95) u125 125),(R u63 Z3036 63),Z4165⟩,⟨(R u65 Z452 65),Z1781,Z3847,(R u65 Z452 65)⟩,⟨Z781,(R u98 Z2148 98),(R Z3970 u79 79),Z781⟩,⟨Z1190,(R Z2456 u176 176),Z4062,Z1190⟩⟩,⟨⟨Z139,Z1536,(R Z3200 u190 190),Z139⟩,⟨Z532,Z1850,(R Z3909 u112 112),Z532⟩,⟨Z814,(R (R Z2221 u111 111) u123 123),(R Z3993 u103 103),Z814⟩,⟨Z1280,(R (R Z2620 u55 55) u179 179),(R Z4080 u103 103),Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1571 63),(R u63 Z3243 63),(R u65 Z239 65)⟩,⟨Z618,(R u98 Z1948 98),Z3929,Z618⟩,⟨(R u82 Z910 82),Z2269,(R Z4021 u87 87),(R u82 Z910 82)⟩,⟨(R u92 Z1370 92),(R u117 Z2788 117),(R (R Z4108 u103 103) u115 115),(R u92 Z1370 92)⟩⟩,⟨⟨Z320,(R u98 (R u65 Z1694 65) 98),Z3327,Z320⟩,⟨Z703,(R u109 Z2091 109),Z3950,Z703⟩,⟨(R u82 Z1103 82),Z2344,(R Z4041 u112 112),(R u82 Z1103 82)⟩,⟨(R u92 Z1439 92),Z2995,(R Z4139 u112 112),(R u92 Z1439 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1503,(R (R Z3093 u28 28) u188 188),(R u1 Z99 1)⟩,⟨Z497,(R u34 Z1800 34),Z3872,Z497⟩,⟨Z785,(R u98 Z2157 98),(R (R Z3975 u79 79) u115 115),Z785⟩,⟨Z1225,Z2488,Z4066,Z1225⟩⟩,⟨⟨Z175,Z1541,Z3223,Z175⟩,⟨Z547,(R u109 Z1887 109),Z3915,Z547⟩,⟨(R (R Z826 u79 79) u112 112),Z2228,(R Z4000 u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1319 82),(R (R Z2696 u115 115) u120 120),Z4090,(R u82 Z1319 82)⟩⟩,⟨⟨Z288,(R (R Z1628 u28 28) u160 160),(R u63 Z3267 63),Z288⟩,⟨Z630,(R (R Z1982 u55 55) u167 167),(R Z3936 u120 120),Z630⟩,⟨Z917,(R u109 Z2309 109),(R Z4026 u87 87),Z917⟩,⟨(R u92 Z1424 92),Z2919,(R Z4113 u103 103),(R u92 Z1424 92)⟩⟩,⟨⟨Z404,(R u98 Z1731 98),Z3635,Z404⟩,⟨Z721,(R u109 Z2097 109),(R Z3957 u120 120),Z721⟩,⟨(R u82 Z1114 82),(R u109 Z2363 109),Z4047,(R u82 Z1114 82)⟩,⟨(R u92 Z1446 92),Z3013,(R Z4146 u120 120),(R u92 Z1446 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1466,(R u63 Z3023 63),(R (R Z4154 u115 115) u120 120)⟩,⟨(R u1 Z424 1),(R u98 Z1739 98),Z3703,(R u1 Z424 1)⟩,⟨(R Z748 u143 143),Z2114,(R Z3962 u79 79),(R Z748 u143 143)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u63 Z2390 63),(R Z4053 u103 103),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z118 65),Z1528,(R u63 Z3125 63),(R u65 Z118 65)⟩,⟨Z519,(R u98 Z1828 98),(R Z3900 u87 87),Z519⟩,⟨Z791,(R Z2191 u171 171),(R Z3982 u87 87),Z791⟩,⟨Z1262,(R u98 (R u82 Z2577 82) 98),Z4072,Z1262⟩⟩,⟨⟨(R u1 Z207 1),Z1548,(R Z3228 u125 125),(R u1 Z207 1)⟩,⟨(R Z560 u79 79),(R u98 Z1932 98),Z3921,(R Z560 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2242,Z4012,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u117 Z2736 117),Z4098,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z308,(R (R Z1656 u95 95) u128 128),(R u63 Z3272 63),Z308⟩,⟨(R u109 Z653 109),Z2020,Z3942,(R u109 Z653 109)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4032 u87 87),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u92 Z1429 92),(R (R Z2961 u123 123) u125 125),Z4121,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1481,(R u63 Z3030 63),(R Z4162 u120 120)⟩,⟨(R u65 Z447 65),Z1746,Z3773,(R u65 Z447 65)⟩,⟨Z778,(R u34 Z2128 34),(R Z3966 u79 79),Z778⟩,⟨Z1182,(R u63 Z2402 63),Z4058,Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1533,Z3177,(R u65 Z128 65)⟩,⟨Z529,(R u98 Z1839 98),Z3905,Z529⟩,⟨Z795,(R (R Z2217 u111 111) u123 123),Z3987,Z795⟩,⟨Z1273,(R (R Z2615 u55 55) u179 179),Z4077,Z1273⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1563 63),(R u63 Z3237 63),(R u65 Z233 65)⟩,⟨(R u92 Z594 92),(R u98 Z1942 98),Z3925,(R u92 Z594 92)⟩,⟨(R u82 Z906 82),Z2258,(R Z4018 u87 87),(R u82 Z906 82)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u117 Z2745 117),(R (R Z4105 u103 103) u112 112),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨Z316,(R u34 (R u1 Z1669 1) 34),Z3318,Z316⟩,⟨(R Z665 u79 79),Z2031,Z3946,(R Z665 u79 79)⟩,⟨(R u117 Z1058 117),Z2341,Z4037,(R u117 Z1058 117)⟩,⟨(R u92 Z1436 92),Z2990,(R (R Z4135 u112 112) u115 115),(R u92 Z1436 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1497 u95 95) u125 125),(R u63 Z3037 63),Z4166⟩,⟨Z455,(R (R Z1795 u103 103) u115 115),Z3854,Z455⟩,⟨Z782,(R u98 Z2151 98),(R (R Z3972 u79 79) u112 112),Z782⟩,⟨Z1191,(R Z2458 u176 176),Z4063,Z1191⟩⟩,⟨⟨Z172,Z1538,Z3220,Z172⟩,⟨Z541,Z1852,Z3911,Z541⟩,⟨Z815,(R (R Z2222 u111 111) u123 123),(R Z3994 u103 103),Z815⟩,⟨Z1282,Z2647,Z4082,Z1282⟩⟩,⟨⟨Z275,(R u63 Z1572 63),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z275⟩,⟨Z619,(R u98 Z1949 98),(R Z3931 u112 112),Z619⟩,⟨(R u82 Z912 82),(R Z2271 u112 112),(R (R Z4022 u87 87) u103 103),(R u82 Z912 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u117 Z2789 117),(R (R Z4110 u103 103) u120 120),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z400,(R u98 (R u65 Z1695 65) 98),Z3495,Z400⟩,⟨Z718,Z2093,(R Z3952 u112 112),Z718⟩,⟨(R u82 Z1107 82),Z2345,Z4043,(R u82 Z1107 82)⟩,⟨(R u92 Z1440 92),Z2998,(R Z4140 u112 112),(R u92 Z1440 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1504,(R (R Z3094 u28 28) u188 188),(R u1 Z100 1)⟩,⟨Z498,(R u34 Z1801 34),Z3895,Z498⟩,⟨Z786,(R u98 Z2160 98),(R (R Z3977 u79 79) u120 120),Z786⟩,⟨(R (R Z1230 u87 87) u120 120),(R Z2513 u53 53),(R Z4067 u103 103),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z176,Z1542,(R (R Z3224 u125 125) u128 128),Z176⟩,⟨Z548,(R u117 (R u109 Z1898 109) 117),Z3916,Z548⟩,⟨(R u18 (R u1 Z840 1) 18),Z2229,(R Z4006 u115 115),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1322 82),(R u119 (R u117 Z2727 117) 119),(R Z4092 u115 115),(R u82 Z1322 82)⟩⟩,⟨⟨Z293,(R (R Z1629 u28 28) u160 160),(R u63 Z3268 63),Z293⟩,⟨Z632,(R (R Z1983 u55 55) u167 167),Z3937,Z632⟩,⟨Z935,(R u109 Z2311 109),(R Z4027 u87 87),Z935⟩,⟨(R u92 Z1425 92),Z2948,(R Z4115 u112 112),(R u92 Z1425 92)⟩⟩,⟨⟨Z405,(R u98 Z1732 98),Z3637,Z405⟩,⟨Z723,(R u109 Z2102 109),Z3958,Z723⟩,⟨(R u82 Z1115 82),(R u109 Z2364 109),Z4048,(R u82 Z1115 82)⟩,⟨Z1447,Z3015,Z4147,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1469 u157 157),(R u63 Z3024 63),(R Z4155 u115 115)⟩,⟨(R u65 Z440 65),(R u98 Z1740 98),Z3706,(R u65 Z440 65)⟩,⟨(R Z749 u143 143),(R u34 Z2119 34),(R (R Z3963 u79 79) u87 87),(R Z749 u143 143)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u63 Z2392 63),Z4054,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z125 65),Z1529,(R u63 Z3128 63),(R u65 Z125 65)⟩,⟨Z522,(R u98 Z1829 98),Z3901,Z522⟩,⟨Z792,(R Z2193 u171 171),Z3984,Z792⟩,⟨Z1265,(R u98 (R u82 Z2583 82) 98),(R Z4073 u115 115),Z1265⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z1557 63),(R u63 Z3232 63),(R u1 Z212 1)⟩,⟨Z565,(R u98 Z1936 98),(R Z3922 u87 87),Z565⟩,⟨(R u18 (R Z900 u2 2) 18),Z2252,Z4014,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1332 82),(R u119 (R u117 Z2738 117) 119),Z4100,(R u82 Z1332 82)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1663 1) 34),(R u63 Z3273 63),Z309⟩,⟨(R u109 Z654 109),Z2021,(R Z3943 u87 87),(R u109 Z654 109)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4033 u87 87),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1430 92),(R (R Z2964 u123 123) u125 125),Z4122,(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1490,(R u63 Z3031 63),(R Z4163 u120 120)⟩,⟨(R u65 Z449 65),Z1751,Z3774,(R u65 Z449 65)⟩,⟨Z779,(R u34 Z2135 34),(R Z3968 u79 79),Z779⟩,⟨Z1184,Z2446,(R Z4059 u115 115),Z1184⟩⟩,⟨⟨(R u65 Z129 65),Z1534,Z3183,(R u65 Z129 65)⟩,⟨Z530,(R u98 Z1840 98),(R Z3906 u103 103),Z530⟩,⟨Z796,(R Z2218 u111 111),Z3988,Z796⟩,⟨Z1274,(R (R Z2616 u55 55) u179 179),Z4078,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1568 63),(R u63 Z3239 63),(R u65 Z237 65)⟩,⟨(R u92 Z607 92),(R u98 Z1943 98),Z3927,(R u92 Z607 92)⟩,⟨(R u82 Z907 82),Z2259,(R Z4019 u87 87),(R u82 Z907 82)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R u117 Z2751 117) u125 125),(R Z4106 u103 103),(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨Z318,(R u98 (R u65 Z1689 65) 98),Z3321,Z318⟩,⟨Z700,Z2064,Z3948,Z700⟩,⟨(R u117 Z1069 117),Z2342,(R Z4038 u103 103),(R u117 Z1069 117)⟩,⟨(R u92 Z1437 92),Z2992,(R (R Z4137 u112 112) u120 120),(R u92 Z1437 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1499 u95 95) u125 125),Z3071,Z4167⟩,⟨Z486,(R (R Z1798 u103 103) u115 115),Z3866,Z486⟩,⟨Z783,(R u98 Z2152 98),(R Z3973 u79 79),Z783⟩,⟨Z1192,(R Z2459 u176 176),Z4064,Z1192⟩⟩,⟨⟨Z173,Z1539,Z3221,Z173⟩,⟨Z542,(R (R Z1877 u45 45) u53 53),(R Z3912 u115 115),Z542⟩,⟨Z817,Z2223,Z3996,Z817⟩,⟨Z1285,Z2652,(R Z4085 u112 112),Z1285⟩⟩,⟨⟨Z281,(R u63 Z1573 63),(R u63 Z3265 63),Z281⟩,⟨Z620,Z1965,Z3933,Z620⟩,⟨(R u82 Z914 82),(R Z2275 u112 112),(R Z4023 u87 87),(R u82 Z914 82)⟩,⟨(R u92 Z1421 92),(R Z2805 u120 120),(R Z4111 u103 103),(R u92 Z1421 92)⟩⟩,⟨⟨Z401,(R u34 (R Z1729 u2 2) 34),Z3613,Z401⟩,⟨Z719,Z2094,Z3954,Z719⟩,⟨(R u82 Z1109 82),(R u109 Z2361 109),(R Z4044 u115 115),(R u82 Z1109 82)⟩,⟨(R u92 Z1441 92),Z3003,(R Z4142 u115 115),(R u92 Z1441 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1512,(R (R Z3096 u28 28) u188 188),(R u1 Z101 1)⟩,⟨(R Z510 u66 66),(R u34 Z1812 34),Z3896,(R Z510 u66 66)⟩,⟨Z787,Z2170,(R Z3978 u79 79),Z787⟩,⟨Z1235,(R Z2538 u115 115),Z4068,Z1235⟩⟩,⟨⟨Z184,Z1545,(R (R Z3225 u125 125) u128 128),Z184⟩,⟨Z554,(R u34 Z1906 34),Z3917,Z554⟩,⟨(R u82 (R u65 Z859 65) 82),Z2230,(R Z4009 u120 120),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1323 82),(R u119 (R u117 Z2729 117) 119),(R Z4095 u120 120),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1630 u160 160),(R u63 Z3269 63),(R Z298 u66 66)⟩,⟨Z650,(R (R Z1984 u55 55) u167 167),Z3938,Z650⟩,⟨(R (R Z965 u87 87) u115 115),(R u109 Z2320 109),(R (R Z4028 u87 87) u115 115),(R (R Z965 u87 87) u115 115)⟩,⟨(R u92 Z1426 92),Z2958,Z4117,(R u92 Z1426 92)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1735 98),Z3639,(R u1 Z411 1)⟩,⟨Z729,(R u109 Z2103 109),Z3959,Z729⟩,⟨(R u82 Z1119 82),(R u109 Z2365 109),Z4049,(R u82 Z1119 82)⟩,⟨Z1454,Z3016,Z4148,Z1454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1478,(R u63 Z3025 63),(R Z4156 u115 115)⟩,⟨(R u65 Z443 65),(R u98 Z1742 98),Z3756,(R u65 Z443 65)⟩,⟨(R Z750 u143 143),(R u34 Z2122 34),(R Z3964 u79 79),(R Z750 u143 143)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u63 Z2399 63),(R Z4056 u112 112),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z126 65),Z1530,(R u63 Z3137 63),(R u65 Z126 65)⟩,⟨Z525,(R u98 Z1836 98),Z3902,Z525⟩,⟨Z793,(R Z2195 u171 171),Z3985,Z793⟩,⟨Z1267,(R u98 (R u82 Z2586 82) 98),(R Z4075 u120 120),Z1267⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z1560 63),(R u63 Z3233 63),(R u65 Z226 65)⟩,⟨(R (R Z588 u28 28) u140 140),(R u98 Z1937 98),Z3923,(R (R Z588 u28 28) u140 140)⟩,⟨(R u82 Z902 82),Z2253,Z4016,(R u82 Z902 82)⟩,⟨Z1341,(R u119 (R u117 Z2739 117) 119),Z4102,Z1341⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1666 1) 34),(R u63 Z3274 63),Z310⟩,⟨(R u109 Z663 109),Z2026,Z3944,(R u109 Z663 109)⟩,⟨Z1023,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4034,Z1023⟩,⟨(R u92 Z1432 92),Z2965,Z4123,(R u92 Z1432 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1495 u95 95) u125 125),(R u63 Z3035 63),(R Z4164 u120 120)⟩,⟨(R u65 Z450 65),Z1763,Z3823,(R u65 Z450 65)⟩,⟨Z780,(R u98 Z2145 98),(R (R Z3969 u79 79) u103 103),Z780⟩,⟨Z1187,Z2448,(R Z4061 u120 120),Z1187⟩⟩,⟨⟨(R u65 Z130 65),Z1535,Z3184,(R u65 Z130 65)⟩,⟨Z531,(R u98 Z1841 98),Z3907,Z531⟩,⟨Z797,(R (R Z2219 u111 111) u123 123),Z3992,Z797⟩,⟨Z1277,(R (R Z2619 u55 55) u179 179),(R Z4079 u103 103),Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1569 63),(R u63 Z3240 63),(R u65 Z238 65)⟩,⟨Z613,(R u98 Z1944 98),(R Z3928 u103 103),Z613⟩,⟨(R u82 Z909 82),Z2265,(R Z4020 u87 87),(R u82 Z909 82)⟩,⟨(R Z1367 u155 155),(R u117 Z2787 117),(R Z4107 u103 103),(R Z1367 u155 155)⟩⟩,⟨⟨Z319,(R u98 (R u65 Z1692 65) 98),Z3325,Z319⟩,⟨Z702,(R Z2089 u45 45),(R Z3949 u103 103),Z702⟩,⟨(R Z1070 u87 87),Z2343,Z4039,(R Z1070 u87 87)⟩,⟨(R u92 Z1438 92),Z2994,(R Z4138 u112 112),(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨Z88,Z1500,(R Z3092 u188 188),Z88⟩,⟨Z489,Z1799,Z3869,Z489⟩,⟨Z784,(R u98 Z2154 98),(R Z3974 u79 79),Z784⟩,⟨Z1222,(R Z2460 u176 176),Z4065,Z1222⟩⟩,⟨⟨Z174,Z1540,Z3222,Z174⟩,⟨Z546,(R u117 (R u109 Z1886 109) 117),(R Z3914 u120 120),Z546⟩,⟨Z820,Z2224,(R Z3999 u112 112),Z820⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2693,(R Z4086 u112 112),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z287,Z1606,(R u63 Z3266 63),Z287⟩,⟨Z621,(R (R Z1979 u55 55) u167 167),(R Z3934 u115 115),Z621⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2307 109),(R (R Z4025 u87 87) u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u92 Z1423 92),Z2912,(R Z4112 u103 103),(R u92 Z1423 92)⟩⟩,⟨⟨Z402,(R u98 Z1730 98),Z3632,Z402⟩,⟨Z720,(R u109 Z2096 109),(R Z3955 u115 115),Z720⟩,⟨(R u82 Z1113 82),(R u109 Z2362 109),(R Z4046 u120 120),(R u82 Z1113 82)⟩,⟨(R u92 Z1444 92),Z3004,(R Z4145 u120 120),(R u92 Z1444 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1516,(R u92 Z3112 92),(R u65 Z116 65)⟩,⟨Z512,(R u98 Z1826 98),(R Z3897 u79 79),Z512⟩,⟨Z789,Z2179,(R Z3979 u79 79),Z789⟩,⟨Z1236,(R u34 (R u18 Z2551 18) 34),(R Z4070 u112 112),Z1236⟩⟩,⟨⟨Z185,Z1546,(R (R Z3226 u125 125) u128 128),Z185⟩,⟨Z558,(R u34 Z1910 34),Z3918,Z558⟩,⟨(R u82 (R u65 Z862 65) 82),Z2233,(R Z4010 u120 120),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R u119 (R u117 Z2730 117) 119),(R Z4096 u120 120),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨Z300,(R (R Z1631 u28 28) u160 160),(R u63 Z3270 63),Z300⟩,⟨(R u109 Z651 109),Z2011,Z3939,(R u109 Z651 109)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z4030 u87 87) u120 120),(R (R Z966 u87 87) u115 115)⟩,⟨(R u92 Z1427 92),(R (R Z2959 u123 123) u125 125),(R Z4118 u115 115),(R u92 Z1427 92)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1736 98),Z3641,(R u1 Z417 1)⟩,⟨Z735,Z2106,Z3960,Z735⟩,⟨(R u82 Z1120 82),(R Z2381 u112 112),Z4050,(R u82 Z1120 82)⟩,⟨Z1456,Z3017,Z4150,Z1456⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
