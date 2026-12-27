import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100066161770526) (lf 155655) (lf 155655)) (lf 12416589993) (lf 14832738445) (lf 66528306159701)) (node (node (lf 2080497671) (lf 138554706460786) (lf 2080497671) (lf 2080497671)) (lf 102816485367955) (lf 7852499029) (lf 3350935)) (node (lf 47832446984199) (lf 33539064487979) (lf 1135028616763637916) (lf 3342661)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 10134610055) (lf 1490998) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 936862535504150670) (lf 1135043461982863540)) (node (lf 79724190736521) (lf 12416622771) (lf 14430134471) (lf 3522847)) (node (lf 1253401) (lf 846779546229620890) (lf 16242262243) (lf 3162451)) (node (lf 10671546511) (lf 1646791) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 132505178595473) (lf 68727329366077)) (node (lf 3422773267) (lf 1396146674501730326) (lf 51133398278219) (lf 3359023)) (node (lf 50031738740763) (lf 139100906021021) (lf 127008761233574) (lf 3514795)) (node (lf 88521290514584) (lf 12175328513094859710474) (lf 1135039063399170220) (lf 119856431841296))) (node (node (node (lf 86321394720907) (lf 1884262) (lf 86321394720907) (lf 86321394720907)) (lf 131953275011240) (lf 120410953392339) (lf 1056863)) (node (lf 117108525703317) (lf 3825639449) (lf 1810525) (lf 3440955)) (node (lf 120409073868939) (lf 178126521466952) (lf 136904835915945) (lf 3441003)) (node (lf 100616656707719) (lf 1053962173398212746) (lf 64329148424243) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 119857371365406) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 44535523139655) (lf 68727597867061)) (node (lf 81605370651179753903570950) (lf 133603213598867) (lf 14295916693) (lf 3547567)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 6376087583) (lf 3162443)) (node (lf 18144022421519) (lf 118210990497927) (lf 1062978719843958954) (lf 3277173))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 102266125508746) (lf 1712209) (lf 2039929)) (node (lf 114910844559497) (lf 12685090997) (lf 118211594469526) (lf 3195173)) (node (lf 10268876937) (lf 4094124061) (lf 1612345848116297798) (lf 3473751)) (node (lf 2214846493) (lf 15638077641) (lf 132507057873069) (lf 3359103))) (node (node (node (lf 5033517067) (lf 138552290541646) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 941365585509941392) (lf 14020102025498824769596)) (node (lf 12013707411) (lf 12282388631) (lf 12765570287955625000986) (lf 3506479)) (node (lf 87421711769747) (lf 1135011022429913260) (lf 62129454243881) (lf 3342691)) (node (lf 1417385) (lf 113813212455051) (lf 1657395039200706640) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 120410819158163) (lf 1056893)) (node (lf 30238247673875) (lf 8120639513) (lf 12839352759550854397980) (lf 3277117)) (node (lf 8043618171440365453450) (lf 14228750536) (lf 136904835670185) (lf 3178861)) (node (lf 100066833784966) (lf 7315497035) (lf 1666395641519685682) (lf 86871887822876)))) (node (node (node (node (lf 2617368583) (lf 131951999451166) (lf 2617368583) (lf 2617368583)) (lf 3959791659) (lf 12322848423588720623630) (lf 139104933028083)) (node (lf 113809185431687) (lf 1089973376486105234) (lf 16443482325) (lf 3277079)) (node (lf 118207768879239) (lf 12685107379) (lf 1859683) (lf 3359055)) (node (lf 10551960966121102950414) (lf 127008023044231) (lf 1941613) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 1523770) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 62127843418129) (lf 1693423836756607032)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 14430052505) (lf 3326245)) (node (lf 17044376608787) (lf 8389107765) (lf 128108608643271) (lf 3391835)) (node (lf 2214830105) (lf 15638012041) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 2886000655) (lf 63227757764691) (lf 139104664395965)) (node (lf 14161207443) (lf 1515577) (lf 121510733439131) (lf 3309875)) (node (lf 120407060603027) (lf 12483739806) (lf 66528037642281) (lf 3457383)) (node (lf 1368103) (lf 129207314800843) (lf 132507057660081) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 133605092909203) (lf 3162371)) (node (lf 30238247673863) (lf 101717107875993) (lf 139103053766861) (lf 3440961)) (node (lf 86322065875085) (lf 56630687899719) (lf 1925227) (lf 3285391)) (node (lf 3825541159) (lf 14027432139) (lf 133605898215603) (lf 117658213859356)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 7181131819) (lf 114912858300559) (lf 139104664576181)) (node (lf 711647915559436422) (lf 7852171315) (lf 1540282755446358086) (lf 3408159)) (node (lf 118208171532423) (lf 103916399648923) (lf 194621209395299) (lf 3490127)) (node (lf 10805829775) (lf 1646665) (lf 68726792478765) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 7315234829) (lf 132505178595533) (lf 16712016057)) (node (lf 1204243) (lf 31339772698647) (lf 136353804878024) (lf 3457321)) (node (lf 32437673615379) (lf 103916399665309) (lf 127558852821190) (lf 3178845)) (node (lf 88521357631641) (lf 50033081278475) (lf 1135039063399416012) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 166029074677774) (lf 63227757748243) (lf 139104597278908)) (node (lf 7748434236364146507923) (lf 3825655833) (lf 990912328639266970) (lf 3473719)) (node (lf 120407194820755) (lf 175930450870304) (lf 136905372803303) (lf 3309929)) (node (lf 3691307015) (lf 1053962173398221003) (lf 132506990543024) (lf 119856968712216))) (node (node (node (lf 5301739535) (lf 138554169589866) (lf 5301739535) (lf 5301739535)) (lf 11289920813158069854226) (lf 1089990970819895442) (lf 3260675)) (node (lf 47832446984211) (lf 136901614182553) (lf 139103053652125) (lf 3547567)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 1630362445917470762) (lf 3482023)) (node (lf 11879653543) (lf 14832771277) (lf 1099011914909499570) (lf 128653330300956))))) (node (node (node (node (node (lf 141838208024582) (lf 102265185058846) (lf 141838208024582) (lf 141838208024582)) (lf 11879653513) (lf 15906480269) (lf 66528306159669)) (node (node (lf 43432789794823) (lf 138555109113976) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 1745107) (lf 3449251)) (node (lf 84023517438318590189256710) (lf 33539064487963) (lf 1135028616360984732) (lf 3162439)) (node (lf 1302559) (lf 127007486189767) (lf 129207851638955) (lf 3473779))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 114363102478478) (lf 1117027414004367540)) (node (lf 97316511015049) (lf 12685058227) (lf 14430134423) (lf 3178785)) (node (lf 84122774184073) (lf 1548349) (lf 1892455) (lf 3293523)) (node (lf 720663361889681550) (lf 15638012103) (lf 13429788193594314162220) (lf 3416479))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 132505178579089) (lf 68727329235005)) (node (lf 5570256915) (lf 1396146124410372118) (lf 51133398278171) (lf 3408175)) (node (lf 50031738707987) (lf 139100905971869) (lf 1908841) (lf 3162467)) (node (lf 88521290481808) (lf 12175328519691929477130) (lf 1974385) (lf 1179664))) (node (node (node (lf 95117487743115) (lf 1917034) (lf 95117487743115) (lf 95117487743115)) (lf 131953275011216) (lf 133605092925651) (lf 25636634718)) (node (lf 954862087250813074) (lf 8120639541) (lf 68725718605909) (lf 3473723)) (node (lf 6862900449933387776138) (lf 1679561) (lf 136905372803273) (lf 3457387)) (node (lf 127005875314855) (lf 1679437) (lf 63228563054643) (lf 133051108442136)))) (node (node (node (node (lf 9799024774) (lf 1294366) (lf 9799024774) (lf 9799024774)) (lf 15637749897) (lf 52232238784527) (lf 13724918087124272185396)) (node (lf 87420906365067) (lf 837769598330101906) (lf 1810645) (lf 3383707)) (node (lf 87421443301511) (lf 1414163272303001626) (lf 6376054863) (lf 3244363)) (node (lf 17044242358287) (lf 127008023109831) (lf 129758144315562) (lf 3309941))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 128655344107691) (lf 62127843434573) (lf 66528306077753)) (node (lf 114910844690577) (lf 16443187381) (lf 16711868629) (lf 3227941)) (node (lf 10805780617) (lf 8389107771) (lf 1612345848116297766) (lf 3490135)) (node (lf 18144022437905) (lf 14027399305) (lf 139104127639757) (lf 3383707))) (node (node (node (lf 9597722763) (lf 119861129461846) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 1080978823225868432) (lf 14020102025498287898684)) (node (lf 14161191059) (lf 100617327796375) (lf 12765570287955624935450) (lf 3522863)) (node (lf 87421711769739) (lf 1532087) (lf 66527500755017) (lf 3359079)) (node (lf 1482921) (lf 129207314784459) (lf 1657395039200673872) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 2064508) (lf 112710479126669) (lf 112710479126669)) (lf 63225610018867) (lf 133604958691475) (lf 8658034801)) (node (lf 47830433718291) (lf 66524279021593) (lf 12839492372788570325020) (lf 3350935)) (node (lf 8043618172539877081226) (lf 1630279) (lf 1080992019110232232) (lf 3244397)) (node (lf 126456052383911) (lf 6241787981) (lf 1666395090623021106) (lf 100066027552796)))) (node (node (node (node (lf 4764852231) (lf 133051511095326) (lf 4764852231) (lf 4764852231)) (lf 7181017131) (lf 12322848423588720590862) (lf 136905641320661)) (node (lf 113810124972175) (lf 1482805) (lf 14832803989) (lf 3244315)) (node (lf 118209782161559) (lf 12685107371) (lf 63229100089443) (lf 3408207)) (node (lf 10551960965571011592206) (lf 963883583378350214) (lf 68727060930667) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 126456320278586) (lf 92918464454791) (lf 92918464454791)) (lf 4094009387) (lf 62127843385361) (lf 1693423836756508728)) (node (lf 7674638256168252850316) (lf 1499191) (lf 16711868569) (lf 3162407)) (node (lf 32437673631771) (lf 8389107757) (lf 128108608643239) (lf 3440987)) (node (lf 2214830097) (lf 1663051) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 20267221030) (lf 63228026200147) (lf 139104127525053)) (node (lf 12013756563) (lf 3825655861) (lf 121510733373595) (lf 3359031)) (node (lf 102814874558603) (lf 4094107681) (lf 13282160193960348811304) (lf 3539303)) (node (lf 3691323431) (lf 120410416439435) (lf 132506789224625) (lf 100065759117336))) (node (node (node (lf 1140973575) (lf 138553901154406) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 133605361344659) (lf 3187075)) (node (lf 47832447000599) (lf 136901614297257) (lf 121510733389981) (lf 3473729)) (node (lf 103914386186381) (lf 56630687948871) (lf 59930564976683) (lf 3375473)) (node (lf 7046766631) (lf 14832738507) (lf 134156727894226) (lf 119857237147676)))) (node (node (node (node (lf 9597689991) (lf 113261912113206) (lf 9597689991) (lf 9597689991)) (lf 7181000715) (lf 114912858267791) (lf 139104933028053)) (node (lf 927820697673220230) (lf 4094107701) (lf 1540282755446358038) (lf 3440927)) (node (lf 118209782210711) (lf 103916399583387) (lf 133606435250403) (lf 3539279)) (node (lf 87421577519247) (lf 7047028807) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 114912858316945) (lf 136905574121656)) (node (lf 1812127763) (lf 30239992635415) (lf 117661972889752) (lf 3162411)) (node (lf 50029859659795) (lf 139100906021045) (lf 127558852821158) (lf 3244381)) (node (lf 88521357631633) (lf 58829174300683) (lf 1135039063399415980) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 63228026183699) (lf 139104060407996)) (node (lf 86321931657363) (lf 8120639543) (lf 120960977617050) (lf 3522871)) (node (lf 120407194820747) (lf 175930450837536) (lf 132506789404873) (lf 3342697)) (node (lf 6912663591) (lf 981897982156300426) (lf 132506722107568) (lf 1245208))) (node (node (node (lf 2080497675) (lf 133057014022256) (lf 2080497675) (lf 2080497675)) (lf 11289920815357093109778) (lf 1744981) (lf 3285391)) (node (lf 30238650327047) (lf 833265998702641304) (lf 1135028616763703500) (lf 3178821)) (node (lf 8117414157133615939732) (lf 12027664488512367419398) (lf 1630362445917274154) (lf 3539313)) (node (lf 12416524455) (lf 15906513101) (lf 133605831098546) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 113260301500446) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 8707854109071898132620) (lf 68727329415253)) (node (lf 5301723143) (lf 133602810945683) (lf 14832804051) (lf 3482023)) (node (lf 87421443301523) (lf 33539064422427) (lf 6376087639) (lf 3211591)) (node (lf 18144022454295) (lf 113812943986823) (lf 129758144512202) (lf 3539315))) (node (node (node (lf 13355835527) (lf 128655075131446) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 114363102445710) (lf 1135041812513849524)) (node (lf 114908697043081) (lf 12148170901) (lf 14430036119) (lf 3244321)) (node (lf 10268893333) (lf 4094124085) (lf 57731273482279) (lf 3408215)) (node (lf 1318945) (lf 13490512009) (lf 139104396091627) (lf 3441021))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 132505178546321) (lf 14020102025498824900700)) (node (lf 5570453523) (lf 12416639155) (lf 50033349713947) (lf 3440943)) (node (lf 50031738707979) (lf 139100905906333) (lf 66528037642343) (lf 3260771)) (node (lf 368681) (lf 120410416455883) (lf 13577380161132188991568) (lf 126453501706256))) (node (node (node (lf 112709673787531) (lf 1966192) (lf 112709673787531) (lf 112709673787531)) (lf 131953274978448) (lf 118211795902611) (lf 8658067577)) (node (lf 1237015) (lf 3825541145) (lf 68725718605901) (lf 3506491)) (node (lf 8043618172539944263826) (lf 1745097) (lf 136905372803241) (lf 3506539)) (node (lf 127004935774343) (lf 5436448843) (lf 1666395641519816786) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 43435743043599) (lf 13724936101522781667380)) (node (lf 113809185431691) (lf 1089973376620331187) (lf 2007253) (lf 3211535)) (node (lf 118208171548823) (lf 1414163272302936090) (lf 6376054815) (lf 3293515)) (node (lf 10551960966121102983190) (lf 118211393151111) (lf 1062978719843958954) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 113262180548666) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128654404575370) (lf 62127843434569) (lf 1693423836756607080)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 14430150809) (lf 3260709)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 1612345848116068390) (lf 3539287)) (node (lf 2214846489) (lf 1908937) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 10403029131) (lf 1753174) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 1728595) (lf 139104664527069)) (node (lf 10403111059) (lf 12282290327) (lf 12765570287405265141786) (lf 3162419)) (node (lf 120407194837147) (lf 1532063) (lf 66527500754985) (lf 3408231)) (node (lf 1482925) (lf 120410282221707) (lf 132507057856721) (lf 138548129792016))) (node (node (node (lf 112711552966797) (lf 128658296356966) (lf 112711552966797) (lf 112711552966797)) (lf 63225878454323) (lf 133605361377491) (lf 1056889)) (node (lf 30238650343447) (lf 101717107974297) (lf 139103053766869) (lf 3375425)) (node (lf 1286173) (lf 47834058006599) (lf 1117020816129196200) (lf 3309933)) (node (lf 126455112851590) (lf 7315529805) (lf 134706483716307) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 136350046027806) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 12322848423038629232654) (lf 136905641320629)) (node (lf 113810124955787) (lf 3825639475) (lf 1761367) (lf 3391773)) (node (lf 118208171532435) (lf 12685107355) (lf 194620672491619) (lf 3440975)) (node (lf 10805829787) (lf 1035941177416278150) (lf 62129722712141) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 128655343566906) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 12396576851988690042896) (lf 16712114409)) (node (lf 7674638256168252850312) (lf 31339772796967) (lf 16711852185) (lf 3211559)) (node (lf 50029859676187) (lf 8389107741) (lf 128108608413863) (lf 3473755)) (node (lf 2214797329) (lf 58829979623499) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 11476787339) (lf 1785946) (lf 11476787339) (lf 11476787339)) (lf 20267221006) (lf 63228026216531) (lf 139104597410012)) (node (lf 14161240211) (lf 66524279136309) (lf 120410684874907) (lf 3408183)) (node (lf 120407060603019) (lf 175930450870328) (lf 13282196222757367775272) (lf 3178857)) (node (lf 6912548903) (lf 129206509461643) (lf 132506990739664) (lf 113259898847256))) (node (node (node (lf 2080514063) (lf 131957099724906) (lf 2080514063) (lf 2080514063)) (lf 63225878437907) (lf 981902380739747986) (lf 3195139)) (node (lf 30238650327059) (lf 136901614297241) (lf 139103053766813) (lf 3506497)) (node (lf 121508719730843) (lf 47834057990151) (lf 58830516477995) (lf 3408241)) (node (lf 7046897705) (lf 15906480331) (lf 134156727894194) (lf 1277980)))) (node (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 113813078204559) (lf 139104933028021)) (node (lf 927828394254614662) (lf 7852204085) (lf 1540282755446259734) (lf 3473695)) (node (lf 118209782145159) (lf 12550824107) (lf 15705358563) (lf 3244369)) (node (lf 10671579287) (lf 7047094345) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 1138699) (lf 119860592590926) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 132505178595529) (lf 2072701)) (node (lf 3422740499) (lf 1396146674501828646) (lf 136353670561944) (lf 3244331)) (node (lf 32437673615371) (lf 103916399599773) (lf 1044962122311188646) (lf 3293533)) (node (lf 88521357598865) (lf 58829979607051) (lf 1080994218401956012) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 12470404365078758055954) (lf 1139544861982818492)) (node (lf 117108525670547) (lf 66524279136297) (lf 120960977551514) (lf 3359035)) (node (lf 120409073901723) (lf 630857) (lf 132506789404841) (lf 3359083)) (node (lf 6912532487) (lf 1053955576194228362) (lf 1085497268139327664) (lf 126454038577176))) (node (node (node (lf 43432789794827) (lf 136355548954736) (lf 43432789794827) (lf 43432789794827)) (lf 100617462112403) (lf 6241820755) (lf 3293443)) (node (lf 47830836371463) (lf 1116994424628740264) (lf 995415378645057692) (lf 3227973)) (node (lf 8117414157133615939724) (lf 12027736546106405347334) (lf 1630361895557480490) (lf 3359091)) (node (lf 11342766217) (lf 14027432077) (lf 2007157) (lf 136349911810076))))) (node (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 1695823) (lf 68727597867093)) (node (lf 5301854223) (lf 133602945163411) (lf 16443416787) (lf 3514795)) (node (lf 100615582834835) (lf 32439015923739) (lf 6376087631) (lf 3342663)) (node (lf 18144022454287) (lf 127008023060679) (lf 129758144512170) (lf 3228021))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 113813011087502) (lf 1135043461982617780)) (node (lf 114910844559501) (lf 16443154611) (lf 118211661586583) (lf 3178789)) (node (lf 10268893321) (lf 4094124077) (lf 57731273252903) (lf 3424599)) (node (lf 18144022470673) (lf 1712329) (lf 132507057873101) (lf 3539325))) (node (node (node (lf 5033385995) (lf 136353267253326) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 1080978823360118984) (lf 14020102025498824900668)) (node (lf 10403094675) (lf 12416639143) (lf 12765570287955625001034) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 851282596235411612) (lf 62129454243913) (lf 3309923)) (node (lf 160532187676712) (lf 129206509478091) (lf 1657395039200706664) (lf 128652524994576))) (node (node (node (lf 112710479093899) (lf 1982578) (lf 112710479093899) (lf 112710479093899)) (lf 1466419) (lf 133605361361107) (lf 8658067569)) (node (lf 17044108140563) (lf 8120639529) (lf 68725718605853) (lf 3522875)) (node (lf 8043618172539944263818) (lf 1745101) (lf 132506789159081) (lf 3539307)) (node (lf 127005875298439) (lf 6241755211) (lf 1666395641519816754) (lf 138548666662936)))) (node (node (node (node (lf 1543626759) (lf 128653464518686) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 12322848423588720623686) (lf 13724936103172250435636)) (node (lf 87420906365063) (lf 1089971177462849682) (lf 1745045) (lf 3211543)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 6375989279) (lf 3342667)) (node (lf 10551960966121102983182) (lf 127007486173319) (lf 129207784521898) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 119859250413626) (lf 22541666230281) (lf 22541666230281)) (lf 128655344099466) (lf 62127843434513) (lf 13872528070710125199416)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 16711868617) (lf 3309861)) (node (lf 1269787) (lf 68723570860061) (lf 1612345298024710182) (lf 3359067)) (node (lf 2214846481) (lf 1646729) (lf 130307900154029) (lf 3441023))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 50033618231379) (lf 139104664527037)) (node (lf 12013723795) (lf 828762948696850582) (lf 121510733439179) (lf 3277107)) (node (lf 102814874558611) (lf 1499295) (lf 66528037642313) (lf 3424615)) (node (lf 12081004712) (lf 129206375243915) (lf 132507057856689) (lf 85772107743256))) (node (node (node (lf 918828891648401546) (lf 131956831289446) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 120410953375891) (lf 1056881)) (node (lf 47830836387863) (lf 136901614297269) (lf 121510733455517) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 1117024664621220008) (lf 3342701)) (node (lf 1384489) (lf 7315628109) (lf 134706483716275) (lf 113260167282716)))) (node (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 3959775243) (lf 114912858300615) (lf 139104664576213)) (node (lf 113810124955783) (lf 4094074931) (lf 47834326425623) (lf 3359007)) (node (lf 118209782145171) (lf 103916399648939) (lf 194621209362531) (lf 3457359)) (node (lf 10805829783) (lf 1035945575462789254) (lf 62129722712109) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 131953878499386) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 12396716465226405969936) (lf 16712114361)) (node (lf 7674638256168252833928) (lf 31339772796951) (lf 16711753881) (lf 3309863)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 127008828350631) (lf 3490139)) (node (lf 10625473221738958618640) (lf 58829979639883) (lf 139104127393965) (lf 85771570872336))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 20267188238) (lf 50033618214931) (lf 139104597409980)) (node (lf 14161436819) (lf 3825655849) (lf 120960977617098) (lf 3424567)) (node (lf 120409073885339) (lf 1441222253529727008) (lf 13282196226605859799080) (lf 3211625)) (node (lf 56628540153895) (lf 129207314768011) (lf 132506990739632) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 136355146301546) (lf 43432789811215) (lf 43432789811215)) (lf 11289668611578937106450) (lf 1089988771796639890) (lf 3227907)) (node (lf 47830836371475) (lf 136901614280857) (lf 139103053717661) (lf 3522881)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 1630362445917470794) (lf 3457393)) (node (lf 10920940896786378440712) (lf 13758980237) (lf 134156727763122) (lf 126454307012636)))) (node (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 10994736881380184383498) (lf 114363102478534) (lf 139104664330421)) (node (lf 1187857) (lf 7852236853) (lf 12617996332616565440534) (lf 3490079)) (node (lf 7896026202252887867526) (lf 12550758555) (lf 16242229475) (lf 3342673)) (node (lf 10671579279) (lf 14027399367) (lf 13429734148749316948012) (lf 3375485))) (node (node (node (lf 1812062219) (lf 1687630) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 114912858284177) (lf 68727329366109)) (node (lf 5570224147) (lf 1396146674501828630) (lf 1794139) (lf 3309867)) (node (lf 50029859659787) (lf 139100906021037) (lf 127558852591782) (lf 3318163)) (node (lf 88521223381137) (lf 12175256455500821782538) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 7453250302387237781643) (lf 138553095848026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318323159184) (lf 12470512451469814947858) (lf 1139544861982818492)) (node (lf 99516339658901) (lf 66524279136281) (lf 120410617757850) (lf 3391803)) (node (lf 120409073868947) (lf 696393) (lf 136904835915977) (lf 3391851)) (node (lf 10847144912192706764806) (lf 1053962173263995018) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 5301723147) (lf 138554572243056) (lf 5301723147) (lf 5301723147)) (lf 133602945179827) (lf 7852433491) (lf 3326211)) (node (lf 47832447049751) (lf 1531963) (lf 1135028616763703452) (lf 3293509)) (node (lf 8117414155484147122316) (lf 12027736550504451858438) (lf 130307900334283) (lf 3391859)) (node (lf 15637749927) (lf 15906611405) (lf 68727597867123) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x108a442c3a706d1 0x14a2443c427073e 0x1eac3a5488986d6 0x1a5e3d586969117) (w 0x1e54362488d8dda 0x21842a28868911f 0x224e3d586ec9123 0x63244ac88d06b1)) (q (w 0x15404c48978282 0x226e21d84229133 0x1bd237bc6890ded 0x1bd634f835b0d0e) (w 0x1bc43c9c7950f25 0x227e1ad862f113b 0x14e2450c1411061 0x12c41b448a38a36))) (q (q (w 0x229e3d586c0914b 0x198a454c5450c59 0x22b634388ab8f66 0x22c60c888af8d3e) (w 0x22ce34587a90cc5 0x1eac3c848b58f22 0x1b763d586dc916f 0x71c37f873f0d5d)) (q (w 0x22d431848b986c2 0x1d4634287509177 0x22d445448bd8a5e 0x1b0644986c0917f) (w 0x22dc36948c186b6 0x230e1e884d6916f 0x2212462c1ff0add 0x232621288c787e2)))) (q (q (q (w 0x1ea4465c7ab0ee5 0x23362a286630b96 0x233e21d843f06d1 0x1e5a468c3c906d1) (w 0x1a2435047978d0e 0x1aac3c7876a8d43 0x94a469c1c70b42 0x229c3b948d583b6)) (q (w 0x198c34487b491af 0x1b1c3bc869c91b3 0x2306460825291b7 0x109246ec3290ff5) (w 0x141442a48df86d6 0x5040c748e1909a 0x2326464842691c7 0x239642a85091015))) (q (q (w 0x1f0a473c21904a9 0xa2400548e9835e 0x1a9c3cd86cc91d7 0xaf2366c1c704f2) (w 0x14d42b648ed85b6 0xcac1aa45358746 0x1d2e465874a91df 0xe54478c43906d1)) (q (w 0x236c0c748f3873e 0x23de150828a91eb 0x175247cc6dd0dd9 0x120c46348fb8b4a) (w 0x1bf63c786fc91fb 0x13a447fc3610e76 0x240e30885f69203 0x1e7a482c5a50b09))))) (q (q (q (q (w 0xbc4096468b8d16 0x24263bc8716920f 0x1b2438cc7410e31 0x1a0e34186d68d93) (w 0x242e3d087a30ddd 0x1b92397c7ab0e5d 0x1e8c36f490d8d0e 0x1cda488c699121f)) (q (w 0x19a4435490d921a 0x24561c5841e9227 0x1b6a3d7c7af0cc5 0xf1426e48d991b2) (w 0x12b4452491789e2 0x246634286c6914b 0x20fa48dc6f304ae 0x213248ec00b012a))) (q (q (w 0x229c3cf491f8a16 0x59c00481649243 0x59e3d586d282cb 0x18c2369c8b70581) (w 0x59c37647978f2e 0xc2a492c2c11247 0x1e54393492784ce 0x127434dc69b0e4f)) (q (w 0x172c344877a9253 0x1b1c3bc87b09257 0x24b612b86c78cc6 0x95c497c6890d95) (w 0x1e5e3cb872a9263 0xda238ac7270e29 0x1e8c3d0493389e2 0x1a1e343869e926b)))) (q (q (q (w 0x208434fc2db10d1 0x9ec33d86ce926f 0x1bec1b0467b8d5a 0x71c34086b09273) (w 0x1ac61e984dc8d03 0x1b5249dc50d1015 0x18442fa493d921e 0x250648d8358927f)) (q (w 0x1c944a1c7a30e61 0x2516484869c8e4b 0x21a24a3c66510d1 0x19b443449498cd6) (w 0x1b5e44786d69297 0x109420f80570131 0x25361e984d6911f 0x1ffa4a7c45510ad))) (q (q (w 0x1ea24a8c32b0652 0x1ea633183591126 0xca43fb4893866a 0x151429649539066) (w 0x1bd637a819092ab 0x21324abc74b0b95 0x144c40749599276 0x2576289886292b7)) (q (w 0x13cc0bc495f90ce 0x95c46d819092c3 0x13e41a2817e92c7 0x1ece3a087b292cb) (w 0x176a4a4c94910c9 0x112a4b3c3a7075a 0x109421383a707e2 0x25ae342877692d3)))))) (q (q (q (q (q (w 0x162c290496d8b96 0x139c42a496f80b6 0x162a4b8c7f510d6 0x17024b9c23d0496) (w 0x1eac3ae497587f6 0x25e61c7842492ef 0x25ee19782190619 0x246e330891b06b5)) (q (w 0x1e024bec44d09bd 0x154056497f8f2a 0x232c3ae4981809e 0x1eae3d5877c8ebb) (w 0x215a4c1c20104bd 0x246a4c2c81f03b6 0x1a2c3be498783b6 0x1e44319468b8c92))) (q (q (w 0x20fc28388548efb 0x262e3cd86709313 0x26360e380030d4e 0x20524c7c2130436) (w 0x1e8c3bf49918bfe 0x264e3d587908eff 0x21da4cac21904b1 0x264440b499785b6)) (q (w 0x95436083589323 0x2666330832b0d83 0x19c633986710005 0x2a339c39f072d) (w 0x22dc319499b82b2 0x19cc211499d8582 0x1e8c3614673884e 0x1f924d0c6df133f)))) (q (q (q (w 0xc324d1c2d905b6 0x86441c48f991f2 0x269e21e8368934b 0x1922344c6890dcd) (w 0x76c29746e78bfe 0x26ae36e879e9353 0x26b602c805b0b1d 0x163a4d7c3d1084d)) (q (w 0x20fa4d8c05500ae 0x26ce48f88e107a2 0x1df24dac2db06b5 0x1514319477d8a8a) (w 0x26e62d28586936f 0x1bca388c8cb0e21 0x143c40546858d0a 0x23941e888cb907e))) (q (q (w 0x26f62fe86549377 0x1962342c6850eed 0x27062fe89bf8646 0x195249ec93d0579) (w 0x9c42f549c38b4a 0x24ce2768932938b 0x247c41f49c789ae 0x27262468622923f)) (q (w 0x272e1ab8923057d 0x71c390879b0d4d 0x27362fe86588e43 0x1d8a4e7c15f09b5) (w 0x274e37189d18ef2 0x275632d82af0ca9 0x15ea4ebc2710615 0x274c18649d98432))))) (q (q (q (q (w 0x277610c857b13b7 0x11da4efc7a30ebd 0x10f421249e1890e 0x27962c8865a93c7) (w 0x15dc3c087950ec1 0x1a2418447818bca 0x27a62ad85d493cf 0x1d7a46bc8d704a9)) (q (w 0x15f412a875f933e 0x101c04b891c933f 0x76c15e49eb9312 0x27be2c885d493db) (w 0x14a24f8c4910cb5 0x1e6c38449f38a86 0x27d61e884de8e13 0x26da4fbc5430c65))) (q (q (w 0x164c32549b78cc2 0x27ee1d0839493f3 0x120c1b449fd8952 0x280623684de93ff) (w 0x1d3a501c5930b91 0xe2c213474f8f2a 0x281602984228f2b 0x281e013802b0951)) (q (w 0xe9c504c48b06d1 0xe0420f4a0b87f2 0x283e1f984da941b 0x17542ec82050ad9) (w 0x284624683688adb 0x136a509c38d0951 0x285e1b48a158916 0xb0436bc6d704a5)))) (q (q (q (w 0x286e1d083689433 0x98a50ec48506d1 0x1372131c2650392 0x1a2c2f442659416) (w 0x1a2e3308271065e 0x19842e5874b0a59 0x287e4e8857a8e97 0x192a46bc8d70b91)) (q (w 0x8642c982551242 0x246412a49218cc2 0x1b2e49586ca9443 0xd84001898b0df5) (w 0x9a4137898c8df7 0x76c4ab852a9257 0xabc31349578a8a 0x255a328c6511317))) (q (q (w 0x14442fa49578cc2 0x2896191865a9447 0xb0a513c48d0ca9 0x1b5e41081db0dae) (w 0x1402514c3a10725 0x109a27fc4ff06ce 0x140604a81a300b6 0x28ae27883cb09b9)) (q (w 0x136c516c4910be5 0xf4420f4a2f88ce 0x28ce1d084a89463 0x248e15f892306b5) (w 0x71a51ac0750f75 0x283c26f467b8cf6 0x1434077818c941f 0x28e63d18698946f))))))) (q (q (q (q (q (q (w 0x6bc1858911031d 0x17fc45d49118656 0x28f64a187ac9477 0x14fa51fc663098e) (w 0xf72520c3a9073e 0x290e26d84d700b6 0x17aa522c3ff0b7d 0x15da183c57d060e)) (q (w 0xe9401d4a478b26 0x15642ed43a5803e 0x1cc651c87309493 0x10d41b086fd0e39) (w 0x115c22786fa886b 0x1c763d886628dfb 0xba41ad47b18ef2 0xedc09a84ca9473))) (q (q (w 0x17541238a449497 0x22b439b4a458bb6 0x1d8c3bc8734915b 0x1cd61db857d098e) (w 0x1d8e1b4846107b5 0x2dc059801b0075 0x29361c584a88037 0x293e2128023111d)) (q (w 0x198a502c05b1409 0x1bac38747ad8f5a 0x294600183c10cfe 0xf1c529c5ab0b09) (w 0x295e13385f694ab 0x1c5a46cc8d9057d 0x295a38bc4150f62 0x22bc0c64a578bfa)))) (q (q (q (w 0x126c34d819094b3 0x24a6494818c94b7 0x29760f1855d0a75 0x1caa52fc1f903d9) (w 0x225a3d9c6630f66 0x1e8c3d64897915e 0x19143d0c7a1115f 0x1c0638083608c8b)) (q (w 0x192a530c0310259 0x1ec43bb4a639216 0x1cae3a0872a8eef 0x198c18786890f69) (w 0x1b6e37c86da8f63 0x1be607982df11b1 0x29962118025083d 0x284c1c68021084d))) (q (q (w 0x29a636d82c294cf 0x29ae20f8a65072d 0x14a2536c0ff0319 0x78c29d4a6f8a8a) (w 0x9fc2fa4a718ac2 0x120c23a4a738c2a 0x14ec015839294eb 0x150253cc53914ef)) (q (w 0x23142a04a7b871e 0x22bc36f48c58a72 0x1952457c30d0dbf 0x5041874a7d8c22) (w 0x2a061e38a6a94ff 0x17da541c1ff0ad5 0x12ea542c61504fe 0x5042654a8785ea))))) (q (q (q (q (w 0x12a408984bc9513 0xd8637f83609517 0x189a37fc5110be5 0x2a362f985fb054e) (w 0x14a429781f30aad 0x1cde3a0873683e7 0xf6a3a0c16109bd 0x3fc15f4a8f800a)) (q (w 0x2a4e037817e9523 0x195236fc6df0615 0x1741ed4a9589da 0x132254bc5870b0a) (w 0x4dc51ec663147a 0x2a6e1b9840e9533 0x2a7618b823d0451 0xd6a54fc5590ba9))) (q (q (w 0x27ac4724aa185b2 0x1946248865093d7 0x22a2551c66f10c9 0x1b44b248a98cd6) (w 0x224e334889280db 0xa33ec67d0005 0x19d4001467f8cfe 0x19de33b80028ceb)) (q (w 0x71a001c6790005 0x1aa40e346798d4e 0x1aa635581c68d4f 0x71a355c6ad038d) (w 0x1ae40fb41c78d5e 0x198e3da866283ef 0x7da34ac7a30d29 0x1e6c3a141f78ef2)))) (q (q (q (w 0x1abe3cd87028d5b 0x1aea359c79b0d65 0x1e7433a46b98f36 0x1a9e3ce86a68ceb) (w 0x19da35dc78f0f0d 0x1e3c35446778f1e 0x1c0e3b887448d53 0x1aaa001c7710005)) (q (w 0x1cfc38646ab8ee2 0x1c8e39f87228e1b 0x19f239ec73f0e79 0x1cfc1b0467d8e7e) (w 0x19fe375867e86c3 0x23ba29ac1ff0a69 0x143453646eb8cd2 0x1d0e02c896e8e7f))) (q (q (w 0x17ca3a2c3b71535 0x740f647718a3a 0x1de61948356803b 0x1e1e23a80d70be9) (w 0x15b23c7c3ff0bb1 0x22cc376479b8b62 0x1dde3bb85c88f3b 0x1b423d1c6850b91)) (q (w 0xcac18547b58cfa 0x25961e684dc91df 0x28b24b7c3c514d5 0x121c2fd4a2d890a) (w 0x25140c74a6d8bea 0x2a6e02b83de928b 0x16fa552c425083e 0x2a9e2ea85db048e)))))) (q (q (q (q (q (w 0x2aa632c824b0b79 0x1bea555c3330d01 0xd621b6c37506da 0x1bfa1bac32b0d0a) (w 0x1e741ad46ff889a 0x2abe5318358955b 0x17ea525c8ad1495 0x19fc3a44ab18a22)) (q (w 0x2ad602a822c9567 0x18ca3d1c7a306b1 0x17da44ec35b113a 0x2ae61338ab7889a) (w 0x104255dc0e50345 0x1de03b842f128a 0x2516133844d1561 0xc32511c2671445))) (q (q (w 0x156452249ab9356 0x17542c88aae948b 0x164c3bb4aaf8ab2 0x1574121825e8eef) (w 0x16c42ea85d90cb6 0x2af61c884a89563 0x109255fc79d06ad 0x2b0602b8005072e)) (q (w 0x2b165358ac387be 0x1702563c3410cb1 0x2b2e2c78ac98482 0x169454b4acd8b0a) (w 0x167c1b0876c959f 0x15dc4e8872895a3 0xedc1b985130932 0x166c45c4ad388aa)))) (q (q (q (w 0x2aa432a459b8b3a 0x186c32a48b98c36 0x2b561e88acc9553 0x172a56bc32b0f51) (w 0x1322342c35b0d0a 0x196a56cc13509ce 0xabc3114adb855e 0x1cce4bf873295bb)) (q (w 0x6040be80c701c5 0x2b8601284a895bf 0x28fa571c5430ba9 0x2b7432d4a3f876e) (w 0xfcc2c24add8caa 0x154e0fa855295cb 0x2b9e27b84f906d1 0x1a043b74ae98cb6))) (q (q (w 0x289e2458a268edf 0x156c29c4aeb95ba 0x14442f34aed870e 0xe8c1cf85d495df) (w 0x17641d485d695e3 0x117c39187468753 0xeb42ea445f8a2e 0x2a3628d8a8c8e47)) (q (w 0x1832579c51b0b09 0x17ca306c633053a 0x78c29f4af588c6 0x2bd630b8af495ef) (w 0x17d2306c60d0c59 0xfd41ee4af98c32 0x18b42a9863095f7 0x1794062845c8aa7))))) (q (q (q (q (w 0xf2c2c240c58bce 0x444254445d8b4e 0x103c02183c295fb 0xfdc0574aff8826) (w 0x2c0e2a285ca9603 0x832582c6810eb5 0xe8c29d420d806e 0xc5432d4b078a82)) (q (w 0x2b8e57185289613 0x2a5a585c64d0be5 0x2c3628d8af307e6 0x2c3e1d383ad11f5) (w 0x11da588c0db01b1 0x28e2589c4dd01aa 0xb9c3754a398dee 0x2c5e1d088a2962b))) (q (q (w 0xd5258cc3730931 0x1824303859b05ce 0x170258dc64b0c92 0x2c762c785850446) (w 0x2c7e1b1855b154d 0x2406a83dd09b9 0xd5a590ca4308ee 0xda24e0c8bb1382)) (q (w 0x13bc1b44b23896a 0xffc5644b2589e6 0x1372564c5850b1e 0xac0f44b27918e) (w 0x2cae2d886549653 0x2ca629d8b290a71 0x2cb62d384430ba9 0x2cbe22c80f7093d)))) (q (q (q (w 0xda2598c5a70b09 0x12ac1b44b338ac6 0x1641144b35895e 0x2cde2c2858f0b5e) (w 0x29e259cc55f0a71 0x2c8a59dc5390742 0xfe44424b23896e 0x2c4e58984d6910b)) (q (w 0x136a59ec32b06ad 0xcac1ac4b3f82a2 0x2d0e13382ce9683 0x2d1630e82ef0c75) (w 0x1962529c3cb14a5 0x2d2630e8b478676 0x2d2e51585ab1611 0x2d363d7897f0bc9))) (q (q (w 0x196a5a7c5430a59 0x2d4e2d68b51868a 0x172a5aac23b04bd 0x14442c3437586ea) (w 0x2c6622a8b1896af 0x11cc2fd47b38f66 0x2d6e12d85dc96b3 0x195a5aec24b0cb1)) (q (w 0xfd426b4b5f8b22 0x13c453e4b6187fe 0x11b45b08b3496c7 0x2d9e1fc836896cb) (w 0x2d8e59a8b6516c5 0x195a5b2c0690159 0x16c453e4b698b66 0x119c4998b6b86d2)))))))) (q (q (q (q (q (q (q (w 0x1e1e3c385f296db 0x14e25b7c2050ad5 0xe845354b718716 0x120c4614b73883e) (w 0x2dde1e28b1296eb 0x8a25bcc3c706d1 0x1c241e04b7b8482 0xa6430743c19272)) (q (w 0x230a384c5e50bd6 0xda25bec491090e 0xd9c5bb48b99172 0x24cc554836896ef) (w 0x2dfe59284dc9553 0x163c5c0c0550845 0x289c25c4b8387aa 0x2dd25c2c5a5161e))) (q (q (w 0xf1c5984b758916 0x2e1e1b284fc9663 0x75e2a681d70a55 0x108a5c4c0ff0321) (w 0x8c0f44b8b8766 0xd843c5860a971b 0x182e1f98a0886c3 0x108a5c7c3ad1189)) (q (w 0xf542114b9180e2 0x2e5630985f29727 0x2e5e239815f09bd 0x175244dc3c71135) (w 0x156448a8b9987ea 0xf1c20f4b9b8872 0x269e21c89a6973b 0xda421e8563154d)))) (q (q (q (w 0x2e8621e8a0c973f 0x17ca540c3631501 0x289c1b44ba388ce 0x176a5d2c5a5161e) (w 0x90c32b4ba78402 0x10925d4c5b30bb2 0x2a6e1c589151536 0x2eae1b183670971)) (q (w 0x1dc624684830ee1 0x2a9a5d6c2a30515 0xecc2134b999732 0x28761f98a1c975f) (w 0x9da45ac8b50c65 0x99c2f542778d9e 0x14a42a18aa68d9f 0x1094211836b078a))) (q (q (w 0x2ece1c784269763 0x2cfa53dc1e714f5 0xe3c29f4b3f88e6 0x120c23c4bb583ce) (w 0x2ee60fc853e976f 0x2eee06a80cd1499 0x2b725c7cb8f0a71 0x2ce25dec3670b62)) (q (w 0xca41864b398706 0x2f061678350977f 0x18ea5e1c3fb06d1 0x10925e2c56105e6) (w 0x115424d4bc7870a 0x2f2e0a481a29793 0x296a5e6c4550931 0x1df252dc0ef08aa))))) (q (q (q (q (w 0x2434186477d9166 0xe845878aa4979f 0xffc32b4bd186c6 0x2f56505865497a7) (w 0x1d925ebc6190cad 0xffc2ea4bd98e32 0x18d432a4bdb86d2 0x290a5eec5b10baa)) (q (w 0x1e2a5efc3690906 0x12343124be18cfa 0x15ba5f1c63b0c4b 0x13225f2c3ad040a) (w 0x1ae410f4be7826e 0xba44144be98cf2 0x2fb628d858e97d7 0x2fbe213843b07bd))) (q (q (w 0x284c1c684831191 0x298e5318b4097e3 0x2fce171833106ad 0x2fd609d813f0cf9) (w 0xb8619282e106ad 0x2fde24684830be5 0x1c45d74bf98a36 0x2fee1518658975f)) (q (w 0x2b225fec04314a1 0x35426b4bff88ba 0x1c9424c4c0189ba 0x80c1d24725899a) (w 0x22721d2c0af0166 0x31c0c0489d8a8a 0xec400d40c782fa 0x196a00dc0b70416)))) (q (q (q (w 0x2b2a601c243048e 0xda2565caf30a36 0x2fe459d8c05875a 0x18542fa4c078a36) (w 0x1bfc5234c098506 0x302e12185d88dff 0x303609a8509031d 0x245c607c38306d1)) (q (w 0x24dc25987da9823 0x83c4d54c1385b2 0x289a60ac58b0c92 0x76c1604c178b22) (w 0x2f0a60dc6db1833 0x30765188585074e 0x2a60fc34b1041 0x1082610c4d9019a))) (q (q (w 0x2b8a611c38d0122 0x28843714ae38ea2 0x10924bdc21912f6 0x136a612c38d0122) (w 0x4740054c279266 0x30ae4ac8c29822e 0x232c4ac8a671841 0x14c26c4a6791ca)) (q (w 0xf4c20f84271416 0x299e5058a669843 0x2e0a616c43d083d 0xe04005836907f6) (w 0x232c2c28959071a 0x2e841b44c2f9376 0x30bc51883fb12ea 0x147c2c2858f0482)))))) (q (q (q (q (q (w 0x2564237846d08c2 0x25d64dd88e51196 0x30c64618a0b1461 0x30ce6188381138d) (w 0x118428f8c2f1839 0x26ec619846f08da 0x30be47288cb12b2 0xa64385c6a90e15)) (q (w 0x1d742e54c33877e 0xe9c212475d8afa 0x150c0e8899c986b 0x27da4cec5390a82) (w 0x281c0b3853f0f22 0x99c067800b057e 0xb7c4ce85210bee 0x123425587db10d2))) (q (q (w 0x3946188661095a 0xe2c6108c2b1042 0x232c4ac8a4d11ca 0x18c40e886d2933b) (w 0xeb4434853f05be 0xf142fe8369166a 0x3943308a010bee 0x33c5dd8c2b1042)) (q (w 0x8400581090fb6 0xe2c610899d1192 0x232c4ac8a4d11ca 0xf14533891493ef) (w 0x148429c83ad06d2 0x30c4610899d13ee 0x232c4ac838b149a 0x299c20f499d91ca)))) (q (q (q (w 0x23944ac8c210952 0x306c3cc49f79196 0x218433085430c66 0x3064430479990d2) (w 0x21a416f80e5133a 0x30846158821166a 0xf1445287db0952 0x256447288cb13ee)) (q (w 0x17fc513886a940f 0x1e442bb86310b22 0x198436c816713a2 0xb7c1d98863140e) (w 0x30ac4108b3510d2 0x22943ed84a91842 0x257c43389f7078a 0x256446588e51862))) (q (q (w 0x2192503c99d10c2 0x15dc4db85910baa 0x1b640b389d10f22 0x1e6450388c71832) (w 0x218c4ce886112be 0xb7c1d980e51862 0x30ac4108b3510d2 0x22943ed84a91842)) (q (w 0x239446589f7078a 0x8400542df92b2 0x2fdc2fd88c9019e 0x12a428e8c2105be) (w 0x239446589591862 0x17f460a42df933a 0x17ec2fb832f0a3a 0x2c0af80d31062))))) (q (q (q (q (w 0xfe45928a050fea 0x135c097886b09c2 0xf145078b61138e 0xe041c6899d0cc2) (w 0x23944ac88cb05be 0xda45ba88e48f33 0x232c16f83810f32 0x1e641b4877112b2)) (q (w 0x232c16f8381133a 0x276c2be477192b2 0x5443fa82190652 0x136c1d98831025e) (w 0x239424584d7139e 0x21843b8895f10c6 0xb7c1c6800b133a 0x1fd23ccc8cb12b2))) (q (q (w 0x13842778649065e 0x136427787f4936f 0x25624edc12f0266 0x153439049f78956) (w 0x14a4062821504da 0x222c3d5830d0616 0x1e9c3cf832f0d12 0x198427789b70fea)) (q (w 0x11ec47284bf1276 0x27dc434894d0bfe 0x21ac3a0883113b6 0x257c3cc83d3138e) (w 0x267443088e510c6 0x232c16f838106d6 0x202c3b8886712b2 0x31646588e516ea)))) (q (q (q (w 0x15361e28bff1185 0x1534431897b10d5 0x26743b8851f138e 0x1c459287f5025e) (w 0x2c0af88310846 0xe3426b83f9140a 0x3141b483c509be 0x239446582df0702)) (q (w 0x23400540c592b2 0x22a44c985e482bf 0x1dfc4de85e485bf 0x11b4433844d0d86) (w 0x15364ac88e5018a 0x2084390c34b1061 0x95c12a81db0432 0x30ca2a6c86b0a9a))) (q (q (w 0x17940ea821b0426 0x95c12a8a470bd6 0x1dcc49789770f56 0x257c2a68a030ef6) (w 0x148c28f8c1d10c6 0x113425f84070cc2 0x10a4038846d10ce 0xe9c1b483fb07c6)) (q (w 0x118446484d5083e 0x3144ac84a111ca 0x24bc12a454d9196 0x162c3bd820f0ee3) (w 0x15042a185210b96 0xfec2a688610a7e 0xe9c00583690046 0x107c03880530852))))))) (q (q (q (q (q (q (w 0x232c33084d51192 0x2394230846d08de 0x153606289590942 0x1e6647289bb09b9) (w 0x10a433086cb04ad 0x74459a83c5083e 0x14e42a08b8f0a86 0x118446588c900e2)) (q (w 0x3144ac84a111ca 0x1ac446546cb8b86 0x2c9a358c54d11ca 0x256447280c508c2) (w 0x255c60f47a78a9a 0x2cd410c88691062 0x107c1d983c5133e 0x218c25088cb0f4e))) (q (q (w 0x1484365886112be 0x256447280c508da 0x22723d3c54d0f32 0x180c380868105d6) (w 0x21a40d582df0c02 0x229459a82130fb6 0x107c1d983c5133e 0x1e9c21484310866)) (q (w 0x1ac400580910f86 0x11bc22688cb0cc2 0x257c43184a110ce 0x202c29086cb10c2) (w 0x256447280c508da 0x2324038854d0f32 0x128447284611196 0x15da16fc0c512b2)))) (q (q (q (w 0x28e43b342eb93de 0x6ac59a88690cc2 0x2c4638c250f86 0x22943ed846f07a6) (w 0x202c23088cb078a 0xbac4ac88e5018a 0x2bb41d6886112be 0x231c431852106d2)) (q (w 0x11b41d989bb078a 0x239423082df10ca 0x6ae06289591196 0x6ac20f8ba111e1) (w 0x232c25082df10ca 0x23944ac80c508c2 0x14bc49887528357 0x108c1b5807103b6))) (q (q (w 0x232c48a8861083e 0x239406281ab099e 0x30bc4ba42df92b2 0x10c6048815e85d7) (w 0x2394062846f1196 0x2834499443392b2 0x3140d584cf1196 0x26622a6c95911ca)) (q (w 0xd2c4188219035e 0x218c03884330f86 0xbac4af82df1042 0x232c48a886108da) (w 0x239406281ab099e 0x202c2a6886b12b2 0x6ac26788cb0846 0x6aa16fc8e5018a))))) (q (q (q (q (w 0x25640628461110a 0x1122062c2df11ca 0x23e41ac41ab87e2 0x2c94499895085bf) (w 0xb644e542eb9312 0xb6449144338cc2 0x1806492835a8a9b 0x2a358c1190015)) (q (w 0x12145b346cb819e 0xa2a3ccc4df09ba 0x1e9e2fd85f3054e 0x191a442c8fd0849) (w 0x11b42fd489d8b32 0x99c13888cb90ce 0x17cc15385fa91cb 0x8cc4c648f188da))) (q (q (w 0x23c414585fa9247 0x19842a648f188da 0x24960ad899a8a9b 0x285a49dc989018a) (w 0xb643004957941e 0x15040ff81e88c03 0xfd421149598a72 0x14624afc8f30ada)) (q (w 0x2f413889759566 0x14bc10c8217001e 0x94c12b82c1057a 0x1bb445381671116) (w 0x25ee0ed866106b6 0xc324c9c21904a5 0xd624ccc2531342 0x20824cdc3290366)))) (q (q (q (w 0x11c4588499d9826 0x9c40da88670fb6 0x267415e891b04ce 0x1a0c376899b0fea) (w 0x198412b86c5114e 0xd34418834f1042 0x67c03888e1022a 0x3144c480930f86)) (q (w 0x21944b68782933f 0x2e7421c85eb0852 0x219c290836904e2 0x11342388543075a) (w 0x293429f84830a22 0x76c430838b12b2 0x2624330899f03a2 0xd34418834f1042))) (q (q (w 0x23840628115000e 0x257c44888648f07 0x12b425988a50a5a 0x6c437687db1116) (w 0x1c330897b06aa 0x26741b5832903b6 0x21843fa84a91466 0x68c5dd814901aa)) (q (w 0x23844c481150f06 0xd34418834f1042 0x2814005452d818a 0x2a3c1c441184a) (w 0x25b62128a05071a 0x25ea4cfc4831425 0xdac3fa81b3133a 0x267c00585010296)))))) (q (q (q (q (q (w 0x1e0c3e1843906d2 0xd34418834f1042 0x3140d1896d074e 0x23844c4852d13d6) (w 0x25ec0d887da8f07 0x1d2c448899d0966 0x14040a5836b0fea 0x25b4214834d1062)) (q (w 0x262429689eb0346 0x20840ed852311c2 0x1e0c43280c5069e 0x1d2c1c588608e97) (w 0x3145f8800b0a02 0x14b44f588e11312 0x1d2e47084a50a03 0x6d43c1c4410f85))) (q (q (w 0x1bdc2e5835b10ca 0x15f43b389df0eea 0x256429f85110a86 0x28640e881db10c2) (w 0xecc1ea88630432 0x1d2c21284270852 0x43400587db05b2 0x27ac28080e50232)) (q (w 0xd3441088310a5a 0x19844c488e1069e 0xecc3ae4501818a 0x24c220842710ca) (w 0x14b621480c50cc2 0x25dc12a8baf0af9 0x6d41ad86ed114e 0x14442a1852d0f86)))) (q (q (q (w 0x1d2e33085410a7e 0x105c08f80cd0f31 0x109a08fc38f0716 0x218c1e887990336) (w 0x1404062811f0e96 0x2eca08fc1211482 0x56c0ac800b012e 0x66e06283d10f32)) (q (w 0xe3c20d89250345 0x218c062811f0e96 0x47e2808a410336 0xe3c20b89250f31) (w 0x2a20bc501018a 0x10640d1810b020a 0x1404062879907a6 0xca447c899a8837))) (q (q (w 0x5740a688310fea 0x1d2e0628661025e 0x106c3ed82d9023d 0x150c29687c30e96) (w 0x105c2a0853f0a22 0x2184520819b10c6 0x74428082b303b6 0x105e1a780c4823f)) (q (w 0x864296c34d1061 0x47c520819b10c6 0x21840e88501018a 0x47e20b882103b6) (w 0xffc0cdc46906d1 0x162c26e84df0706 0x86443183d11462 0x2c1c499474b841e))))) (q (q (q (q (w 0xcac288817b10d6 0x9c418485eb0646 0x113423980cb10ce 0x14442be475d8a02) (w 0x107443185410eeb 0x1d7426f83b307a2 0x1dfc376899b0fea 0x1b0c453890f13be)) (q (w 0xd34418874b04aa 0x24c04b87c3123a 0x1404062866100e2 0x76c43081d1080e) (w 0x107608f84171042 0x6c443382710865 0x12443fa89510bee 0x1f6c26d8c27164a))) (q (q (w 0xda408280cf01a2 0xf141e988310016 0xd34072838f0706 0x10740d184250846) (w 0x76c4308501018a 0x34608f84171042 0x344492809712f1 0x3140ed8861023e)) (q (w 0x34620b88210a02 0xf4443182191331 0xca409780d114ca 0x574418814d0fea) (w 0x47e0628501124a 0xb5c1b5897b10c1 0x163c0e384270a36 0x218c33e886707a2)))) (q (q (q (w 0x85c137826904e2 0xc2c10782190422 0x1bb445386dd04a6 0x218a20ec66106b2) (w 0xda44cc821916ea 0x6cc3e1843b087e 0x25c194811f083a 0x249441887f5001a)) (q (w 0x314097815d029a 0x34420b88210a02 0x1f6c25b841a823f 0x105c410893705b2) (w 0x1c455d415d823e 0x229c0b382570582 0x2c08580e28837 0x32c24482b10346))) (q (q (w 0x5ec32c83d30832 0x1fd427a84db09ba 0x1bac191832910d6 0x57420d86ed06aa) (w 0x208428080c50cc2 0x57608f80d1082e 0x25c01c825d0169 0x38c0e7806f0b7a)) (q (w 0xac4126800b06d2 0xf441e980cb0912 0x5ec0be86590cb6 0x245c27a84db09ba) (w 0xc8c194886b0fea 0x31433083550dd6 0x1be0ae811f0a02 0x42c08283d30015))))))))) (q (q (q (q (q (q (q (q (w 0x140406281a30846 0xf1427984dc8217 0x1f0c4cd87f51646 0xb643ed810b0126) (w 0x314330806f126e 0x47c20b88210a02 0x42c3ed406f82ba 0x106c12b82d900e2)) (q (w 0x31403786ed114e 0x47c06884171042 0x3141a6883102ba 0x346519895680df) (w 0x22c005810b88de 0x3140d0891f011e 0x113428889c4823f 0x280426f858f10ce))) (q (q (w 0xeb43b1415d923e 0x26c01284a90a7e 0x218c0ae80570796 0x1eac12a820f0432) (w 0x7443768861114e 0x6d448d835b130e 0x208448f866105b2 0x1c41a68831069e)) (q (w 0x47c3e180c50342 0x14442a08860882f 0x1eac20d85eb03b6 0x27344354419818a) (w 0x18c419182eb0837 0x1bb43c883550dd6 0x219c43482710832 0x1134236899d0966)))) (q (q (q (w 0x9445284a906c6 0x208448f86610046 0x6841a68831069e 0x1bc20b87db018a) (w 0x12c459244198a02 0x19844cd87f50867 0x3141a68831123e 0x57410c88628e97)) (q (w 0x229c3d582550ebb 0x15426e874b0dda 0x1f6c20c809b00ae 0x1c408f87c3082e) (w 0x1bc1a788210a02 0x47e062834d1062 0xf5c0ae820f0dad 0x2564430851310c6))) (q (q (w 0x1b543bf85eb0a22 0x129c4338271057e 0xd34418844d08da 0x46408a800b01ca) (w 0x247c08687db05b2 0x576062834f1042 0xbac430838712b1 0x243c2be83090a26)) (q (w 0xafc36c86d513a2 0x247c433852104e2 0x218c10c834f1042 0x105e062834d1062) (w 0x19f40e3832706a9 0x74c0ec826f04d2 0x1bdc36d82c1057e 0x23c4288857d0ece))))) (q (q (q (q (w 0xf5c4318219082e 0x57426f84db0766 0x1f6c00582d9007a 0x39408c810d022a) (w 0x1404330811f0346 0x1bc1a78821123e 0x47e062834d1062 0x14bc3a986f706a9)) (q (w 0xc2a0aec1db0cc2 0x57428888e5127a 0xe444ce886103b6 0x208448f84a906d6) (w 0x21841c8854082bb 0xaf220bc1d103b6 0x17ac2888417133a 0xc2c370868312fe))) (q (q (w 0x1134236886704e2 0x6743fa832902ba 0x47c097814d1276 0xd3c1a688211062) (w 0x1bc48f8501018a 0x47e1ff85c080df 0x5762c78b7b0b09 0x15020cec75f0af5)) (q (w 0xe7c3cc44198716 0x2562253c4270846 0x7544c645018716 0x65406241dd83ba) (w 0xffc27e46d580de 0x18ea36bc6590cae 0x162a370c291054e 0x1ba3a5c3b30b22)))) (q (q (q (w 0x1d8e0628753832e 0x129a472c2b31339 0x2fc400588f987a6 0x19e248dc0d108de) (w 0xd3c410491d8d72 0x17a249ec0c51277 0x198430049578efe 0x24bc129496d834a)) (q (w 0x1bc072896c92f7 0x4343ed893d03b6 0x9c415e496d818a 0x152401781f6930f) (w 0x9a434686790112 0x20c433a86710422 0x94c12b82bd0082 0x1bb437988a702ce))) (q (q (w 0x18041ad80e901e2 0x6940c1866105b2 0x76c1a6840700de 0x40c160402f818a) (w 0x19f40e3868f05ae 0x1cc13782690cea 0x95c1858211042e 0x229c0b386dd04a6)) (q (w 0xca44cd81370dda 0x60c33088310fea 0x6f43e18855018a 0x246c01787db0372) (w 0x24f424a806f03b6 0x31436a896d069a 0x1d8c47e8a4c805f 0x21841c58795084a)))))) (q (q (q (q (q (w 0x2214526402f805e 0x2322078c38b0f2a 0x23020fbc4830942 0x1f6c43182d90432) (w 0x257c21184b3078e 0x694330836911e6 0x2fc4017886500de 0x21840ed834d1062)) (q (w 0x12a41a7882101e2 0xbe06281f71466 0x9c428885f910cd 0x222c15e852f04ce) (w 0x21aa2fcc1db02ce 0xd5c191832b0cb2 0x12344d185f90dda 0xbc24584ad0956))) (q (q (w 0x19840fb84a906d6 0xd3c410806f034a 0x3c4430834d1062 0x3140378197018a) (w 0x229c4c98862805f 0x147c37681db08ba 0x21a45578b4110c2 0x21ac3fa868b0bfe)) (q (w 0x24cc1758b2506d2 0x262403781a50cc2 0x1384433834f1042 0x65e062834d1062) (w 0x1eac129820f0eb9 0x1bc0ca8989114e 0x17e6062834f1042 0x314300c34f1339)))) (q (q (q (w 0x144429d88608d1f 0x1b562f581d103b6 0xd6c37687ab0bf2 0x9c40cb83ad0d1e) (w 0x118413288651062 0x137426f8867089a 0x26240d286611402 0x20840378195069a)) (q (w 0x65e062802f069e 0x59c3d586d50579 0x1984347835b0dda 0x20c4138806f034a) (w 0x3141a78821069a 0x2d04191841a82cf 0x1dfc37683090bd2 0x94c36188a7121e))) (q (q (w 0x148443184170432 0xda41e683cb0016 0x6943308167075a 0x9c42678461089a) (w 0x11b4433834d1062 0x2624037819501a2 0x996062834f1042 0x14520cbc02f032e)) (q (w 0x248435685eb03b6 0x10b449c87ab0bf2 0x1a2c30286ed0816 0xd643fa83e306ea) (w 0xbac592836910d6 0x150c1d684e11266 0x9940b3827109ba 0x219c0cb8831107e))))) (q (q (q (q (w 0x344226846d08c2 0xd3c1a681951042 0x1bc0d280c50cc2 0x42a0b3c02f1312) (w 0x3140b3810b82b2 0x3143a9802f1312 0x12a401289fa805f 0x8c012854082cf)) (q (w 0x3140cc802e832f 0x13d426e402f80de 0x121426e4265829a 0x129a175c74108ee) (w 0xbc470891f1366 0x9a42cb898c86eb 0x24ea134c03f0182 0x69406286611542))) (q (q (w 0x27942bd440b80de 0x86420586ed12ee 0x1f6c1d983d110c6 0x21ac0dc84f504ca) (w 0x314194832b0fea 0xbc470891f00de 0x10a45c5440b8646 0x2494006841c882f)) (q (w 0x1c44318375025e 0x31412982570432 0x229c01788e1123e 0x1bc0d283590dda) (w 0x15ea20dc6610816 0x954184830d04d2 0x86445386dd12ee 0x218c37681d903a6)))) (q (q (q (w 0xdd41ac841b0766 0x20840cc8195094e 0x1bc0d280c50cc2 0x102c01788e1123e) (w 0x11da134c0c5069e 0x9a4296440b890a 0x2182134c865018a 0x1bb41ac441b83b6)) (q (w 0x69420ec3090dba 0x32c549452d84e2 0x136c32d89e10b66 0x1fc40dd84f50cb2) (w 0xc8c195832910a6 0x2a4a065c8510a5a 0x121c30c85b301c6 0x196426d865b167e))) (q (q (w 0x1fc40dc81bb09ea 0xd62243c3230652 0x14b603781a50cc2 0x2c2f4c38513c5) (w 0x17ec517847306d2 0xc242be82670a22 0x14b437686dd12ee 0xdd442782190196)) (q (w 0x129c1d983c507a6 0x20c41a7881d0332 0x9a448f8195069a 0x314037802f11c2) (w 0x121c429452d8cc2 0x864065852d0656 0xdd41e283d3109e 0x9a4330881d094e))))))) (q (q (q (q (q (q (w 0x20c40cc834f123e 0x3140378195069a 0x309a065c02f11c2 0x136a243c36908ce) (w 0x2bc4239851d1616 0x17a4212800b1822 0xdd42438365087a 0x9a425383d3078a)) (q (w 0x31403781950332 0x14b6017891f11c2 0x10f455383a30849 0xda42338a148bf3) (w 0x129c1e2852d0bf2 0x6641ba891f04d2 0x314470806f032a 0x198420e402f805e))) (q (q (w 0xdd44318219034a 0x9c403781950332 0xd34418802f10ce 0x656062834f1042) (w 0x6e43ed80f30a99 0x9c40ca83290fea 0x32c410802f10ce 0x3141a7834d1062)) (q (w 0x14ea017c06f034a 0x144c42c406f8ab2 0x32e1d18396818b 0x179a0cac3a1072d) (w 0x158c2ea41998a26 0x133c59a878684d3 0xc74188858f0cb2 0xdd630885f30bea)))) (q (q (q (w 0x23dc1cbcc050c75 0x17cc06b8375083b 0xa2a1bac6110bea 0xfcc151858d062e) (w 0xc5e2d586550cae 0x35c18b8bf706e9 0xc5e30885f50be6 0x72410085db0b81)) (q (w 0x231c1d6863b05f6 0x161c2c78b2306d2 0xc5c20e831d1812 0x2fdc2fa85f301ae) (w 0x161c1fa858e86eb 0x25642508392883b 0x8a2296c0051706 0x35c18e828b039a))) (q (q (w 0xfec2d3856b0a5a 0xc7414581cb06c6 0x8a2296c0d7083a 0x18ec2968585079e) (w 0xc7414588f7039a 0x17cc06b8375083a 0x21c3dc43758bea 0x1d43df452d80f2)) (q (w 0x104a296c52d100a 0x1b1c12c454d86e6 0x17e604388b08b1b 0x126a302c41b1041) (w 0x3b437a466181fe 0x1a3e2d485868d17 0x1b0e0d280b711d1 0x1b1e334866f10fd))))) (q (q (q (q (w 0xcac36ac9e70cc5 0x134424284788de7 0x16fe1fd85be8deb 0xe4a3a9c5d70bb6) (w 0x146c2a0475d960e 0x1eae28d853a8ec7 0x188a3dcc36b0a81 0x2d7432a47bf93e2)) (q (w 0x213e2d685868fe3 0x175a310c7bf0c41 0x1d2428b47bf8b4a 0x22161db840e90a7) (w 0x195a445c47113f9 0x144c41148a78c22 0x16f61ff85bc9183 0x203a470c5fd156d))) (q (q (w 0x16f432c48f38b26 0x9040e745bd8cae 0xfe449984fc91fb 0x2a0a48dc49115ce) (w 0x247e312863b075a 0xf5c490c15509b9 0x257e048800a927b 0x25b615582a10be9)) (q (w 0x73a4c4c5450b8d 0x268612d899984ba 0x270a357c6af0cf1 0x196a4d9c5a515b6) (w 0x175a48dc6571236 0x16c0b149b78ab2 0x187419d86569377 0x271610085dc937b)))) (q (q (q (w 0x1e724e5c565174d 0x169432b479d805e 0x278e30e865493b7 0xda24f2c3b70995) (w 0x55c26d49e7888a 0x27be1a1865893d7 0x15ba4f8cb3514e9 0x82631c8209075a)) (q (w 0x2c5a4fbc2190af1 0x15bc59449fb875a 0x1741144a078392 0x285612181ce941b) (w 0x285e1c9800708e9 0x28662fa827f06e9 0x21aa51cc3d10845 0xd1432f4947928e))) (q (q (w 0x22f438e4a6795ce 0x1cdc5f348bd8a26 0x15943a94a83889a 0xd2c1a788028ea7) (w 0x23a6474880a9527 0x162a553c5ab0cb5 0x206a557c3f107f6 0x187c1b44ab3810e)) (q (w 0x19641fd8a108c3f 0x28461d38a0b1236 0x2a5237ac0d50de9 0x19a45a04a958c2e) (w 0x2a262848a88956f 0x9a2501c6671405 0x19943734abb887a 0x27e633389f88dcf)))))) (q (q (q (q (q (w 0x2f22330c50d0cc1 0x141c3a24adb8a0a 0x2b662848ad88e8b 0x2c62471c50911c5) (w 0x14345974aed8a0e 0x2c5e1d38bd09617 0x2e2258cc66517e5 0x19ac4c4450d8a1a)) (q (w 0x1ece28387b29313 0x22fa3a9c1c90ea5 0x199451d48bf8cd6 0x1cd628387349477) (w 0x1da4b7c36312dd 0x141439240778a1e 0x296e2848a5a8e4b 0x2a82593c5051799))) (q (q (w 0x141c51f4aa18cde 0x2b5e3348ad6947f 0x2b4a379c6690de5 0x13c45a54ad38a16) (w 0x2c0e3358b02965f 0x2d0653686270be9 0x58a570c02115c1 0x1e5a5a5c005000e)) (q (w 0x29da3cbcb270bfe 0x14aa53bc8a30a36 0xf442534b5d8a26 0x2dee1f883da96cf) (w 0x108c1b583b30e49 0x14ec583856e8e4b 0x21cc2a288829713 0x121c4998964974f)))) (q (q (q (w 0x161c506858492cb 0x2c165828554941b 0x20fa5d7c2af0c75 0x17025d9c7c3085e) (w 0x21da5e4c587083a 0x15025e6c86d0a8a 0xf54339475d8eba 0x2b6c4264bd1800a)) (q (w 0x15f25f9c86710aa 0xec401d4bff876e 0x16cc3108b688763 0x1ba635586e896d3) (w 0x1372602c5450c5d 0xf5c3a04c1182ae 0x304e31086568e83 0x305625483a11411))) (q (q (w 0x1b9a60cc3b309bd 0x19223d0c6650f42 0x1e7c470c4c911c2 0x306e45588b30e6e) (w 0xafa60ec3731009 0xbcc0e74c1f84e2 0x17450042f385de 0x76c4984c2b80b2)) (q (w 0x21040ed881a9263 0x30c609987f2985f 0x27da619c18f11c6 0x239a3afc2530ebe) (w 0x2ca20cec219033a 0x184431d4c378ab2 0x20fc1db88549873 0x30c60a08c309877))))) (q (q (q (q (w 0xaf436c89191325 0x1f5a36cc1db04e2 0x20923ebc0ff01da 0x20724c9c8190432) (w 0x1f5e3eb87d301de 0x207612a88db11c5 0x1b2612a86c90821 0x207261ec3b30af5)) (q (w 0x25ec331481d80ea 0x21c261fc1db12f7 0x176a620c82903b6 0x11b40684c438882) (w 0x28041d6860a81a3 0x1c72622c46d09b6 0x21c20a4c478cce 0x3fc1604c4986e6))) (q (q (w 0x94c02089229897 0x17f45114c4d84ae 0x1d3c31788ed0a56 0x213a511c7930d06) (w 0x9bc161484f8446 0x100e20185c084df 0x313e489861d1295 0x2b62628c087107d)) (q (w 0x1ac27d47318e62 0x2fca629c17b02ee 0x76c4364c558e56 0x315e12b88e7104a) (w 0x98262cc6eb10f1 0x164c4fb4c5b8402 0x317e004828a98bb 0x2cc057820304c1)))) (q (q (q (w 0x318616d8aac8407 0x2ca5e7cbcf0995 0x5f2631c24d048e 0x1d40c74c6589c2) (w 0x19a43254c678282 0x207610c881c98d3 0x2aaa2cfc76d0b3d 0x10410f4aab8662)) (q (w 0x77a635c25304ae 0x31b612982550022 0xb5616e82d50d01 0x18ae2e3862b0c8d) (w 0x1ace33c86b318d9 0x31b619f833b039d 0x25e24e7c473139d 0x1c45c54c6f8122))) (q (q (w 0x31c64e885789717 0x2992639c3d11801 0xf4c2114c7587a2 0x4f43384c77811a) (w 0x31ee2ac863a98f3 0x169c63ec3c70b15 0x17ec536847498ff 0x24d44a188e09903)) (q (w 0x320e07d867091c3 0x2c8a642c55d0f7d 0xea44994c8787fe 0x322e21f8bc69913) (w 0x145223fc47f0c1d 0x17f44e1460f8e92 0x323e2478180991b 0x1b7a648c6110cb1)))))))) (q (q (q (q (q (q (q (w 0x14444fb4c9384e2 0x14bc1cd8556992b 0x117460345578a56 0x74c15e4c078a36) (w 0x62c16142dd85ba 0x4e463c4c9784b2 0x320e07a8c8298f3 0x85c0ec81d31255)) (q (w 0x86436a4c998422 0x326e30d89a68dab 0x11fe2f3847f0bd5 0x1a04356878d0a2a) (w 0x146c18b4c9d8cf2 0x32862cb89f6993f 0x179a520ca4113d1 0x1d1c0e385150c06))) (q (q (w 0x20403d867c8c07 0x329610882529947 0x1962653c0d70515 0xe742aa4ca98c2e) (w 0x155611b85c90b8e 0xda2655c5a50bb1 0x1f5c4034cad93f6 0x32c646d8254995f)) (q (w 0x129a659c51b0eb9 0x32d62c789b100b2 0x162a5d1c6131745 0x2cca65bc23b048e) (w 0x16d62ec85db0b6a 0x16d44f3c44313cd 0x2cce10c83088b6b 0x2b5a65cc25b039d)))) (q (q (q (w 0x1a40594ad7805e 0xaac15486569977 0x32f628985ea8557 0x32fe27083230cbd) (w 0x2dbe61c83ad16dd 0x30e464883ad15cd 0x95c0e882ce9983 0x9fc57c4cc381ca)) (q (w 0x27a2662c51b15f3 0x1dbc2d149e9888a 0x331e1d984208edf 0x11fa664c3a71235) (w 0x16f2665c2750f1a 0x27a457445bd8c3a 0x1eb44ef857c999b 0x1d6c2ab4ccf8a26))) (q (q (w 0xedc4ec4cd18d02 0x2b0e58b8ac293b3 0x952669cb8b0af5 0xb6c3f54cd580f2) (w 0x9ee3da827a99af 0x51a3dac55d1885 0x9ea0a3c6770d26 0xdac210427b8182)) (q (w 0xcde37483368d27 0x162a0bfc04f02fd 0xdcc4d445af8b5e 0x336616986788dd3) (w 0x336e1258243136d 0x12ea66ec08117e9 0x337e31d848b075a 0x11042b2825d0bb5))))) (q (q (q (q (w 0x2ace559880099c3 0x1f4e4d18beb0fa5 0x12543eb80f30fa1 0x338e043819097d7) (w 0x31f2672c6110f0d 0x2de42c24c7d8b56 0x33a61f38a5099cf 0x2ca2496c1db1259)) (q (w 0xdcc45e4ceb83f2 0xb6c3dd4ced83b6 0xb6c55f4cef8f96 0x1742c08afa99e3) (w 0x2bee1fc84488b03 0x20523b4c6710ed1 0x1ba2678c80119e2 0x99c36f4cf38a22))) (q (q (w 0x33de182825499eb 0x212e42580ff103d 0x5f265dc25b1975 0x1c0b54cf980d2) (w 0x110465d4cfb800a 0x33e61a28cf89977 0x5ea67ec0df0259 0x21da67fc0df0686)) (q (w 0x7e405a49a5934a 0x31863368c609a03 0x310a3dac25d0f69 0x2a681c25d0ace) (w 0x2ba682c153029e 0x19bc3d44d0780c2 0x1ee628887b89a13 0x342e42185931089)))) (q (q (q (w 0x1ff2686ca0b02f1 0xb6c4234cd799ae 0x158431d4d0f9036 0xd0c0e742f985f2) (w 0x196a689c3451a23 0x11542f54d1589ea 0xe46834d1784e2 0x760fe801c9a33)) (q (w 0x7f61a4824902f1 0x346e0a181450cf9 0x1bea68ec0710841 0x86453f46fb88a2) (w 0x2b6c0c284c894ff 0xef42664d1f88aa 0x8ec0e74d21827e 0x2d72692c2051a47))) (q (q (w 0x13142f54d2783b6 0xedc09a8076898b 0x34a60f48b8880ef 0x34ae41b821910e9) (w 0x34b641d88e3102d 0x235e107859111ad 0x21ba697c1a70fe9 0x9045794d3186e6)) (q (w 0x1e43e0424197da 0x342c42447c1907a 0x2124685864a9a67 0x34d61e8815c9a17) (w 0x12ea69bcbf70f0d 0x15a661c8bf70ad2 0x283252dc07514b5 0x26c45e84d398b4a)))))) (q (q (q (q (q (w 0x137c2f88ac89a77 0xfcc02f4d3d89ba 0x34b6696885e9a7f 0x350641d814110bd) (w 0x13626a1c3670979 0xe2c5c74d4582aa 0x20ec10c88789a8f 0x352e113858e9a93)) (q (w 0x353625483a10979 0xa601484a51451 0x28a63f68135105d 0x19126a7c02b03d9) (w 0x81429d46458b26 0x23d412a4d5183c6 0xf2c5648b1291eb 0x56c0684d5386ce))) (q (q (w 0x2cc1d5803a9aab 0x82c1d8403b815a 0xec612684028757 0x1532201c2b317d5) (w 0x141c442454d8a16 0x2fae2848d20910b 0xd6a624c50b1891 0x7345b44d218cde)) (q (w 0x1de0d3807696d3 0x17e20d3c1c50aa9 0x142c67641c58a1e 0x143e28387168a17) (w 0x2ec2282c5051a3d 0x19bc58d45559472 0x141e28389e48bf3 0x26d2284c50918cd)))) (q (q (q (w 0x19943cb47178cda 0x1dde33387768f2f 0x354a2dac25b0b69 0x2edc57049e588ba) (w 0x2ec611d822c9637 0x218a633c1370ff1 0x296c3e14ced8b26 0x30744064a5b8fb6)) (q (w 0x347e1258bc8983b 0x354e3fb813710ad 0x202a13bc00304ed 0xdea697c7c31a5e) (w 0x2ae45f34d578e0e 0x2ae636e872f0616 0x30326acc46d09ad 0x20bc3f687bd00ea))) (q (q (w 0x1ad400081de9ab7 0x239a000c6a70d9a 0x262234ec69d1232 0x4dc28346b596be) (w 0x356e6ad880296bf 0x2dfa5e8c08d17a1 0x245c1b44d5d82aa 0x2345c94d5f8702)) (q (w 0x36c0df812c9727 0x33e4688817a9ac3 0x36c01b803915ce 0x358e0df817699f3) (w 0x2ba6b2c4f509b5 0xa1c5ac4d678072 0x35a6192827896b3 0x32f25c0c05d1701))))) (q (q (q (q (w 0x2edc4fe4cbd88aa 0x35b63cd83689ad7 0x34e44dc823d16d1 0xd8c1fa856c9adf) (w 0x27026b8caa5083e 0x34e24e0c8b30dda 0x32226b9c9b9047a 0xa9c5fd4c898ca6)) (q (w 0x35d64d3841e97f7 0x35de02d80530ce5 0x35e606980d50bf5 0x2ffa5c9c4411725) (w 0x28b427d4d7b8a26 0x1bee22c86fa9afb 0x28c263bc44118ed 0x147a6bfc3d10f32))) (q (q (w 0xf444d7815d071e 0x32dc1144d81800a 0x284a6c1c5d90b16 0x3616003899f08f2) (w 0xb3a58dc0071635 0x10642f8853f0412 0x362602b84249b0f 0x362e14384710bf5)) (q (w 0xbae004816105d5 0x2c4a6c6c3cd09ad 0x290a6c7c36707ea 0x1dc43c24d8d9b1a) (w 0xbae1e982ea8ee3 0x2a6a201c403195d 0x23b23c2c91507e6 0x2540d14caf84d6)))) (q (q (q (w 0x364e00283de9b23 0x1d4a6cac5591675 0x30dc2ac853b03f2 0x365e1c789ae8ea7) (w 0x22ca6ccc3fb0b09 0x141c42f4d9b805e 0x33c26cec8791092 0x199c43e4cf1805e)) (q (w 0x50426446658cca 0x2f43664d9f805e 0x141c01788ac8d9b 0x368e10c8bce9b43) (w 0x27e23e7c1ad0f9d 0x1e7c2bd8507060a 0x22ac45989d10e6e 0xbc2c98667188e))) (q (q (w 0xbc67a8c1a9167 0x2382623c32b1837 0xd9427d48e1924e 0x2514263492786c6) (w 0xedc10c8b330afa 0xbc4bb872f0dba 0x1f6c0da87c2928b 0x306e0a08c1a836b)) (q (w 0x163601781db0b19 0x2c3428d83ff1af9 0x1bbc36e88e099eb 0xfe43c748e18dda) (w 0xfe41ff856c8f1f 0xfcc65b878e9afb 0x342e1958d0a8f1f 0x189a459c3b71165))))))) (q (q (q (q (q (q (w 0xbc47046278526 0x1c341b78afe91c3 0x182458681c710ae 0xd7421685910b3a) (w 0x2c542fc864b0c92 0x22ac37b89350e32 0x15c427086630f5a 0x1994017832b107a)) (q (w 0x1e7a1aec85d10b6 0x20422cec9f9128a 0x6a43e7460991e6 0x209416d8c588ccb) (w 0x68c03888e710ee 0x202c1a781b9021a 0x1bdc497812f0282 0xbc4898663188e))) (q (q (w 0x12f467a84ff09c2 0x13fe42a848b124e 0x218a386cced10c9 0x215419588650b3a) (w 0x33d427f8a45107e 0x122c27d83f909c2 0x24d42b68d0a89ff 0x167601789130f5a)) (q (w 0x15b443288b310c5 0x1df22cec59d10aa 0xbc43088650c02 0x1f3e114858a8c03) (w 0x15b443489130c01 0xcac60d880a8c03 0xfe427086011226 0x15b41ae460187fe)))) (q (q (q (w 0x249c270859d0c02 0x122c27d83ff07f2 0x2434599435d89fe 0x17d42268267098e) (w 0x1e7c32485fd0be6 0x218c19583b7128a 0x20fc489851d005e 0x167642a84e109fe)) (q (w 0xd3c1078c3f1041 0x244c430802f0b16 0xffc1f984ff0b3a 0x2ada27fc48b09f6) (w 0xcac0a081ad11c2 0x138442a880b0fb6 0xd7427f84b31226 0x13fe2c989d886bb))) (q (q (w 0x1fd21aec35d10d5 0xca45e7459d96be 0x1fd461d8219026e 0x202a300c02f10c6) (w 0x202a459c7f50352 0x22b44318c3b1512 0x16941d448ad805e 0xffc57a84fc91c3)) (q (w 0x2e1a479cb0d0a36 0x2a643fa490d86c6 0x2ecc3424945805e 0x180254cc8650cde) (w 0x23cc6be460189c2 0x180442a4aff921a 0x122c27e8aff0c03 0x8643ba4b1586ba))))) (q (q (q (q (w 0x277c22685fd0be6 0x20fc3d68a3f1176 0xba401788631876 0x138443488a50fb6) (w 0xd7458a894b09f2 0x2c5427c8ba510aa 0x167441f477586ba 0x13843d6894310c6)) (q (w 0x16763ba8949005e 0x113445f8a570dbd 0x251443081370652 0x252443487f510ca) (w 0x13842ce88f3005e 0x167642a835d0eea 0x46c13388d91041 0x17f460a85f701ca))) (q (q (w 0x22b451f88bb089a 0xbc431883f09c2 0x46e43487db05d2 0x46c4fd877d10c1) (w 0x2b9c45287db05d2 0x1dd44a4886910ca 0xbc1ae859d09f2 0x4dc6d1411b90aa)) (q (w 0xbc43187f51876 0x184424586d70646 0x2154270835d0236 0x46c257835d15ce) (w 0x17dc54186e48b3b 0x73c10782a3061a 0x23ec2b2858b12e6 0xbc09b83230c22)))) (q (q (q (w 0x1b9455183588dcb 0x4dc0d88ab90dda 0x12cc30887db0fea 0x2154372c02f0646) (w 0x13f41fc83ff07e6 0x1674308848b0dae 0x2b9c08d84e106ba 0x46e1ae811b095e)) (q (w 0x2afa1aec02f0f51 0x6c43f4459d805e 0x1bfa332c6650fa2 0x191451f89df0bfa) (w 0x191601783b70f5a 0x356a37fc2d90fb1 0x20ec3f688030e62 0x242c1ac4731905e))) (q (q (w 0x1f140ed87ba8eeb 0x122c52284bc8f53 0x46c41848ad924e 0x21a463088209217) (w 0x1a41164927805e 0xd2c493494580c2 0xfe445649499216 0x22b624584b309f6)) (q (w 0x122c31349499292 0x99c0ec85f704f6 0x61409f88d90582 0x1134283834d1016) (w 0x1ebc51f89430d06 0x218c41089370f5a 0x244c2ef84e1107e 0x252408d802f1062)))))) (q (q (q (q (q (w 0x215408d88310696 0x28fc4314627915a 0x25261a6890a915b 0x1a0c4ce826713d9) (w 0x22b422687af0bf6 0xbc28e88611042 0x189c2708913107e 0x189e42a890b0696)) (q (w 0x21ac431864510c9 0x189c4a384e1107e 0x19164ce8a988c4f 0x27e2456c70d10d5) (w 0x21c34547758eea 0x20844ce880b0fb6 0x202c3ed81ad005e 0xd2c41f834d0d17))) (q (q (w 0x189c41884b31226 0x572313c8550236 0xb6c5114a458a22 0x295e4f688609447) (w 0x2c023800d04f5 0x113423884c70992 0x177c2fe82990bee 0xb6c45d8a57005e)) (q (w 0x162c113831d10d2 0x1eb44a184e11042 0xbc4a387af0d06 0x122c27d83ff07e6) (w 0x189c67a890b0236 0x25ea264c90b0696 0x209a4a3c02f185e 0x1a2a52bc86f03b6)))) (q (q (q (w 0x162c10789470966 0xffc2648913069a 0x122c27d890b07e6 0x242a264c62719ea) (w 0x132642a84c90696 0x1eba313c4f91669 0x99c2fd47af805e 0x2a0e0178c60928f)) (q (w 0x1fd44318a4b1015 0x20fc42a894b005e 0x22ca525c4e11292 0x23cc2644a99869a) (w 0x1bc40ed8a2291e7 0xb6c69088611122 0x20844a5886510d2 0x132424584fd15fe))) (q (q (w 0x242c54c8a4b11e6 0xbc63088688de3 0xbc63088469447 0xd34258868a9497) (w 0x2b9c4a5883f1216 0x28f2345c4c90de2 0x246c2b646f1805e 0x8045b74a3d8b4a)) (q (w 0x1f0c03b880a9533 0x21543fa886310ca 0x15944e28c3880ef 0x2dc03b49c5839e) (w 0x30e462d8207107e 0x24fa03bc1c10ac2 0x31b403b851d0622 0xfe42008949138a))))) (q (q (q (q (w 0x13f4329833b067e 0x1844485848b0dae 0x1a2c25984c90d16 0x19160da864480ef) (w 0x76c55181b51281 0x17524a0c82110c2 0x6c32249c58aca 0x14b44a0401b8a86)) (q (w 0x6c61c8207016e 0x25240e089c51532 0xfe420081cf0966 0xc8c329833b067e) (w 0x242c24586d709fa 0x1a2c03b88f30c22 0x132434586270992 0x63200dc90b0696))) (q (q (w 0xbc0c84077805e 0x6460178498831b 0x64a0c7c02f031d 0xbc2654193805e) (w 0x81e01784c68383 0x127a200c02f0939 0xbc24d4499805e 0x127601784cc8937)) (q (w 0x104a208c02f0821 0xbc2074413805e 0x10560178414881f 0x258a24fc02f1161) (w 0xbc44944c7805e 0x132e01789108993 0x2362266c02f1475 0xbc37c4627805e)))) (q (q (q (w 0x1a2e01788ba8c8b 0x1eb2331c02f0cc5 0xbc45546f9805e 0x1c76017871c8f5b) (w 0x29623d8c02f0f61 0xbc3794893805e 0x22ae0178be68de7 0x2d32458c02f1179)) (q (w 0xbc45f48bb805e 0x1b2601786c8917b 0x1e8245fc02f1865 0xbc36f47a1805e) (w 0x1b5601786d48dbf 0x333a3bbc02f0eed 0xbc4bd48d9805e 0x242e017892c91e7))) (q (q (w 0x3422457c02f115d 0xbc6494911805e 0x23d601788f4925b 0x22d23bec02f0ef9) (w 0xbc55648b5805e 0x233601788cc9283 0x225a494c02f1251 0xbc6714897805e)) (q (w 0xbe01789c09293 0x20024b1c72b0801 0x23da201c7d70806 0xedc0ce47d7858a) (w 0x16a465b85d891ef 0x25ee34d84988b53 0x2cd24e0c0750319 0x5e251dc9150876)))))))))) (q (q (q (q (q (w 0x8643644a5980c2 0x22340c74a99876e 0x1092446c1331336 0x4cc0c7499b811a) (w 0x2ae6658818c955b 0x248a55fc1f104a5 0x2ec022801503e2 0x6340c7825704aa)) (q (w 0x5614d86a1125e 0x302a05dc46f1499 0xbc410649238b66 0x2922106c1e30aba) (w 0x2c1257fca9f048e 0x2afc3594b1583ea 0x2d3617286a88d67 0x1bdc1ad801506b1))) (q (q (w 0xb4c1928354802b 0x84410b867d038e 0x95c12a81d303b2 0x2ba5afc6f7125e) (w 0x282c05b4b6f824e 0x29e0538180970f 0x17e25e7c6a10cc5 0x198c6cd86f70f3e)) (q (w 0xd525f3c6690656 0x24d437c479d8f3a 0x5e409480b69837 0x52c0bc4c3380d6) (w 0x72c2b74c3f80c2 0x316610c87b0988f 0xba4017c66d005d 0xda4246863a98b7)))) (q (q (q (w 0x158429d8b3903f6 0xe9c1d08a3098c3 0x324e4a1849c98db 0x1cce2f587330939) (w 0x1c4650187110821 0x1c562a6871515d9 0x1bc2658c3b30939 0x110c5544cb788aa)) (q (w 0x115424e4ccf888a 0x90c12480b699c7 0x33b628988768493 0xf6a3b4c7690b45) (w 0x20744054cf587e6 0x342647487c310c6 0x218c43386d91041 0x2ea412f46d990c2))) (q (q (w 0x17642ea86350aca 0x244c59a89a70b62 0x73a5d4caa30956 0x244c4de8657067e) (w 0x2ea65d4894a9a17 0x2a026adc5651a15 0x2aec4d38369153e 0x16c42b18ac49afb)) (q (w 0x32ac2ec8a490bb6 0x248c15481ce9b47 0x144c4334da59226 0x218c10c88610af2) (w 0x248c0e74da79062 0x36a6489865b13aa 0x20da6d5c071198d 0x100c0c64dad84e2))))) (q (w 0xd2c35088e91016 0x15dc4188767069a 0x2ce44308513033a 0x2ea4648852110ce) (w 0x244c1d685d50b22 0xd9455188c900e2 0xe9c51888630766 0x36be4a584b70742))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,1950129009543340046),(13,1094496220117393614),(14,15436406921),(20,13826056343),(23,1139531660124422176),(29,435805674616520401644369838214),(54,9334975834338937225364),(55,1121528813870399654),(59,1288047087694594070),(83,544756790596415182150296567953),(93,8523382168583599734931),(98,8634058074443668545626),(99,8117414157133615882380),(101,1049465171377447046),(104,1094495120403939478),(120,1040449725315334286),(133,986406526565662867),(141,8966113035201688485947),(143,1135039063399309484),(163,27202970889757340920266758),(174,1058470170803519626),(175,932325396946477190),(178,981886983952629915),(179,8486470663288824971407),(191,66497856824778177679360139),(198,1288047087694561294),(199,1288047087694594062),(200,188022327492678),(201,1288046537603203086),(202,126458200121478),(203,127008760782983),(204,13651113095330943262770),(205,986404330562715795),(206,486447588594638862),(211,911232676960712175905661231149),(213,941365585442832528),(218,10201727009),(224,1558296054712582170),(226,576504185160458262),(227,222104838832168),(235,13208413748962376736809),(238,3800263490556664102922),(249,891425031574052344718489616454),(251,118211661652110),(254,5111711970866114490478215791067284),(257,72543223797119520225738892),(259,1558296054712647754),(260,16108036281),(262,72846303851798961763590289),(288,1094503917571096749),(292,7674696810111240904840),(305,16107577488),(306,1139531115805270173),(308,1121528814205796553),(311,11437247068317056942099),(315,17531416866987303042629638),(317,34456525915544701768908806),(341,139104060121269),(362,1842038771873669164),(366,1396182408629731369),(367,4722636731285699297306),(368,11806492700365566509081),(373,8929210537655454359691),(377,136901614297260),(380,1121530463137374361),(387,7505387856700126030729720984199195),(395,9335174031210683580598),(411,37478951172067865624117276),(430,8590426144),(432,36272091640008665385730100),(438,26297235985448724523532298),(442,9187577560622870315190),(459,1121530461862592696),(466,62871485144761566481203340),(468,132506990485680),(469,128103306305670),(472,138554573168781),(480,32039633624114613744893962),(512,188022327394326),(513,963870386419859479),(517,1089992620221554834),(519,1504246261309063238),(520,1504246261309063182),(521,1504246261309030414),(522,1504245711217672206),(523,113808983597131),(524,1040455773166624934),(525,15435489319),(526,129207784546474),(536,113809252556943),(537,995415928601813145),(538,3099417838839076028432),(558,1085496717980950733),(559,34458149440711615975153682),(575,921139219441970303187357696050),(579,9335146996416699236506),(588,1540278906820018198),(589,188022327492630),(590,1558295504352788506),(591,576478346570022926),(595,986402131404865678),(610,111829881506892948152139803),(611,171154380106678286),(612,8388870173),(613,37781108803954884980383758),(614,68727597850680),(639,109412398870107955571318843),(640,8523413693780991590534),(642,856757874586225719177164103711),(643,12765628834750780792858),(644,10551947470165694996497),(645,38689869460746877604061239),(646,10551929453568162258958),(647,4722776353871411855374),(662,113260302041103),(666,136355079839911),(678,12322888959833724805134),(681,931039717589282765553613455432),(682,7261726632732959085979889155498082),(683,891425031574052344718489354278),(692,626472924476808980763803721880),(694,9150670557827942711496),(704,130305953980587),(710,576517380843585550),(717,37783101318056363772248104),(718,70372771168288),(719,14905473674646081077292),(724,1085496716772851885),(727,1058458625931321514),(730,1121528812594897041),(734,76473745650166568704188588),(735,1135037413930442924),(756,1085481323139809415),(764,940931148534689195368192213052),(768,8634071641874312167483),(769,8195009592078595304595239553302568),(770,15436529703),(772,8855491084563197567006),(773,14832722120),(774,931043344366755122988932989012),(775,224307486441571),(783,1139545409590984885),(784,9150688575525389566132),(786,138554908754100),(787,576491542320398358),(789,7708226811946787259666526789664825),(802,4722911466257004249113),(808,136355885326525),(816,1540278906819895327),(817,3539072),(818,86871888822305),(824,213856219643910),(825,8486466158039661658246),(826,216055242899462),(827,218254266155014),(828,213308745809960),(829,34456525915544702910005266),(830,222652312666118),(831,224851335921670),(832,224853617901608),(833,3449143),(834,4722875446807511892000),(835,3514655),(836,3547451),(837,70376865300536),(839,1085496717980573866),(841,936862535503691847),(842,3416349),(843,3383583),(845,2810143),(846,157787099717646),(847,16643465271),(848,3547423),(851,216057524879400),(852,218256548134952),(853,220455571390504),(854,3187043),(855,179773641162792),(856,968361341193699466),(857,91277662773430408502935594),(858,111230510556028852398596199),(860,3186987),(861,3252597),(864,576493740471091214),(865,7674638245172531699743),(867,16913399937),(868,360331405865336846),(869,98416425255046),(870,34456378341592113233592343),(871,1666430276136091730),(873,1697887849535553558),(874,576519580202524722),(875,9335151499467107565724),(876,8929278100444279169080),(877,3547447),(878,3383611),(879,576493741612089370),(880,75264561540079722029277330),(882,23112771413865797096603363065533169679677973553211),(883,14020088512500852293692),(884,13208332681419566997559),(885,175930249535544),(888,576511335945879578),(889,68723436568618),(890,133055739748507),(891,3547457),(892,3408000),(893,34759827421229969580310534),(894,27506272503542194532073478),(895,981868287690743863),(896,224306009833544),(897,3285347),(900,921139219441970303187357958226),(901,181972664418344),(902,131957099831405),(904,37783101309046965964193806),(906,34760417753075173156315150),(907,175929981067296),(908,3514703),(910,3473536),(912,1499194),(913,132506990543049),(914,515045625596326953934933082138),(915,3449175),(917,3514711),(919,3383643),(920,5111707018198229858482824394784800),(921,34760233285631686878838810),(922,32342381650910976496230442),(923,3514715),(926,3318109),(927,10551929453568162258970),(928,1058466323049701515),(929,1090000867430719627),(930,100949254004974105169363023),(933,129204025663563),(935,3449191),(936,3481959),(937,76171514199766513923932342),(942,8523413693231168536710),(943,3984978658961421320230),(945,1094503917571063974),(948,307042983687456023622700843014),(951,37480832969660159670714408),(952,24897732622),(954,38690238422652148917960736),(955,68727060914256),(956,11806492700365767835677),(958,576527280341049400),(959,3416435),(960,35063092006408789468790858),(961,132505178595344),(962,70730683838633239379574991),(963,9003105606939157643476),(967,1085496717645291693),(969,3449209),(970,1040449725315760270),(971,37783396492986990186774584),(972,986403230916870298),(973,76473708761179823231574216),(974,8590426168),(976,563016481593065532),(977,4722875449006535180320),(979,8966135548799832473746),(980,1035927979517337616),(981,1094503917638443174),(982,3506304),(983,3440768),(984,576493191252230170),(985,4722884453457749270607),(986,1085494517682217105),(988,127004733890631),(991,1139543212648366256),(992,981897978128842767),(999,8707921659766498492554),(1001,136351656902713),(1003,102266997989522),(1016,139104597278893),(1038,3948013091777675517969),(1061,8043744286519219970071),(1063,1139539913509134509),(1065,224308023312483),(1090,12322906976431257542726),(1091,113813011112078),(1092,1612398074985767010),(1093,73450730012249808406995078),(1094,38687803087601063770071054),(1095,7674777888648294695046),(1096,136354877808745),(1097,576478346570055702),(1098,157788509012000),(1099,4722776342873476685846),(1100,770202407363797126),(1101,1058459725644046478),(1102,114852675792886373519163437),(1103,4722911482203211235360),(1104,102260688543771),(1105,1094503917638443206),(1106,14430077081),(1107,1139547611231781052),(1108,1693419988130340967),(1109,12765561280206010277917),(1110,138554573144173),(1111,576493741612023834),(1112,4722884455657577693222),(1113,10604478497),(1114,70376865202232),(1115,3088695),(1116,76473745650166570851860680),(1117,576524531696156754),(1118,66528239034471),(1119,86446239585456102966550542),(1120,8486321992267675230262),(1121,1058466873409683663),(1122,9150666051479267770566),(1123,14228791499),(1124,116562125701262),(1125,1017933926738837618),(1126,576527280341049424),(1127,116562259992721),(1128,954876934080757899),(1129,37480722275684918531293224),(1130,166033168457770),(1131,8744526876850935955470),(1132,4722884455657577725994),(1133,2482463),(1134,1080949679992578107),(1135,114363101986887),(1136,1139543212648112304),(1137,10551947470165694996494),(1138,14428872759),(1139,166033436925966),(1140,10604380193),(1141,1094477525801844870),(1142,1396182408629731366),(1143,1414199006430904346),(1144,73450582456316567458594962),(1145,8590278694),(1146,189168778616193038),(1147,3984978655114472939534),(1148,986402128183541899),(1149,1139543212648366288),(1150,130304208887976),(1151,191870416814152),(1152,3431499767861029175324),(1153,1139547611231568050),(1154,1139543212648317130),(1155,55314591967526261657600136),(1156,3481935),(1157,70375656841230),(1158,121510666248348),(1159,3416379),(1160,7583793184),(1161,2064513),(1162,1040449725382910154),(1163,1139531116141191322),(1164,3481903),(1165,1139540462124204220),(1166,164380478373928),(1167,623997044361407791257462669479),(1168,990912328102027403),(1169,1139543210836074669),(1170,120407194820742),(1171,16644489248),(1172,3210048738393644548118),(1173,17833685210871661313736710),(1174,4722884429816101527578),(1175,3547439),(1176,238051180077070),(1177,139103053766856),(1178,3416445),(1179,16644489273),(1180,213310893555784),(1181,1302582),(1182,1058466873409249419),(1183,1139547611231699122),(1184,8590393376),(1185,3416411),(1186,1053936331586150541),(1187,133605831098419),(1188,1288072926284996630),(1189,2031745),(1190,990912328639307915),(1191,8486484121853924925523),(1192,138548934582331),(1193,1035930179346415677),(1194,13208413754460270542886),(1195,1878064824006098994),(1196,1040455772025569414),(1197,8633787858466026315806),(1198,128650578813027),(1199,932325396946477194),(1200,66196252509633430609363084),(1201,235851083202582),(1202,9335146996416430424203),(1203,16174882992),(1204,1080977723311128718),(1205,3481969),(1206,133605830893749),(1207,8486488679886492393677),(1208,138553096110173),(1209,129206173802669),(1210,4206335084793312657414),(1211,3383659),(1212,1040445877024571527),(1213,1292580927314640918),(1214,120410080493651),(1215,3449203),(1216,6494024117452704669832),(1217,101716705247376),(1218,1035947773277192231),(1219,11437499272096421175334),(1220,1657391190910009447),(1221,1135043461982617789),(1222,1918659564040838266886),(1223,3947837442596651810822),(1224,9298275992726473170974),(1225,1053944579600334891),(1226,1360145915297710094),(1227,1117021357562339383),(1228,1085466478122467473),(1229,936862535235281035),(1230,14429896761),(1231,968391031765778567),(1232,132503232192657),(1233,136349642858551),(1234,1117021362931564587),(1235,132505379938511),(1236,1612345298024710199),(1237,1715904447336759322),(1238,129207784136843),(1239,1058466322848465038),(1240,129207784038539),(1241,1139543212648267957),(1242,1441222257623359520),(1243,1121528814205984944),(1244,1139543212648317098),(1245,7490215850328657715346),(1246,1139547610761617589),(1247,139104597278781),(1248,1288047087694561297),(1249,1139544862318485724),(1250,1121528814205796521),(1251,1139531116342493384),(1252,136355885498548),(1253,1121528812326559913),(1254,139102986403957),(1255,1094495670428459155),(1256,3481963),(1257,2974011),(1258,139104060407989),(1259,11585073225236054728730),(1260,13355929156955451023419),(1261,1139544862318485692),(1262,3984978645767349035034),(1263,3416427),(1264,1103514963975757970),(1265,1139547610761887925),(1266,76171255918323485374070989),(1267,132505379938449),(1268,1085497268072161425),(1269,990912328639144093),(1270,1396172513092231218),(1271,1139544860908757149),(1272,1121516168144322706),(1273,1612416766616289350),(1274,1058466323049865370),(1275,1630362445917470779),(1276,14020088508102268911676),(1277,133606435250377),(1278,8486470663288824971398),(1279,14161641672),(1280,1094495120404332698),(1281,1657393389933256784),(1282,114363102093451),(1283,74962256293718161576345773),(1284,14832730312),(1285,1810641),(1286,1062978719843827884),(1287,120410617782426),(1288,16980254908),(1289,968389382498336903),(1290,103915929870504),(1291,65894353330339971014918343),(1292,9187577560622870315189),(1293,14228750535),(1294,121510196502728),(1295,1914089222441615402),(1296,28521611278),(1297,16643448864),(1298,139104060407869),(1299,16980476117),(1300,8043618171433854951451),(1301,1139539913039519898),(1302,133605831188693),(1303,1094498968963555482),(1304,1058466322915647686),(1305,118211594494102),(1306,819734300642762767),(1307,10551929440923711389721),(1308,1058466322915647630),(1309,9187518998432672465041),(1310,76473708761182573486997692),(1311,4722848418613416312911),(1312,1085497268072161446),(1313,8634067138824709456076),(1314,1058456975589851235),(1315,13356005721448725102666),(1316,1121528813870252208),(1317,1117005962520485920),(1318,1040449725517127830),(1319,7674777888648898789520),(1320,32039412254177976394006534),(1321,1139539913509396685),(1322,1139539913509298381),(1323,1080990366620844071),(1324,66496823744058005491163275),(1325,45944494325613127755104287),(1326,1085494518957400233),(1327,126455716831366),(1328,55616491349509745386070151),(1329,38690238400125902296408096),(1330,114363102478471),(1331,9335151509361906786461),(1332,1950088878576943126),(1333,8486466158589753508040),(1334,133605831123122),(1335,13208413754460270772294),(1336,1121523315976364201),(1337,1121529913046130869),(1338,119861130453138),(1339,73450914556265487358607560),(1340,8560329705974331457736),(1341,1040455772629557383),(1342,1139547611231781084),(1343,11585037213481465954335),(1344,8671005660219488985293),(1345,8120623136),(1346,1121529911972389045),(1347,9187442435589269823671),(1348,12765561280205473407007),(1349,74961333870937287085834423),(1350,76171477315286115515269330),(1351,981897982156300423),(1352,11437373169657520209951),(1353,12281397278),(1354,1139544312226996437),(1355,8707921672962785788108),(1356,3948013103325701955598),(1357,70730683825120790760251596),(1358,103915862712458),(1359,1121528814205984976),(1360,1441214006856777753),(1361,1966209),(1362,8634058125577939419334),(1363,1139539913106628796),(1364,9335174027361318961352),(1365,224858516987944),(1366,10551803340134145040398),(1367,129206643695786),(1368,76473450461721297466007696),(1369,927841589400092687),(1370,128654404575375),(1371,175930249535520),(1372,189168778616160270),(1373,1121528814205788361),(1374,1040449725516660871),(1375,166030081343529),(1376,69521130771167260804972683),(1377,42041724006837904197085180219985854667),(1378,579425459663930110651060027592),(1379,1139544860908806301),(1380,9298240006267967611082),(1381,76171292834334579537576138),(1382,9298240006267967471818),(1383,76473450479738995181469900),(1384,33853944816845430664527916),(1385,34760602292582301121044559),(1386,76171182131347190535807180),(1387,8389091360),(1388,12765709898993713274909),(1389,1540294300586926102),(1390,9335169527061367455956),(1391,544757697290793403921059741836),(1392,118211594018951),(1393,128457260727661745998151750),(1394,1062978719844114637),(1395,139103053611165),(1396,1139540461520126109),(1397,1139547061408858332),(1398,12618090917005437362255),(1399,1666456664482406450),(1400,132506990485703),(1401,1094504467595583690),(1402,1139544311555875029),(1403,1044962120432017577),(1404,1139544311555612853),(1405,995410430440046736),(1406,968389381894381703),(1407,1121528813870252205),(1408,62871706699349633019265160),(1409,1657391190909968464),(1410,36271648864101102147436584),(1411,127008761258150),(1412,1139540462862295195),(1413,12618090908207934595091),(1414,73450951463264434129682638),(1415,139104396075209),(1416,63475173277808086433841299),(1417,8929215044004330766538),(1418,36271648864101102483046444),(1419,1139543211507310793),(1420,1441220608355901472),(1421,1089990971020664967),(1422,76171182131347189529133243),(1423,9298244509318174605513),(1424,599233709292125307270466224332),(1425,16711778457),(1426,121510733349021),(1427,1540294300586926150),(1428,1044962122311057576),(1429,1139544862318362829),(1430,1085496718383489169),(1431,1139539913039519931),(1432,1085496717980852429),(1433,1414189110893436978),(1434,16711868620),(1435,8670987640872774353051),(1436,1121523315976560841),(1437,1044962122311319758),(1438,11806492736649853075488),(1439,1094495670428213395),(1440,9298276039463032750258),(1441,828762947891413043),(1442,1139547610493149365),(1443,1139544860908806325),(1444,1139547609687875765),(1445,837756402579759239),(1446,1787960391637499929),(1447,1612416766616059942),(1448,1139540462862180509),(1449,1139539913106366621),(1450,97318256050320),(1451,129758144053347),(1452,1094498968963309715),(1453,8892393620597372199057),(1454,13208386729564038815782),(1455,15975456861024059277326),(1456,130306826453197),(1457,1139547611231641815),(1458,53199119357155448965939336),(1459,1058466322848104590),(1460,9335169527061702738093),(1461,76473745663681218024734920),(1462,76473745663681217957617864),(1463,62870046267198069988769932),(1464,1044962122311327951),(1465,1035945575999725770),(1466,129207314849999),(1467,8929215044004330725581),(1468,1058462474557808840),(1469,981899631557959818),(1470,1103511116020621519),(1471,986399382491603098),(1472,114363102224523),(1473,1058470171206344843),(1474,1139547061341741270),(1475,8154253602084701175944),(1476,9150666051479267508390),(1477,114363101437967),(1478,100066833784975),(1479,1117024664487215302),(1480,114363102478351),(1481,1085496716705276043),(1482,1121529913046376658),(1483,1094495119531794579),(1484,9298244509318241714379),(1485,9187564043225576104141),(1486,1058460275534569670),(1487,76171514199766512648708300),(1488,1085485721589465289),(1489,1121529913046425813),(1490,139104396075212),(1491,9298276032309361516649),(1492,118211392700545),(1493,16644751565),(1494,851282596369686674),(1495,1121523863249158325),(1496,128654740119690),(1497,113259362263121),(1498,1044962121035997319),(1499,133055538421906),(1500,1044962120431968425),(1501,1040449725315375251),(1502,9335169527061703000269),(1503,1414162721406165018),(1504,6863017555619065610390),(1505,130306356682952),(1506,1121530463137489065),(1507,936862535436583047),(1508,9298240006267967209642),(1509,5903674262249538740366),(1510,9150639029324163661929),(1511,2351232),(1512,8671005660219421368459),(1513,1139544860976062652),(1514,139104597410001),(1515,1139544312226742453),(1516,2974031),(1517,8892375600151817486536),(1518,9335174030110165172429),(1519,8634067138824441004232),(1520,205060126621702),(1521,9298280542513306992820),(1522,136355549880497),(1523,4612231016110881308731),(1524,32038674276311596202786826),(1525,12765628834200420605963),(1526,1094503917571096746),(1527,579421832554398342737652990090),(1528,968387729405624455),(1529,1540364128099155990),(1530,1824007878944710662),(1531,16309305557),(1532,133606435250389),(1533,139102986346675),(1534,32039412254177976394047494),(1535,13355924648408021327914),(1536,120960977551507),(1537,139102986313901),(1538,113643749955257346237980728),(1539,73451135930705171090948302),(1540,1121529913046163637),(1541,1085497266528559277),(1542,10551947455322220896270),(1543,1040448076048335047),(1544,990912328102273181),(1545,9335169527061367193780),(1546,995413729243398294),(1547,16980287597),(1548,120410617364555),(1549,3121280),(1550,8486430102296889712670),(1551,11437499272096421175318),(1552,986403781008212107),(1553,7933036814230610911367),(1554,968388282986668167),(1555,1139531116342476954),(1556,118209782145162),(1557,1094495120404078731),(1558,1085481323207401670),(1559,1035941176207327271),(1560,981870484633411611),(1561,4462645157823652441288706662539409),(1562,113812943978638),(1563,9187564043226314096808),(1564,1139547611231748280),(1565,119860592730187),(1566,1630414672786972714),(1567,66496823753066854013345931),(1568,1117019163639873575),(1569,1085495067438088337),(1570,1094502817254269082),(1571,1117024664621220021),(1572,12322888959833657655327),(1573,11437373169657520111647),(1574,91276150117890668661719046),(1575,16443154561),(1576,13824679951),(1577,5111707026057354508643886771110033),(1578,1932177295680389142),(1579,11142887389289425362958),(1580,576519580135342106),(1581,1139531660124225561),(1582,13356005721448725102651),(1583,837769598330101899),(1584,9187519004479986434217),(1585,8744693534779314937998),(1586,6936696433977169379421),(1587,8633778846318163615771),(1588,1711436585126035516),(1589,11143175551487534530598),(1590,129207314800841),(1591,1040445877024596103),(1592,1914089222441812010),(1593,1058466873409659027),(1594,1058466322915647623),(1595,1085487920612253835),(1596,1751932692720738310),(1597,1121530463808970936),(1598,1139539912234213546),(1599,1085496716705767594),(1600,8966135553199758000274),(1601,1751930493697449994),(1602,9335137998015349260457),(1603,136905104269465),(1604,9335137990317962666160),(1605,932355633516232839),(1606,1139543212648267893),(1607,8117526762517664342156),(1608,1139547611231649980),(1609,1878051077896093722),(1610,1630427866926506043),(1611,767614100285683726121861111835),(1612,265742618007527463),(1613,9335174032310597722319),(1614,61479310120983581885907971940762877992),(1615,9335174031210683621558),(1616,13355951674954057474093),(1617,222653185146895),(1618,166030215585830),(1619,950361788171845811),(1620,1139544311153205436),(1621,1139543212648169648),(1622,1094503917571178700),(1623,11437526324480443850790),(1624,1558357077607989274),(1625,73450914551752541345202310),(1626,8670987648569691422859),(1627,4722884447410435317786),(1628,1085466478122434705),(1629,72845418363038630533013646),(1630,111829881547431942942285874),(1631,1139544861981777981),(1632,9335174031207529119901),(1633,11142662183469264855054),(1634,9335147005214604058805),(1635,936862535235256395),(1636,139104060317884),(1637,8276139231400080858972935762116627),(1638,76473450484245341574242449),(1639,76473745654671269923790993),(1640,7261399777570449922909246547361830),(1641,109415461452963107158966287),(1642,166031557738513),(1643,1116992773615460380),(1644,1747427995192492072),(1645,1121528813870096557),(1646,1824007878944710671),(1647,9187577548526832779416),(1648,1121528812259319953),(1649,12765664862997775466522),(1650,76473745663672971553325268),(1651,8707921672962383143112),(1652,32039965665507386935296006),(1653,8560329705972183736487),(1654,9150638968851158327395),(1655,1116992772810154000),(1656,74960116142588953004081182),(1657,13208891130522140008503),(1658,995415378242396298),(1659,1360120626530181134),(1660,626446022704158281875865084041),(1661,981886983952621703),(1662,55617266144289887205113992),(1663,76472675473257231524511897),(1664,62870378371646739346210952),(1665,1085481323140030609),(1666,102814874558598),(1667,62870046285209169762017416),(1668,1053929183887712315),(1669,9187577556771357917313),(1670,7711459685072970612876),(1671,1117005969499996217),(1672,1139514621117661341),(1673,139100905865373),(1674,1139540462795194525),(1675,111829881506892948957519927),(1676,515043810768819082324989821067),(1677,1824007880823758854),(1678,936862535504150543),(1679,76171182140359338062487722),(1680,175929444204576),(1681,98967926169768),(1682,128105185681579),(1683,13208386729564038815799),(1684,74962256293718160368271494),(1685,1080992565912535083),(1686,708177872841491411418101317646),(1687,86871888756769),(1688,8855473044873370263623),(1689,9298240005716868702286),(1690,8670987648569691291786),(1691,1099011914909565142),(1692,9335137998015013798060),(1693,8671005666816961405067),(1694,623995230898868868974619549850),(1695,66800715464475091397607563),(1696,9298140900131283918875),(1697,136353200799896),(1698,8117553796212875042955),(1699,9150666051479267893455),(1700,1135035761441079339),(1701,1058470170803527819),(1702,9150553451042148909206),(1703,126457193234599),(1704,1040455771018895529),(1705,8486484144393913065499),(1706,8966104026349407748235),(1707,15052930516600733884422),(1708,1094495670428688586),(1709,75264635367615904592912513),(1710,986399382491603083),(1711,76472638732920062094139546),(1712,55616380669045303061651592),(1713,56825306493165181198278796),(1714,1139531116342124698),(1715,62871558931738411075223692),(1716,92487031332919954129707026),(1717,599232500292500697545736077446),(1718,76473708761179823500034248),(1719,76473708765689471985008826),(1720,614091105900292572028834799814),(1721,9335137998015013822650),(1722,1085484072322023622),(1723,8486466158036507517062),(1724,133605830647955),(1725,109412029908202684592807978),(1726,75264524664632913168072911),(1727,8670956116774760267930),(1728,73148683042801838890008711),(1729,72846488553444473883279498),(1730,8929206034605582499975),(1731,40380168722264981738463213210089865366),(1732,936862535571259531),(1733,1094498968694874259),(1734,8634067138824709456011),(1735,8929291605748087439565),(1736,7637672709877644050571),(1737,1053962173263995015),(1738,9187564043226314358990),(1739,8671010166567827783815),(1740,1058470171273437386),(1741,3383424),(1742,856730678146176996341057290266),(1743,12765561280206010277919),(1744,4722848418613416288282),(1745,626472924402985975673557475504),(1746,8892267496166762283137),(1747,13356532709133836042348),(1748,8892393614000302391425),(1749,936862535234707471),(1750,8855274888140710928435),(1751,544759813612057609656576639105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36bc32689830c75 0xe9c2ea85b31296 0xeb455189671226 0x252c4e58da49b5f) (w 0x36bc327863b1397 0x2a8c1d685d51296 0x35d458b83a71226 0x244c1b283a11546)) (q (w 0xc544ee88308c9f 0xc8c51385910766 0x120c613812f0cb2 0x218c24689131266) (w 0xf4432783c506d2 0x120c5b68476862b 0x2ea449989c71802 0x2a8c18a89130c9e))) (q (q (w 0x260c63d43159296 0x2bfc2d88369091a 0xc545358da3153e 0x244c5d4864f1296) (w 0x336c15181ce9b47 0x14840fd8c910bee 0x31ec2ac85390a7e 0x27dc4e98b329b5f)) (q (w 0x99c18885111062 0x17dc2f983230b22 0x218c4898c9114fa 0x20c44c3882093a7) (w 0xb444898b4905de 0x16cc66d865e9b63 0x1cb436d8db1039e 0x318429d8b2703a2)))) (q (q (q (w 0xdac4e9852110ce 0x21342ac8c7b1b5e 0x282c18a88551752 0x12344898439174a) (w 0x289a630c9a70906 0x2f826d7c9130b66 0x50c0a28be1802e 0xc3456d8b270e12)) (q (w 0x1d84344872712fe 0x20c46d382190ece 0x213422a89130c7a 0x218443188670a26) (w 0x1a6e34d849a9b4f 0x17346d8c9d5039d 0x36ce489863b0aca 0xd344748a5b1015))) (q (q (w 0xc8c433884d1b4e 0x73c10085d70b22 0x18e432c86290552 0xc5442a8daf1b66) (w 0x10e45918ba51416 0x31844d3848d08f6 0x252c4898ba91b46 0x120c630851d0be6)) (q (w 0x10e44d38ba5091a 0x2a8c489894b1b46 0xf1c5d28aa294b7 0xf7a6d1ca5b1226) (w 0x2f82560cac117ba 0x2b6c593870901d6 0x3ae22a872712fe 0x3ac3b08c170aed))))) (q (q (q (q (w 0xf42f988670a26 0x120c25a83df0fb6 0x231c21c847b091a 0x19b41d989130c7a) (w 0x2ea44268aa31296 0x296c430831510aa 0x2b046d188630a3a 0x252c551860b1b46)) (q (w 0xc543278ba91226 0x272c32c40eb94b6 0x16c41b4848d18f6 0x2a8c6308a9f0c16) (w 0x296c32789131296 0x2ccc63340eb81d6 0x4bc4ee431590b2 0x100a23dc59109b6))) (q (q (w 0xeb44648b450126 0x64424d84bb06d6 0x2b0a327c44d0906 0x1d84393864f08f6) (w 0x21345b983b30aee 0x16c42c88b23166a 0x144c1918b491062 0x2fec28e893f10ce)) (q (w 0x31ec43085a510c6 0x73c62786591396 0x33844898da90b66 0x11ee4a580eb1546) (w 0x193e07584411545 0x67441882810641 0x1c40488ab50016 0x23244cd83b309a6)))) (q (q (q (w 0x218c1d08b171aea 0x16c42d2865306d2 0x16d40e789130b22 0x11ec4a58ce10916) (w 0x67655180eb0c9e 0x12946a780931781 0xa8c5b9841f0846 0xaac4de86570c16)) (q (w 0x313c0ce8abb153e 0x338424585b5039e 0x3ac489894b1546 0x2dca075c64f08f6) (w 0x2a9459a81951b26 0xa06075883e833b 0x2bb42c88ae30e51 0x11ee289837315a6))) (q (q (w 0x1d344ef821917fd 0x193e28982810a52 0x194e22d82750e65 0x1ca610e82150ed1) (w 0x141e1868cbf0a0d 0x1d9c3b286890e6e 0x18f4329872917fe 0x12042f24733876e)) (q (w 0x114c3b0873512fe 0x19c4394893917fe 0xddc39981450286 0x244c31e864f06de) (w 0x144c1408aa30b86 0x1c24240878086ef 0x15dc3b0897f0986 0x51410e85068bcb)))))) (q (q (q (q (q (w 0x50e0a18652843b 0x114c24e85e5040d 0x50c33f878d0e02 0x14a400c836f043a) (w 0x1a243a787370a56 0x15dc3b387610eca 0x17542a1863506ee 0x213459a83e30b62)) (q (w 0x244c31e851308f6 0xedc4a586291546 0x46c59540198502 0x18445fb8787166a) (w 0x244c42a801910ce 0x66551894b01d6 0x35c3eb83ad0c75 0x184449f85f316da))) (q (q (w 0x73c5a286d88237 0x18ec2d982d10402 0x6408d85d50bb6 0xbfc28e886110c6) (w 0x50e489894b1546 0x8764998bdd17bd 0x12bc590864d0285 0xd8c1b283ad04d2)) (q (w 0x147400c811b043a 0x252c075891310c6 0x6617f88611546 0x17dc00486e514e9) (w 0x215415182290a3e 0x195c1a3858b0b0a 0x13e41f989330f1e 0x23ec5ee863509c2)))) (q (q (q (w 0x645878ba50b4a 0x2a8c4a5891305fe 0x271431a8d0a8033 0x252c48985a511f6) (w 0x18d46ad411b9546 0x50e551894b0baa 0xdbe43386111a6d 0x252c489885515a6)) (q (w 0x25221bbc84d0502 0x1cb427a86a10cca 0x100c6d284010cb2 0x18ec1a682011016) (w 0xa04551894b0696 0x2c82201c84d1226 0xeb420186110c9a 0xddc10e836512ce))) (q (q (w 0x2c8c59a884d06e6 0x14740a185910b62 0x64418811b10c6 0x252c075891310c2) (w 0x1d7a00cc2811546 0x134419088310432 0x14003822d14ea 0xe8429f81d103d2)) (q (w 0xa8424585f706d2 0xbcc6d281cf0cb2 0x14843088c390402 0x218c59a8b3b0a22) (w 0x2bfc47d85910b62 0x642ac8a49153e 0x2a8c4a580eb1226 0x46e03c87c28033))))) (q (q (q (q (w 0xc4448d41438502 0x2a742c58d08843b 0x6ac489891b069e 0x35c613885501d6) (w 0xa44146800901a6 0x278c53e821d1062 0x2a8c4898a0b0ba2 0x87600c83a71296)) (q (w 0x83c10c858b10c5 0x7e416780e51572 0x18dc40588e9039e 0x246c32a834f0486) (w 0x244c50585d113c6 0x641d381ab1546 0x1c844a5821d01d6 0x2184498871a843b))) (q (q (w 0x14841db853b0822 0xc4c42a858b10c6 0x73c58481f909ba 0x10a4140891b0486) (w 0x282c2e889e314fa 0x252c55185d31226 0x3ac00c83a70356 0x179a179c21d1042)) (q (w 0x162c288820f0ee2 0x215454c88631a72 0x17f41a3835104ca 0x9c448d86550486) (w 0x87441082f31062 0x10a414080eb0356 0x29f443389e3074e 0x244c4a58aa30ba2)))) (q (q (q (w 0x278c4d080191416 0x2a8c4a589130ba2 0x215210ec0191416 0x333c43088670e2a) (w 0x252c48989b714fa 0x99621482811546 0xddc179cd9510c1 0x1c4c4ef85770a22)) (q (w 0x3ac42a83b70822 0x2e9443184290502 0x9942c889130886 0x252c4f384ab109a) (w 0x645518a0b043a 0x110c2418ba51486 0x2a8c075891313ce 0x175a132c0191416))) (q (q (w 0x11241fd86550c6a 0x3ac489821d04ca 0xe9c5058aa31296 0x2b4c179421d8032) (w 0x12ac42682810b22 0x2e94521885510c6 0x219c0758a0b0886 0x279c241848d0be6)) (q (w 0x244c4a58aa30032 0x244c00c89e7144e 0x274c29040eb9546 0x12342418ba501d6) (w 0x8740a189e70886 0x282c551894b1226 0x8d418640198032 0x26c0d140eb846e))))))) (q (q (q (q (q (q (w 0x50e00483da8137 0x176a09ac1350ff9 0x16cc5a8421d8ac6 0xa0603a818e84cb) (w 0x315c419890b1031 0xc461f98a6485e7 0x127a1a3c9330cb1 0x115424c43778032)) (q (w 0x114e00c859c8807 0x6441887790fe9 0x141e00c8d9a88f7 0x246a2cec32308a5) (w 0xfc454b45d18b4a 0x8f432d45d38b0a 0x17962d989b90f1e 0x18de2e58d9b0ee5))) (q (q (w 0x193e53c839f0a71 0x1ec2294c3710a51 0x6437c46538032 0x199236cc9430ccb) (w 0x643d646e58efe 0x1c4e00c86268e13 0x6b451b471584e2 0x1cb639584988e37)) (q (w 0x22ea399cc1b0c8d 0x1cac38447358032 0x64c24b84148e9b 0x255c37c475f8e32) (w 0x1d9604381928ec3 0x12740c9840d0931 0x1dc600c835c8ed3 0x1c72388c3b70e21)))) (q (q (q (w 0x11042ec47819212 0x244e50f871c8f1f 0xd601a810f120d 0x1dc483c6870e11) (w 0x24e62ae85da9263 0x25260358443016d 0x2eba4a5c0db02f1 0x73413049578552)) (q (w 0x274438e49cb8396 0x164c333873293a7 0x14ac3a8871c8e67 0x242e00c890a93c7) (w 0x108c21283c5181d 0x2dd445c4a1f919e 0x296e276836706ca 0x250206bc0d7051d))) (q (q (w 0x7342de4a998cde 0x2a7615a85568b7b 0x227e2ea8543113d 0x2a8e47d85a51991) (w 0x2ad6290851f0aba 0x244a55cc0930849 0x2f3c0c74913876e 0x2b0e1e58c109583)) (q (w 0x1272569c0190cc5 0x306c3254ae3876e 0x2c261f9841e95db 0x10400782151319) (w 0x1a1c449818f061a 0x2c8637c890f0f5a 0x1dc23a2c7810e89 0x2dce0d98b518652))))) (q (q (q (q (w 0x2ea61b989630f59 0x2bb23d7c0190f5d 0x1bf40c84aed8656 0x10941d0860a8dfb) (w 0x26ec26d43a18846 0x6a43bc49bb89ae 0x274e4e9857c975f 0x2c9c200884b1011)) (q (w 0x212e16d88388803 0x1fb2593c0191281 0x1fce3f487f31512 0x2f7642d8141106d) (w 0x274a534ca690cc5 0x2f7e10c89d38032 0x1fd25f0c0190da9 0x9c43d84bff866a))) (q (q (w 0x305e33387ac8f63 0x127260dc0191169 0x644794c4f889a 0x31862d38d7c98af) (w 0x319e32d823d0b0d 0x19e2471cbcf11c5 0x62c641830b064a 0x189c63c8cd8979f)) (q (w 0x1a244958bcf1126 0x30f25e7c0190cc6 0x2df44e14c3d8b26 0x2df621e89a71266) (w 0x2c0265ac3d11969 0x81447d4b0187e2 0xf444434cbf9956 0x4b41d78a089993)))) (q (q (q (w 0x333e0a781769413 0x286a053c0ab014d 0x1052055c63b0c36 0x16ac5914a1b810e) (w 0x6bc4e04cd9937a 0x3fc4bd850c9383 0x91c13482629a13 0x1f6c0d6880a84c7)) (q (w 0x9a600c8ba8835b 0x21820e2c0190389 0xdcc201495d92ba 0x2c411f822c8807) (w 0x6660cc87f8847f 0x6443288ad0b8d 0x342e1e7858a9753 0x296269bc9111021))) (q (q (w 0x69445988e902a6 0x356e043880c9a9f 0x23a25d9cbb310c9 0x14826bec1a5015a) (w 0x364e20c879507aa 0xee00280630075 0x18e0a0869d031d 0x184c63d84b505f5)) (q (w 0xbee0e481cd0b6a 0x31ea34ec39d1629 0x12ea177c2ef0c2a 0x2c5663d848d12ce) (w 0x35da6d1c0d30015 0xfc42124d77800a 0xcbc42f4da5884e 0x250c18581c10fe6)))))) (q (q (q (q (q (w 0x30c445f8699121e 0x1fce22681908d33 0xe2c23881170951 0x1e7600c879c9b4f) (w 0x34226d4c4f116ed 0x186c1a34daf889a 0x1184613434786ca 0x2442f44db386ca)) (q (w 0x223e4cd888e9b6b 0x17ca4cdcd651165 0x88c3474db78c22 0x2ef62788bbc8d1f) (w 0xd6259ec6691679 0x9741064db98cde 0x30fe0dd8c3e841b 0x36326c7c3ff1b1d))) (q (q (w 0xd8c452494d929a 0xee0e4803a9b1b 0x1dd24f2ca5313c9 0x6a444646678cce) (w 0x2236002888e8eeb 0x2332337c66f0d09 0x16c432d46858cd6 0x23360df8c32911f)) (q (w 0x2932200c4950801 0x19b444f4c339b0e 0xd6600c83588cdb 0x2bb2335c66b0ef9) (w 0xe2c61946698cd2 0x1d444a818e8efb 0x292417d85be912b 0xffc45342fb936e)))) (q (q (q (w 0xb6c40045bf8cb2 0xdf6293837c913f 0x12a40ac83910015 0x5662368d5501a2) (w 0x29264438bc30845 0x1fd2196c32d1139 0x4bc632489d826e 0xf62103c49d040e)) (q (w 0x25744f143f187e2 0x1e624f1c86110ce 0x192a576c05300ae 0x170454b464b9356) (w 0x176469285d49357 0x2a5e20e85a70ba6 0x5ac0b2804d0301 0x7f60fe817a82cb))) (q (q (w 0x201441e81411059 0x2b8e0a08ae29787 0x63a619cc5f0451 0x17ea45fc8bf1452) (w 0x5aa514c4710512 0x22b44894c5f80a6 0x1b1c42a883f10c6 0x9ee14a827a8d8f)) (q (w 0x73a489c0ed0389 0x31966488a7d0496 0x34960d2817d1165 0x20626aac89f1029) (w 0xb6c43e484b9096 0x301440a4d87904e 0x2a5c5674c05901a 0x23d629688f49b77))))) (q (q (q (q (w 0x36f6648824b14f9 0x10426dfc2db1679 0x35825ecc57717b2 0x31444054dc18212) (w 0x2044043884498a3 0x371608480d89b87 0x25443f683351075 0x254630c89ee8fdb)) (q (w 0x6420b2c16502f5 0x102c26f4dc786e6 0xcac531440b89ba 0x161447e858e94c7) (w 0x35761e98d5c9b93 0x23a26e5c0190f61 0x34c44224dcd869e 0x208c07f880c9a63))) (q (q (w 0x122c5058bda9b9f 0x3746226849a97b7 0x6ce3fa81b30f85 0x28624e2c5a71389) (w 0x374e6e48a198c2a 0x18645fd89ff0bed 0x36245d049ff839e 0xda26c4c381134e)) (q (w 0x2402447cae7111e 0x36c667490187de 0x189e0728626999f 0x1b023a6c74d15b5) (w 0x1c421888e90432 0x369c28e85fa8863 0x10c26eac28708e2 0x375440187ed0032)))) (q (q (q (w 0x1992218c80f0696 0x15645ed4dd7926a 0x20944da88769bb3 0x376e00c8a3e936b) (w 0x1c7265bc019196d 0x377e3a88ddd8032 0x1d7a6f0c3b70821 0x864457475f8d0e)) (q (w 0x34c06481789bc7 0x36e46c34de58522 0x1fea6f3c01906ae 0x324a6f4c8110352) (w 0xedc33287090ebe 0x10bc2e4475f810e 0x11344a386de9927 0x1cdc09b88ab0652))) (q (q (w 0x280400d48ab8f5a 0x222e003888a928f 0xb4c16b8ca50cf1 0x85c03f858c9bd7) (w 0x9be07c826e9bdb 0x37be1f283ed0aed 0x7c60fa81f10a55 0x3182633c5ad18cd)) (q (w 0x269c10e4c6186ce 0x146c6bc421d86d2 0x32a627b8ca89be3 0x1baa54bc45d152d) (w 0x1b5447986ed056a 0x1b5619582191b36 0x6c63ed81b10fe9 0x23ce41a85131065)))))))) (q (q (q (q (q (q (q (w 0x2352460c8c11049 0x2ef45d24df38432 0x2dd463683689beb 0x1e0600c87809bef) (w 0x37e60978907031d 0x2ab26fdc46d15c1 0x2ab600c86630d42 0x2b3a483c9070325)) (q (w 0x30da567c5a515ca 0x7e603789b703f2 0x14643a482d51169 0xb5638e87510a56) (w 0x337a45ac5451a4d 0x163a572c6111646 0x32b246bc58511ae 0x174447d4bf997f2))) (q (q (w 0x6ac1fc84d6995b 0x6ae1d3846d0892 0x18407182ad02f9 0x3bc44b42ad8012) (w 0x22262a188888893 0x337e22a81410939 0xfa411b870b077d 0x37f603a80148e17)) (q (w 0x204c428871b0fc5 0x8fe5d8823e8fc7 0xcd643983350fed 0x1eb2409c9911809) (w 0x2f4c591485198aa 0x2ec615382a317f6 0xc422dfc6110b7d 0xfd453243119416)))) (q (q (q (w 0x1844188865507f6 0x1c5d882911646 0x2f4e56b886a9763 0x9241a44c059062) (w 0x6944748d250062 0xf141fb8cfb180a 0xd2c5d8834f14ca 0x43c17a82cf04fe)) (q (w 0xd2c4748c048493 0x43c167834b1762 0x92421d82f5069e 0x31561e3815c8493) (w 0x30126ffcdfd0cc5 0x10e453283f71a4a 0xd8c2908a7b0ad6 0x2992700c34b19f6))) (q (q (w 0x18ec70083c7155e 0x73415382a30452 0x9241488b770396 0x2ec4002834f000e) (w 0xd2c17a810f059e 0xc4459142499646 0x369459142498492 0x926124802b0046)) (q (w 0x20445ee871b0fc1 0x2ec663c8a368e37 0x19e45d8834f1015 0xb841728911064e) (w 0x3400c87db10ca 0x9244268721164e 0x198c37b87090d0e 0x15645da42e18032))))) (q (q (q (q (w 0x6416889409763 0x119c30985f698f3 0x841648da506d2 0xb265da855f071e) (w 0xc8c43288ad0f45 0x6b405480a5049e 0x296c2dc84b512d2 0xda42338a85039e)) (q (w 0x25e46d2802d0852 0xd3c2b0855f0032 0x79c3b1822f176a 0x2ec41a58005071e) (w 0x132c3e140a58592 0x4bc418880b10d6 0x99c52d848b09b6 0xda423386130bee))) (q (q (w 0x19bc43240a98696 0x9240d682cf05a2 0x299426b84290be2 0x37ec0548311078a) (w 0xb2405280710122 0x150c5d8855f14f6 0x2965da834f03ce 0x2d2c5928b771bed)) (q (w 0xe3c4d780971afe 0x14845da855f0696 0x3792054ca7b014a 0xff41678229039a) (w 0x82425981c3155e 0x230c054846106d2 0x25c0108b4b164a 0x35fc1a58a310122)))) (q (q (q (w 0x140528521135e 0x157c53d838f03ce 0x3612052cbb51762 0x79c0028c290efa) (w 0x112c04884268153 0x12ec1b383df154a 0x157c1c780050492 0x2ec405280a9176a)) (q (w 0x8261c781e70ec6 0x2192117c34f0359 0x3945a1424f8c6e 0x18a43f1807708fe) (w 0x30c45748d408593 0x2d343e842c98592 0x16843b586bb0592 0x171c193859107da))) (q (q (w 0x1dcc3bf8721156e 0xc8c14d86870dee 0x366c37c894118f2 0x157c48887090cc6) (w 0x29ec29085710a22 0xd3c12481ad049e 0x2a41a581e70412 0x2ec45da8543014a)) (q (w 0x3bc34d424f8032 0x20443f0871b08aa 0x924127887b10b6 0xd2c4268209069e) (w 0x2965d880a50152 0x1f9c40b8d41146d 0xb3c2b486e08153 0x293c010825f1306)))))) (q (q (q (q (q (w 0x158c2f48db504c6 0x2e7c1b4821d070a 0x25bc124834b000e 0x29453283d10a3a) (w 0xd0c2b281ce8043 0x120c63c89bb0c76 0xd1c499861b1246 0x924117834b000e)) (q (w 0x21e2077c02106ca 0x21cc4408d4911b2 0x1bdc55b87208413 0xd2c00c82090cc6) (w 0xf441d98249045e 0x2e8c07780a514ca 0x29941e880210a3a 0x1f9a010c34f014a))) (q (q (w 0x3be42f88170892 0x12ec1b38ba50339 0xcac1ae419d962e 0xd3c0ce883101de) (w 0x2134124822f0042 0x8605280190696 0x25c439886990861 0x38c167817904ce)) (q (w 0xd2c539863919f6 0x2edc28e85d514fa 0x2e741fa83f7045e 0x8c0e183b3078a) (w 0x113450e8071012e 0x299459a84b3095e 0x284c4cf8bf1184a 0x1c010811d071a)))) (q (q (q (w 0x10e459a4021814a 0x8bc59340a58042 0x18ea071c0a50492 0x2b9c64d865f0b9a) (w 0x2b5c3fa832310d6 0x20c43e18b7306ba 0x38c168843d0882 0x2941a58249045e)) (q (w 0x2fc2010c0190042 0x25a2052c091023a 0x38e052838d0042 0x38c04b8dff1015) (w 0xb8400c80a50f86 0x12cc12440218042 0x308a010c021045e 0x24445288cf1602))) (q (q (w 0x43c4cf81a50062 0x38e1768cfc814b 0x233c070848b014d 0x2d940348243015e) (w 0x3841c284b8814f 0x73c0f08035005a 0xd3c45980e3014e 0x37340488031014a)) (q (w 0xd60878021034a 0x1f3a052c9a71ae1 0x47450940a792e6 0xd601a822e81df) (w 0x4761ea8b810b15 0xf240328b8100bd 0x1a2a032c08d140a 0xd5455587010c0e))))) (q (q (q (q (w 0x171c2a78d9b0dda 0x161a0cecd9b0ee6 0x19442fb41c39a3e 0x22c0d14209975a) (w 0x9c5f8421d8296 0x9e20c8501171a 0x182a117cda506d1 0xe2c20f878513f6)) (q (w 0x8a2124ca0b0036 0x10e463f83c70b52 0x98e0dd821c849f 0x12a2117c38b045d) (w 0x17cc2fb8531019e 0x9fc64042c98c6a 0x218c6d0883e85c3 0x138c2278a3e85db))) (q (q (w 0xe1665a8d348623 0x1c7424f89d119a5 0x10c627a8c10871b 0x1bb2172c2e51281) (w 0x2fc24e44498a0e 0x1eb439b813b1126 0x127e00c8dfe8897 0x196a1f6c3ed11a5)) (q (w 0x23842e844b98b02 0x132e00c88ae8977 0x115e22b80f70ed1 0x30b22b2c4bb1955) (w 0x8145dc45698706 0x16063c08884840b 0x64a2d0c3630f35 0xecc18345a98282)))) (q (q (q (w 0x359427a844d09ba 0x16e62888b8e860f 0x36222e6c5ff0e65 0xc8c35a45e986ca) (w 0x18e62c88c948c0f 0x1e8449684c30ec1 0x219a261c5ff04e2 0xab461f46518ec6)) (q (w 0x30fc24782ac8cc7 0x16fc43342ad8296 0x16fe03583a4891f 0x2ae2337c43b1b4a) (w 0x1a6646783690702 0x19a218bc31710cd 0x13cc59a469b8b22 0x1f6c0798bf28d6b))) (q (q (w 0x1be61b58cc68dc3 0x178c2fdc5fb10cd 0x14ea380c44d0a22 0x25fc64e471b99d6) (w 0x1c8658688668e3b 0x16a2398c90310cd 0x6c53e45a9810e 0x1d8e36d8ad28e67)) (q (w 0x222c43347698586 0x23746f4835c8ed7 0x172a1aec019106e 0x366c3b9854f085a) (w 0x166c315442d8032 0x641aa82e305ce 0x640438ac08b37 0x1df607987da8c57))))))) (q (q (q (q (q (q (w 0x18da1aac01906a9 0x90c56f46378032 0x2f3443a4245848a 0x11542ff88ba8f0b) (w 0x504477479b8032 0x4fc1dc849c8f47 0x115e09d84568773 0x1eb61e98b251a89)) (q (w 0x189a3e7c0790f79 0x94453446278032 0x1ec600c87b104e2 0x219a3f1c51b1431) (w 0x177c148446d88da 0x9fe13f88668523 0x219a141c28310cd 0x18544334285850a))) (q (q (w 0x186630c88668c2b 0x219a2fac5f510cd 0x17dc43345f38be6 0x146e28d88668bef) (w 0x219a311c5df0c45 0x177c290487b91d6 0x17be2f788668a43 0x219a2f8c5f110cd)) (q (w 0x641ad45ed8bda 0xa3e2ef828e86b7 0x219a23cc5df08f1 0x185c43346118c22) (w 0x18c600c86308c2f 0x18b2319c0190c65 0x64317462d8032 0x118e23188668c5f)))) (q (q (q (w 0x219a233c46710cd 0x177c23b446b88d6 0x11ce239886688ef 0x1722238c47110cd) (w 0x642e245c98032 0x171e00c85c68b8b 0x1922323c0190c8d 0x177c14646498032)) (q (w 0x184e3098866851b 0x219a144c28910cd 0x641ab4287850e 0x172e00c85ca86af) (w 0x219a3a1c5df0e85 0x177c4f048819402 0x147e2ef851e910b 0x219a445c5df1391))) (q (q (w 0x29f44334893945e 0x191600c8644915f 0x219a45dca8510cd 0x177c56e48d3951a) (w 0x238657a886691bb 0x1a2a451c8a310cd 0x642a9468b8032 0x183600c860c8aa7)) (q (w 0x219a475ca2d10cd 0x2a5443348ef94da 0x250657988669207 0x2c4a4b4cb6310cd) (w 0x2db443349738bbe 0x1e1e3c3886692f3 0x1eca4c1cb9710cd 0x177c57547b38032))))) (q (q (q (q (w 0x27265fb8866933f 0x1b024f0cb3f10cd 0x23c443346c18032 0xdd61ba886691e3) (w 0x219a4fdcacb10cd 0x121c4334a019812 0x18862ef8620890f 0x22c237ac5df0de9)) (q (w 0x177c48f48b18032 0x25b64b68866923f 0x219a49fc93f10cd 0x29dc4334a139682) (w 0x25964b28866943b 0x219a516c5df16d1 0x177c60948a7914e 0x28de61c8866945f))) (q (q (w 0x219a3d3c7a710cd 0x6436f4a3f9856 0x293e62288668dbf 0x143a068c0d110cd) (w 0x177c312450f8032 0x296e64888668c4b 0x219a534ccc110cd 0x2be44334a6d998a)) (q (w 0x29ce539886694ef 0x219a53ecc8110cd 0x640d34a85993e 0x2a365f68866834f) (w 0x23624e7c9cf10cd 0x6467848d98032 0x142e00c850a952b 0x24b2120c24110cd)))) (q (q (q (w 0x34f4433492d8032 0x27962ef89e49573 0x219a560cd8b10cd 0x177c6b74acb96b2) (w 0x225e00c889695bb 0x2ef2574c5df1b1d 0x177c58d4aeb8bbe 0x2bd62ef8d8495e7)) (q (w 0x360257cc5df1ad5 0x177c1754b0d8bbe 0x2c4e6bc886685d7 0x163200dc01b10cd) (w 0x3564433458d8032 0x1bc600c86f09637 0x2d7a00ac0190029 0x641794b3f8032))) (q (q (w 0x2d06672886685e7 0x219a5a1cdb710cd 0x645d74b4b96d6 0x1dd600c8774969b) (w 0x1de2590c0191641 0x1eac43347798032 0x2ad62ef8ab48f57 0x219a3a2c0190e89)) (q (w 0xbec43342ef85de 0x2d662ef8be285f7 0x2eda5afc5df1b51 0x177c4f14b638bbe) (w 0x643b049e38032 0x2d962ef8d928ec3 0xcb244ac0191129 0x369c433432d8032)))))) (q (q (q (q (q (w 0x2dae5ca886696d3 0x219a205c5df0815 0x251c4334b6d9b7a 0x25464a88866928f) (w 0x219a50cca1910cd 0x645314b7798ca 0x2e3600c8c9294c7 0x192a5c7c01918b1)) (q (w 0x64471464b8032 0x2e566ea886691c7 0x219a514ca2910cd 0x22ac43349ff93fe) (w 0x644da48ab8032 0x2e5e6e98866936b 0x219a5d1c0191bd9 0x32a443342498492))) (q (q (w 0xb9600c82e4975b 0x219a572cae510cd 0x646f142e185c2 0x5660ac8866975f) (w 0x219a5d8cdf110cd 0x8244334bb597f2 0xbb600c82ec8413 0x235a409c0191025)) (q (w 0x646fe48d78032 0x6ae0d58866976f 0x35a0cec0190339 0x6436a40d78bbe) (w 0xc4600c83108dab 0x214600c85df10a1 0x219a5dcc5df1be9 0x641c642c98592)))) (q (q (q (w 0x2ef66fd8866871b 0xb52225c0190895 0x6416f42d58032 0x2f36659886685bf) (w 0x130a5f1cc0710cd 0x177c37040198032 0x177e5eb88668987 0x219a370c73310cd)) (q (w 0x6fc4b047338fc6 0x12841d7802c8fc7 0x127225ecd4d097a 0x17fc31746d98db2) (w 0x219e3e98b268c5f 0x187a0bfc05902fd 0x187e32d86590b62 0x25866ee851318e1))) (q (q (w 0x2b4a5ebc32b0c8d 0x14745394bed925e 0x22c44194bf385de 0x256c4fb4bf7906a) (w 0x5f25fcc80d101e 0x2d72063c0c702d6 0x1a742e34c078a8a 0x349c40c469d8b92)) (q (w 0x299a604c8351066 0x1e2423f45b78b6e 0x304e16c871494cf 0x1a2a611c271171d) (w 0x20c0c94c298bfa 0x30ae1b18d428107 0x196c616c3230ee1 0xf2c27889729863))))) (q (q (q (q (w 0x120c4b94c3986ce 0x191a622c4d7187f 0x24062ff86e71202 0x282262cc129015d) (w 0x17da249c3670926 0x90c1a44c6581a6 0xaa615482fc98e3 0x17ca63fc2670bed)) (q (w 0xf2c58d4c81889a 0x229c1218c889923 0x324e2d98c8996da 0x20e41a6849f1029) (w 0x2a0c3fe87cb16a2 0xea427a825b0366 0xd621d4c9330b66 0x9940d98c958646))) (q (q (w 0xea432d892313ce 0x2b4c37b85b31206 0x242a1d4c5b31912 0xb64593492380f2) (w 0x13c459187db1913 0x2d6e2228b5a993f 0x158c5ad81b3193d 0x327e27a85b31266)) (q (w 0x175c64f86350fe1 0x16cc64f865b0486 0x269416d83548baf 0x9c434483090dee) (w 0x28b419f832315a6 0xcfc41883a90bae 0x2ee41d485d7145a 0x1d821d4c3a90bae)))) (q (q (q (w 0x90c51645d784e2 0x2eac1b483ad0bba 0x1fc42d98a0b0916 0x28ba1d6c1cd1116) (w 0x242a3f8c1cd067e 0x30a432b4c9f80e2 0x6c2654c8690b66 0x8242fb80cf0926)) (q (w 0x279c30b8655090a 0xd1417e81b31816 0xacc1d68ca9067e 0x6942d981c9039a) (w 0x110c45281b08413 0xd142d981b31816 0x269c391856c85fb 0x195c00d82490c2e))) (q (q (w 0xbf42d98a2d0cb6 0xacc49b83a90412 0x218467988aa8413 0x138442688550fea) (w 0x1ebc3a78b6d0dc2 0x2f8418a42fd907e 0x147c138892d1ae6 0x2b4c344883105fa)) (q (w 0xea42d981b30f1e 0x90c1a28cdb0646 0x196a17ec209067e 0x22cc1a688310c02) (w 0x6cc12d85650f1e 0xbf62d983a905fa 0x99218ac56316b5 0xc562d9831515ce))))))))) (q (q (q (q (q (q (q (q (w 0x6d413284f91645 0x82610482fd062a 0x130a17ec1c9186d 0x2c8c42687af0e4e) (w 0x229c13284f9166a 0xc561a283a90b66 0xc5618a82091445 0x24c21d6cddf0a55)) (q (w 0xca4496449381fe 0x1d6c54e847e8987 0xb5c35586810f12 0x1806593856385a6) (w 0x824118863d0b86 0x1c8e3d7897f0e9e 0x2f6a3c7c5e51749 0x210c455c6351576))) (q (q (w 0x248c3e34a9d8b66 0x195c30d8a9d0b6a 0x144c479833f0cb6 0x1e3c31485b30e46) (w 0x212c2ce47238a3e 0x16762d98a2d0fe2 0x253c491c4b31099 0x210254ec8571bb6)) (q (w 0xb643ee8a9d1156 0x196c32b84e1164e 0x1c8c419886d067e 0x16cc159859d0f1e) (w 0x167628f83a90412 0x1c8e6a984c30fed 0x83c4dc80c50ac5 0x275c18482db026e)))) (q (q (q (w 0x18f42e183290ef2 0x9c428f82090462 0x1d3c56986890dee 0x167439187af12fe) (w 0x1fe2062c3a9062a 0x1e3c0cc41378a26 0x6662d986570bfa 0x26e416d81370ac5)) (q (w 0x664191823d08a6 0x1d3c4bf8723018a 0x147c2ce82710f5e 0x824118863d0b86) (w 0xbf2062c3a9062a 0x195c51685fd15de 0x24dc23d41378b66 0x4dc66d8ad30dee))) (q (q (w 0x82415982ff04e2 0x1ebc4bf80c5062a 0x32b4486865a826f 0xbf42ac8cdb0a42) (w 0x227442a41998b66 0x1fc409b883085fb 0x16cc15980c50332 0x2c9a062c3150752)) (q (w 0x1dc209bc2b31096 0x229c34f41998412 0x3142d981990646 0x1d32062c209164e) (w 0x37046b0884d01ca 0xd0c01c82ab0bbe 0x20fc6ed88628333 0x115414285f68413))))) (q (q (q (q (w 0x16943268209089a 0x13d442a84e10332 0x23a457388a5109a 0x2c5a0ccc4f9035a) (w 0x6660cc8ae709ea 0x82612d8069016d 0x73c12e85670bb5 0x279c01c81990412)) (q (w 0x69447481ad15ce 0x17da0ccc8b309ee 0x50430c88310506 0x1cac39b82ed0a0a) (w 0x9740e78709162e 0x12c453a884d12ce 0x279c01c8209161e 0x23a40d6885506d2))) (q (q (w 0x13dc0cc84e1034a 0x202c45984f909ea 0xa0e3d889068333 0x1d8c60f874d0dfd) (w 0x20c449d884d0efa 0x6b2155c1ad09ea 0x2ba155c2ab069a 0x189c10e4315875e)) (q (w 0xea608a86b0843b 0x114e1d484791465 0x68c0388b3f15a5 0xea422980b90292) (w 0x69416c8271043a 0xda41a688311276 0xaac0d687db036a 0x6c427b84f509f2)))) (q (q (q (w 0x2c4c06780d0843b 0x31fa155c8f11196 0x120439a44538bfa 0xe74294445188a2) (w 0x5160a28dca8a0b 0x3272146c2a30519 0x1ee42f54529864e 0x1f6c64488208acf)) (q (w 0xd5a2efc1b50b3b 0x1cb4384435785b6 0x32dc32187608c33 0x189e1388455125a) (w 0x2582321cdd713f1 0x8d410f464d8b26 0x1ac6191879c8d3f 0x23a237fc26717c1))) (q (q (w 0x1c9c24d415f82be 0x23446ba47238f5e 0x233c21045e98bd2 0x10a42e4472d811a) (w 0x1df654c88368ef3 0x113407287231099 0x16c0bc44a38946 0x6fc52c472380a2)) (q (w 0x69439188b28f1f 0x1446b383688e47 0x233c046872d0792 0x129425688c880a3) (w 0x129623c801a8793 0x19e0338d3f02f9 0x12961b384f30949 0x25ca396cb31152d)))))) (q (q (q (q (q (w 0x2a423d8c3670796 0x13c457247f1926e 0x126c2268730913b 0x1c24389872b04ce) (w 0x12840ca40f381e6 0x232615c8b269157 0x2ed2468cb9b1669 0x35d2478c51b1662)) (q (w 0x24361c583d116ea 0x16945d28b9b133d 0x1e063c0841492cf 0x2fa24b9c61306d1) (w 0x150c31949d78466 0x1ebc393819093f3 0x2a5e28d838494b3 0x11b41e88c6d138d))) (q (q (w 0x1a6e34d8940953b 0x2f8a276c4ed1171 0x348c6554aef91e2 0x146c52e8a6d1372) (w 0x29b6505891494bb 0x146c4a083fb1639 0x2d6e31a8374963b 0x28725cdc46b16d5)) (q (w 0x15bc015800b07aa 0x146c2e081c91712 0x285e2508a168057 0x2ca25bcc38316f1) (w 0x2f8e28d81cb04fe 0x2f8c6e481e30515 0x19725f1c51b0f56 0x31d227bc48d09ee)))) (q (q (q (w 0x197656a83d11b32 0x58a56ac3cb06d1 0x30ba0b1c4dd1802 0x11844e34be99ab6) (w 0x11046124c0b86d2 0x13ec2428c14984b 0x13ee2b087aa890b 0x2ed205dc1170175)) (q (w 0x294e28d811794a6 0x150c49b8c1b10d1 0x19440f38b5b1146 0x228e28d83911146) (w 0x28341b185e5140d 0x1b840058a291582 0x16ac4a083c7079e 0x228c28d8a53176a))) (q (q (w 0x11c44e488d28bcb 0x311c5f146e18a36 0x72c6944a078516 0xd8c1fa8a071426) (w 0x228c370851b176a 0x169c00583f51a96 0x228c3708bb50a36 0x14b446b8bdc940f)) (q (w 0x34940588bb311ea 0xd245f18d510416 0x146c4d88a13039e 0x236c45f420b9016) (w 0x5fc41f808704b2 0x7444c582b11a4a 0x72c13f8b890bea 0x281c1a7880b0416))))) (q (q (q (q (w 0x2e0c02789470b4e 0x894113894107f6 0x1b84005805900ba 0x107410783671146) (w 0x73a027c51b176a 0x5fe28d8a7114e6 0x5fc4ac84a10f4d 0x228c0048225044e)) (q (w 0x13c28d8bb5083a 0x724619417f8bca 0x17ec3d5828503d2 0x11c45148ac10592) (w 0x228c027817f0016 0x179428d8bb5083a 0x3446d188ca809f 0x2ed420e804f147e))) (q (q (w 0x379a027c51b1146 0x2a620bfc5070dda 0x520f4c8451a1e 0x19c2105cad3010e) (w 0x21f2042c08500fe 0x3c212cc8271506 0xb26426827f81ca 0x1da0ddc1bb1795)) (q (w 0x1d32250c18d19ba 0x152c31645e581fe 0x1b8656789b28a97 0x11ea45fc2271371) (w 0x1b846dd42e985d2 0x13f41fc806488f7 0x19f42cf44fd8036 0x3c1f480430472)))) (q (q (q (w 0x7040b78c69017e 0x1a5449a807715b2 0x1bb437786970e5e 0xfe451c416f89ce) (w 0x1dac28e8df71186 0x35406980cd1196 0x8e60358d62819b 0x239a273c0ff06ed)) (q (w 0x42460a459f97da 0x1b8628988748d2b 0x2c9426d87b10335 0x68c0388b3e8337) (w 0x24c0d146ef834a 0x13046e341bd837a 0x235e08a804e8983 0x1c4a46dc4711b89))) (q (q (w 0x22ca229c68b08a6 0x73412248f58306 0x109c1b58190848b 0x14c426844d07a6) (w 0x250623687af0e4e 0x11344408a591099 0x137c2338d7506d6 0x127c3db494787a6)) (q (w 0x2ab424f87bc8f6f 0x2d443f447b78f6e 0x1ede45987b71006 0x63c503ccf706b1) (w 0x2b4c34386f7125e 0x233c68c4a138e12 0x357447481ad02be 0x2400281a51166))))))) (q (q (q (q (q (q (w 0x20c4531886a9453 0xb3a51fc34b115a 0x17040e481ed18f2 0x28fc2c589fb1572) (w 0x1427a88f900aa 0x28a44a384e10946 0xf4c26e84df08ce 0x1eda0f6c363069e)) (q (w 0x23e4046834b00e2 0x218a0f6c34f03da 0x1b046958d490cce 0xf4c26e84e100e2) (w 0x1fb41ff811d094e 0x25943cc8d5d06d2 0x28a44a3834b03da 0xf4c26e84df08ce))) (q (q (w 0x22543e341ed869e 0x282c2114667901e 0x55402989411376 0x241a5834f03da) (w 0x6bc54941ed87a6 0x1b0424f8a928d83 0x2b5a360cc770f7a 0x1eb23dbcc771b9a)) (q (w 0x2c1c426836b0fe6 0x7440388b650a82 0x2dcc62b88e70ffe 0x2b4c395892f0f6e) (w 0x218c0f682190e12 0x1ede36081ed0a42 0x2b4c497807111cd 0xcac5d7812f094e)))) (q (q (q (w 0x31dc3db87cd0f8e 0x3082360c6c107a6 0x17a61c585e90906 0x7b42f482eb0d81) (w 0x12546bb840a8d83 0x1ede0f683d30012 0x23a46ae87ed0ee1 0x21345d08c77012a)) (q (w 0x25061e986c10f6e 0x12b443482e90fb5 0x6cc56986f7166a 0x269c21c84610f5a) (w 0x21345d08c770846 0x25041e986c10f6e 0x225440542e98696 0x1fb469786c18f86))) (q (q (w 0xbac205812f02aa 0x32d41a7851f0bd2 0xf4c0048c7705d2 0x56c69b42e983da) (w 0x225448887c885d7 0xd72175c2eb025e 0x1fb40ad82e91222 0x22ca1aec15b1166)) (q (w 0x1fb469b45e9869e 0x1fec3ba87c88f5b 0x2543d68911106e 0x17a41748071011a) (w 0x4cc26542e98fda 0xd7417488f88bd3 0xd761d3841e85d3 0x102c1e98d5d0702))))) (q (q (q (q (w 0x5540f683d30012 0xd72174c34b05d2 0x13746d989331abe 0x7b41e980090816) (w 0xe0461a435d85d2 0xc8c17547759266 0x29244d388cf1236 0x11844598a05110e)) (q (w 0xd3c1e9877509ae 0xd74029815505d2 0x7b61e981ed188a 0x14c0f688871265) (w 0x7b617483d306ba 0xba62338a0b1299 0xbae07f897b0e7d 0x209441a8dbf10ed))) (q (q (w 0x140af435d90f2 0x118647c80950012 0xf4c20f83a715d9 0x137453688ab11f2) (w 0xf4c26f83d3000a 0x1c4273882089af 0x135c426846111f2 0x23e404a880b03da)) (q (w 0x162c5ba8a48812b 0x254029805907a6 0x1ea445887c488c3 0x1a1c40582810f8e) (w 0x19cc1b582ab0e12 0x1463b84271a5e 0x55409781ed07a6 0x2540ad816100a6)))) (q (q (q (w 0x63a26bc4610a3a 0x1dd634380ff146a 0x118428e82ab1aed 0x1ea60f6809502c2) (w 0x274c3878595077d 0x264c40c867f13ee 0x3dc4608825104e 0xefe33289df01fe)) (q (w 0x264c3f58bbf1031 0x2b4c3448155025e 0x11840f6809502c2 0x151c6ab88b08f5b) (w 0x20cc60481db0cfe 0x1fe23dbcc23106e 0x3d43db88350986 0x63c00783bf0f5a))) (q (q (w 0x1ebc49886870e9e 0x12fc20387a90e12 0x135c0aa812f007a 0x7b404a816108c2) (w 0x130e0ed8c56877f 0x203c40688030432 0x55445947ad9002 0x22566bb80948ff7)) (q (w 0x1edc47cc2730585 0x20cc41a808103b6 0x2b4c36d8283120e 0xbca141c7af0e9e) (w 0x225424a82830312 0x20843d48ad3125e 0x118426b87ad077e 0x4bc0f6803d080e)))))) (q (q (q (q (q (w 0xf604a815b02c2 0xa0e04a815b0ff5 0xefe04a815b1015 0x24c2230c329175d) (w 0x4bc50f87090eea 0xf4c01e8795109a 0xa0c0f6809500a6 0x14c21182e9077e)) (q (w 0x25402c83d3151a 0x26fc26542e9807a 0x221417589931032 0x244e38933089a) (w 0x109c1b58887025e 0x1e5442683bf0506 0x7b402983d3007a 0xba604a816105d2))) (q (q (w 0x2064415832f0995 0xba424989930fd6 0xa0c0b08155025e 0xf43ca884d077e) (w 0x7b404a805307a6 0xf45578df6807b 0x25402c80530846 0x31cc005403d87a6)) (q (w 0x11b426d4095807a 0x7b60188b0082c3 0x2d72141c26701b1 0x47412742e99bbe) (w 0x2b4a08ec4390b4e 0x178415f424f802a 0x2e7215fc2db0c62 0x14942e3432f9416)))) (q (q (q (w 0xefe2838c570ee6 0x2c9c19982e70cf1 0x141c3768b190ee2 0x371c2fe8c8087a7) (w 0x11418544939152 0xadc49844d78612 0x31d404a42b78dbe 0x178628d87a68a4b)) (q (w 0x1dd603483450301 0x1a2460f83530611 0x9c43d78ad30d06 0x1e061b987808f53) (w 0x187a3d6cdad104d 0x24e21a1c34315ce 0x85c4c6461f84ba 0x85c49547b78422))) (q (q (w 0x1a2418584cb0422 0x328c0e3430b95a6 0x1da630287688fd7 0x1c123fdc51b1651) (w 0x1dd40e747058cea 0x444530477581b6 0x221e5d78862910b 0x3c244ac60518ad)) (q (w 0xf345bf43c98792 0x24e65928c909237 0x167e431859f1061 0xdfa4a0c47118c9) (w 0xe6c14f82330d5e 0x74c60d868b0f3a 0x104c12b825505b6 0x1c245698719125e))))) (q (q (q (q (w 0xa7e038800d1216 0x17541bfc5a705e5 0x150c2148bb30a7e 0x1c416d8c1b053e) (w 0x2b4c49780250046 0x12544348821107e 0x12cc1a7834d114a 0x12a204bc08f012e)) (q (w 0x1ac432c429f96c6 0x13342fe886b15ce 0x12cc43482db0d16 0x6cc6c6834f1042) (w 0x1f5c67e828a8d5f 0x21a416d868a8faf 0x20842fb84b30bfa 0x69400f87d7142e))) (q (q (w 0x363425681b3000e 0x15b408d837e8d17 0x24bc1b484291766 0x46c209437f95a6) (w 0x20fc384871906fe 0x95c10c87ce86ff 0x14fc43181d118ae 0x306c2a1837f009e)) (q (w 0x2b4c497882105b6 0x95a1bfc869107e 0x150c29f81d10236 0x2b4c49782db1836) (w 0x103424e411b907e 0x46c430890b0f82 0x21a4384873706fe 0x1a2c25484b3089a)))) (q (q (q (w 0x6cc0a686af095a 0xd341a78821107e 0x2fc46c681a3025e 0x46e0d28119012e) (w 0x2f400186910205 0x76c24a89ed0582 0xd4c16b830a8007 0x235402080031096)) (q (w 0x2b4c36d892f1216 0xff405640039042 0xc4304103816a 0x4840c184b3001a) (w 0x68c097834d069e 0xe0d28119012e 0xa5c05e85511899 0x306c69582c10f3a))) (q (q (w 0x26944f382db11da 0x315c057892f0db6 0x13c0b4806b15a6 0x34003800502b2) (w 0x208425984ad0346 0xe4401681d1069e 0xc452811b0062 0x4640d28097069a)) (q (w 0xc8c4e687ec801b 0x20c4138892d0ec2 0x3414f86f5029a 0xc1c884a9089a) (w 0x68c410834d025e 0x1c0d28097069e 0x5340d840038232 0x6d2006c1a50346)))))))) (q (q (q (q (q (q (q (w 0xc006802d811e 0x1c08c8391053e 0x215461d86d8801b 0x67c5f8809790c6) (w 0x11b4027844d025e 0x3408c83910952 0x3401681a2801b 0x360018119034a)) (q (w 0x218a016c0030059 0xd3c41088311846 0xb40d1812f069a 0x6d208dc1a50232) (w 0x16fc1ed41218006 0x6c40a6829f16f6 0x2fc408d815d0242 0x147c01681a3069a))) (q (q (w 0x4640038005034a 0x2152016c00d0006 0xe94254844d093a 0xecc5bd83db00d6) (w 0x1c2439b812f000a 0x68c00181b1029a 0x69408c808f17e2 0x14744b6863a8237)) (q (w 0x98430a85a70b9e 0x10140198245039e 0x1ac61580af0166 0xebc68081ea8067) (w 0xcc4f88369097a 0x6c1a7800d000e 0x68c00181b1029a 0x46c04781a517e2)))) (q (q (q (w 0x46401684a90906 0x8f40e68ade801b 0xfec04b858b0452 0x279c1d3844700d6) (w 0x12a42268483001a 0x53400d812f000a 0x68c001834d0362 0x46404781a517e2)) (q (w 0x221a006c11b005a 0x8a456f858b0646 0xfec08182451396 0x694223836700d6) (w 0x2cfa019c8310362 0xaf4389825101d2 0x12342fb82670ca6 0x1b6c23184ab0fa6))) (q (q (w 0x279c019409795a6 0x25c1b4806b015e 0x46c006801f0712 0x6c4418814d0036) (w 0x20845f8812f0fb6 0x23c1a7834d0346 0xc08c8005034a 0xe00181b5005a)) (q (w 0x6b447481ed1149 0x2ef400181a51636 0x2c9425881ac801b 0xc459800d003f) (w 0x6b421988b2801b 0x2624430402d8006 0x14fc26a84050b22 0xce012802315c2))))) (q (q (q (q (w 0x97417980e3039d 0xcc28f886502ba 0x8c08880050a7e 0x91c2838773004a) (w 0x24bc57084d5080a 0x34259886915a6 0xb4057807102ae 0x22cc452806b016e)) (q (w 0x23a40d68031034a 0x173c5f240338006 0x2b8426a84050066 0x2bc05b84b3005a) (w 0x69445988a500d6 0xc47481ad0062 0x218c2e6886a8067 0x22cc561834110ca))) (q (q (w 0x167a047c3230006 0x9740478c711456 0x5f406f8243039e 0x2dc03880330fc6) (w 0x2294434806b015e 0xb400681a50966 0x6b447480311166 0x80450a400d8006)) (q (w 0x602016c0b702fa 0x37c07188850552 0x444104825d039e 0x69401880b70966) (w 0x23a445988a500d6 0x10742cf40338006 0x90c16782290be2 0xd2c0b580c7005a)))) (q (q (q (w 0x8c0388007000a 0x69405780b71396 0xb647488b300d6 0x16ec4738ac71061) (w 0x17b4202892f048e 0x14f443183e115a6 0x208464f8861009e 0x12940198be5005a)) (q (w 0x1c0028ae115e6 0x1c42598111001a 0x24405b80250046 0x1ac0d28031015e) (w 0xc47488b3114a 0x23a2006c003035a 0xc40d640258006 0x2182012c003004a))) (q (q (w 0x21a421483910d0a 0x12b44f388650966 0xc00688e9035a 0xc57e81ac805b) (w 0x21a421486848067 0x12b44f388650966 0xc00688e9035a 0x144461d8bd8811f)) (q (w 0x1c4011856f0a7a 0x31c41a481030392 0x5e443180df0b26 0x69423c816b009e) (w 0xe9c45980250852 0x233c41f83fd0966 0x23a425689e710ca 0x23c430800510d6)))))) (q (q (q (q (q (w 0x3450583fb0caa 0x22940168033000e 0x9600181ad0222 0x2c6c2ff85b90e69) (w 0x21ac0478861004a 0xb4019844d0caa 0x231c25988691416 0x12b44f388a507f6)) (q (w 0xc00688e9035a 0x141c3c8862c804b 0x21a40f2853d0a86 0x17b400181ad0966) (w 0x22f443083910952 0x262c3118345039e 0x22cc01285fd055e 0x219425988690222))) (q (q (w 0x23a40d684ad13ce 0x218a012c003001a 0x1a144308b1d0eee 0x219425988690852) (w 0x12b446388e913ce 0x6b41a0886b001a 0xb600188b3004a 0xb44308b631579)) (q (w 0x1c0128c110d0a 0x282c08888b30852 0x219446384b310d2 0x23a40d684ad13ce) (w 0x81a012c003001a 0x218c1db87090e6e 0x12a42268479163a 0x215434288610722)))) (q (q (q (w 0x10a4003865b1822 0x231c25988690222 0x20fc4f3886507f6 0x9447484ad119e) (w 0x22941fe81a51416 0xc0d688b3001a 0x20842eb884a805b 0x14fc01981e7089a)) (q (w 0x18b443085430722 0x1e4426685ff0d0a 0x222c32f850710d6 0x37c01680c71636) (w 0xfec43280250302 0x21a44f388c707fa 0x282c25984ad114a 0x10a40d688b311d2))) (q (q (w 0x6940028003001a 0x11bc0a884d88007 0x34490800a801b 0x22cc00f88b30006) (w 0x5444cd886a801b 0x229200fc8b308de 0x7c0058025879a 0x7e00681ad0006)) (q (w 0x1e3c0be80df18e1 0x940d6402d80c2 0x5ec15181fc804b 0x36c2378dc50866) (w 0xc0d280250016 0x9631e88b3035a 0x554019c1510015 0x22cc006801f004a))))) (q (q (q (q (w 0x454085400d8006 0x7c001800a803f 0x12c45bf4025801a 0x69408681a300ae) (w 0x98c0728c12811f 0xc5204bc7db036a 0x25c0b08b25074e 0xd3c04580611042)) (q (w 0x9404781b51062 0x2a012c00d034a 0x6cc08681a30116 0x7c00180250362) (w 0x34492800d034a 0x30a44a0400d8006 0x12cc4ce8869125a 0xca4097834f1042))) (q (q (w 0x20c400681690fea 0x13c3b5401f8362 0xca45d7892d10c6 0xc00587f505fa) (w 0x6f441081b1021a 0x20c4006801f069e 0x7e0d8810d0366 0x3672012c8cf0845)) (q (w 0x25c43cf873718d2 0x16c428387090fda 0x164463182030b4e 0x2bc01c8369080a) (w 0xfec2c58886811f 0x13f404783a706d2 0x20840068025125a 0x13402d812f069e)))) (q (q (q (w 0x7c04581a300b2 0x6940d8810d0366 0x12b441887f50652 0x6ec005401f8362) (w 0x83c44a404d8752 0xf5402f879500b3 0x24c026814b00c2 0x23e00f834f0006)) (q (w 0xb6438a801b0559 0x98c072810d0fb6 0x694418834f1042 0x36414688d6812f) (w 0x374245816702f6 0x2c026814908ca 0xd3c00180970752 0x7c006808f034a))) (q (q (w 0x12ac2298868811f 0x128c3ed82d90e2a 0x13413180e5021a 0xd3c41080030126) (w 0xea026c01f1062 0x43402f822b0476 0x52c131808b00c2 0x36419186fe8077)) (q (w 0x119406e848b02f6 0xec1d4800b0292 0x23c431804d07b2 0x3400181a51062) (w 0x198a01dc367003e 0x5244a5404d8296 0x5243778ad28117 0x23e1a788210172))))))) (q (q (q (q (w 0x20c204bca3306d1 0xc131800b011e 0x1b54435408f803e 0x6a06ec86301b3) (w 0x19bc34c40e98e2a 0x1f6c02682d901d2 0x39408683a90342 0x208401d8831011e)) (q (w 0x7c00681a5069e 0x1360a58d908077 0x11c4290832f1149 0x218452685010716) (w 0x6d400182b31216 0x5240d180711276 0x43402680030016 0x26a047c1a5036a))) (q (q (w 0x2c00181a50292 0x26e0da810d0006 0x21a4074c2db0999 0x104c1ff8bb3153e) (w 0x2b9c38c886b090a 0xdac1c3870915f6 0x20840388af9053e 0x240a5834f0346)) (q (w 0x23c00d883f0136 0x6d40868003034a 0x40e16d879c811f 0xd3c41084b310d2) (w 0x68c025817d0646 0x3404781b5021a 0x69401d809b0296 0x327c211404b803e)))) (q (q (q (w 0xfdc1fe891510c2 0x2084452800b0116 0x23c025804d069e 0x7c01d81b5021a) (w 0x7e0068003034a 0x1c5201dc32b0f41 0x11e2025c92d06a6 0xd9c1fc83fd1296)) (q (w 0x21542148580809b 0x22e1b5883f001a 0x1dcc3cf84e30b35 0x2b4c28387a10dee) (w 0x21ac1958865085a 0x22c431804f133e 0x12cc4f383fb10d2 0x44c50584ad114a))) (q (q (w 0x215441888e9035a 0xe5400f883f001a 0x13a045c39f0006 0x21a42c088630032) (w 0x6b421484b30052 0xc1ca836b107e 0x11e200cc86b073e 0x62014c04d01aa)) (w 0x22c410886b0656 0x7c418800d10aa 0x33 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,14429511713),(6,120410953170977),(10,238046415151118),(12,76170259677038918287966241),(13,995415378846400626),(14,15436406921),(15,118209983537185),(16,136903090692231),(18,954876934013198478),(19,8523413693780991590568),(20,4422090243951269800677452645867635),(21,23021416407076794149391889443272594995096633622642),(22,41875144457904848849307853798786605195),(23,1139531660124422176),(25,986374640459923590),(26,113811735502881),(29,563016481593065531),(30,14698537099),(37,4243016879569996300310),(39,1058472920454709362),(40,64080706283422559432220811),(44,15436529835),(49,3948013091777675517966),(50,936862535705043083),(51,507612241893141447603477659787),(54,9334975834338937225364),(55,1121528813870399654),(59,1288047087694594070),(65,10551893411576601034759),(66,213860313350159),(69,64987474471160065862066209),(74,1058466873409659014),(75,968390482211733654),(82,614091105900292572029103235270),(83,8707921659766699933834),(84,5801393134317497642352485331558432),(85,9335174025161289031864),(93,8523382168583600005267),(98,139104395567159),(99,4462669911486872350414054800588938),(101,1049465171377447046),(102,69521315270104604231188594),(104,986406526230118514),(107,950359589014364275),(108,138545646231607),(110,138554169057335),(113,55315034689386229911437448),(116,68727597850679),(117,1414190210337841178),(119,968389382498607239),(120,1040449725315334286),(121,76473745082632192691462169),(129,8120664119),(139,9335110974218226589810),(142,1085496716705767610),(143,1135039063399309484),(154,9150287688078612226075),(155,1116994966062030880),(161,981897982156300435),(162,4243160996958571937803),(163,27202970889757340920266758),(174,1058470170803519626),(175,7637663695530825400353),(176,990912328974418034),(177,66499000662538279307149450),(178,4462669911486872350414054800654482),(183,436943330585811472800078855681969345478671),(191,1117024661197520928),(198,1288047087694561294),(199,1288047087694594062),(200,188022327492678),(201,1288046537603203086),(202,126458200121478),(203,127008760782983),(204,1139543211708235809),(205,581898015048859899945064489075),(206,37783396483989136042557480),(211,111234457600773039487164461),(213,8080642293117458972786),(214,10604445729),(216,10470228001),(217,10470162465),(218,10201727009),(224,1558296054712582170),(225,9298240006267967348906),(226,43432857034774),(227,222104838832168),(235,13208413748962376736809),(238,3800263490556664102922),(244,9150666037732418633760),(248,1612345298024603689),(249,891425031574052344718489616454),(251,118211661652110),(252,9187564045975429071030),(254,623988277582909994478114914452),(257,72543223797119520225738892),(258,127006882013353),(261,5301862431),(262,8892371075658583056529),(270,1139532211961094177),(279,8523364152535823220878),(284,61964384938171274156474513),(287,70729835063185730297741448),(288,1058472919582482546),(292,1040453024588947570),(295,2147737614),(300,1117024661197946912),(306,1139543211641249949),(308,56630687948822),(311,11437373171306787553299),(315,17531416866987303042629638),(317,34456525938062699905761286),(319,1040449725315268631),(320,1288047087694594065),(321,7748326147773932134451),(322,99517816004722),(323,100617327632498),(324,102816350888050),(327,819754100241612915),(328,837768498751094899),(341,8338914727845095194738),(347,18136064266755552825303066),(351,113650464570099624745295894),(356,1040445322906222615),(362,299615947804099218073278840870),(366,1396182408629731369),(367,270248416054083610),(368,68312352552513623454531698),(370,2751725593),(372,517972787999858726),(373,26297162157928485549760538),(374,1053955568677117978),(375,9187564043223428407410),(380,1121530463137374361),(381,5111783787106199814651092227203186),(387,503678055741790088286143465109240276279323),(392,4612167953621134778447),(395,9335174026812032729202),(406,14020088509751536082989),(410,1135033560404377661),(411,37478951172067865624117276),(417,1139543210299138205),(419,1139547609620979900),(426,21475328056),(427,1441218405239021600),(428,21475328032),(429,21475295264),(430,792357796619918102712984354848),(432,36272091640008665385730100),(438,26297235985448724523532298),(439,9335174021863693795442),(442,9187577556224219463794),(443,17594266599438),(446,98531328466168114862940166),(450,1058470171944542394),(454,515045622238861879591110434838),(459,1121530461862592696),(464,121509995208846),(469,128103306305670),(470,57181517660198),(472,138554573168781),(476,12765556771658379026443),(479,508966138433789994),(480,32039633624114613744893962),(484,1040449725315358862),(489,213313645387808),(502,37480722275687667310362664),(504,1053962173599563979),(512,103371201177208933120139334),(513,103367400792108542871592982),(517,8080637785666051260531),(519,1504246261309063238),(520,1504246261309063182),(522,1504245711217672206),(523,113808983597131),(524,1040455773166624934),(525,15435489319),(526,129207784546474),(534,66528037429321),(536,1139531115805499549),(538,3099417838839076028432),(548,321),(549,409868250168680467),(552,517967839459205205),(555,856757880895007686586643243027),(558,1085496717980950733),(559,34458149440711615975153682),(560,58827831746586),(563,120410819158130),(565,117112149532786),(566,120410953375858),(568,118211661160562),(569,120410684416114),(571,963886882650996851),(573,9335137998015014060238),(575,921139219441970303187357696050),(579,9335038901779036323954),(583,1139547608681250930),(585,7627032830268672713277070407032911),(588,1540278906820018198),(589,188022327492630),(590,1558295504352788506),(591,2147737617),(592,14943150779228091572246),(595,986402131404865678),(604,9335043406478376927403),(605,9335137998013872963760),(608,103366958025214777568649291),(609,6912663594),(610,111829881506892948152139803),(611,171154380106678286),(612,8388870173),(613,32989308600346),(614,68727597850680),(619,1414163272303001611),(627,391843406298734606),(630,626472924366164547869290889416),(635,1139540462392541341),(637,9187537021624724537458),(639,109412398870107955571318843),(640,8523413693780991590534),(642,13208332681419567013961),(643,413),(644,10551947470165694996497),(645,4243233078744013463607),(646,10551929453568162258958),(647,409871001766641678),(653,129208120270962),(655,15436898419),(656,15705333875),(658,1058466873409667279),(660,503638508511097502809358146676074482122792),(662,113260302041103),(666,136355079839911),(677,1693419988130259017),(678,12322888959833724805134),(681,113652309244507547402813512),(682,7261726632732959085979889155498082),(683,891425031574052344718489354278),(689,503677388511116232134092336718140674596908),(690,1139543212648005808),(691,111834161457776018038775858),(692,1085494517682487497),(694,9150670557827942711496),(704,481935193277063238),(710,56628540162062),(718,12215058464),(719,15704997902),(720,9335169526511208890573),(724,10551947481162623213590),(727,1058458625931321514),(730,1121528812594897041),(731,9335151492319476555933),(734,9335174029561348718773),(738,1657386792527921232),(739,202317723697256),(740,202317723697232),(741,202317723664464),(744,9335137998013873062076),(745,8707921672962785812686),(751,12215058576),(752,71032915243979706371031154),(754,517963990765592607),(756,270248416054075421),(758,134705409843314),(759,134705409581170),(761,134155586912370),(762,134155586650226),(763,134154512908402),(764,940931148534689195368192213052),(765,124258908258418),(768,503677388511116232134092336718140540289056),(769,8195009592078595304595239553302568),(770,15436529703),(771,111230510555992018222112829),(772,8855491084563197567006),(773,14832722120),(774,113652751979878864227467348),(775,224307486441571),(776,139104933027954),(777,136905641074802),(778,136905640812658),(779,139104664330354),(780,47834259308566),(783,1085494517749325969),(784,9150688572223633391731),(786,138554908246131),(787,37783175023969513712836634),(789,43432857034778),(790,206716307144808),(791,13872514559911175979064),(792,206716307144760),(793,206716307046456),(795,7584153680),(796,1630433372470599739),(801,563012083009683516),(802,544983387359035417),(803,1711436585663037500),(804,1711436585662906428),(805,37782916774041237999403034),(806,4612203994514123972650),(807,8560329705974331482318),(808,1058472919313989746),(809,32438948806682),(814,76171182131347190535807111),(816,1540278906819895327),(818,416),(819,70727990267159723423039514),(820,68726725247035),(821,66528037625912),(822,72846488431799449416040480),(824,213856219643910),(825,8486466158039661658246),(826,216055242899462),(827,218254266155014),(828,213308745809960),(829,34456525915544702910005266),(830,222652312666118),(831,224851335921670),(832,224853617901608),(833,3449143),(834,66528037625936),(835,3514655),(836,3547451),(839,1085496717980688557),(841,936862535503691847),(842,8154429269961918849171),(843,3383583),(845,71032915207917369683574843),(846,911160140858078926698029940780),(847,10994750418568285085706),(848,3547423),(851,216057524879400),(852,218256548134952),(853,220455571390504),(854,3187043),(856,1548344),(857,91277662773430408502935594),(858,1121517817948725405),(860,3186987),(861,3252597),(864,711647909988532250),(865,7674638245172531699743),(867,9298240005717674803242),(868,360331405865336846),(869,98416425255046),(870,34456378341592113233592343),(871,1666430276136091730),(873,1697887849535553558),(875,9335151499467107565724),(877,3547447),(878,3383611),(879,32989308665882),(880,8855491060922825105507),(882,371),(883,14020088512500852293692),(884,13208332681419566997559),(885,175930249535544),(887,1072104134504741746658267897874),(888,50583642456090),(889,68723436568618),(891,3547457),(892,936862531476611143),(893,34759827421229969580310534),(894,846778493143672122828983975942),(896,97863179329587),(897,3285347),(898,179771359182854),(900,428),(901,269898132273184108093777444874),(902,131957099831405),(904,37783101309053013345296398),(905,30790016974870),(906,517946396499173398),(907,175929981067296),(908,3514703),(909,1044962122311057585),(910,69953138594112420575669741950050074664),(912,71335294367430789385797746),(913,8117481710027910766625),(914,515045625596326953934933082138),(915,3449175),(916,2515296122368783587787465577086982),(917,3514711),(918,1085496717980836020),(919,3383643),(920,1139547609016713330),(921,1121525515335147634),(922,63779392733266),(923,3514715),(926,3318109),(927,10551929453568162258970),(928,1058466323049701515),(929,1062974317032202355),(930,3948067152569081397327),(933,129204025663563),(934,63228026216470),(935,3449191),(936,3481959),(937,76171514199766513923932342),(942,8523413693231168536710),(943,3948013107173992423450),(944,63779392602162),(945,311),(946,1288072926217846806),(948,1035927973544738838),(949,8486470661086043594866),(951,37480832969660159670714408),(952,491552),(954,5131994377749018893908951772061841),(955,68727060914256),(956,202324166189164),(958,1080966169043075104),(959,3416435),(960,463918595677175822),(961,132505178595344),(962,9150666053128802877545),(963,9003029041347177382002),(967,66496713050082214595928203),(969,3449209),(971,37783396492986990186774584),(972,986403230916870298),(973,4612231017210795745367),(974,491576),(976,563016481593065532),(977,11585118278274758623263),(979,8338874179505261527154),(980,4243016879570600337430),(981,1058473471284396146),(982,8855274924974552252467),(983,420),(984,8670960626972396986483),(985,517970588104056911),(986,1085494517682217105),(987,2176950011520534855686),(988,127004733890631),(991,1139543212648366256),(1001,136351656902713),(1013,1918659564041710747663),(1014,138550948626493),(1016,93700901424897285605965855),(1017,188030649032774),(1021,8671014676762847412338),(1033,7626810007714714941075601494573086),(1038,3948013091777675517969),(1063,1139539913509134509),(1064,119861129666582),(1065,224308023312483),(1075,136351656902688),(1085,842271545871089778),(1088,986406529451376754),(1091,128646887464986),(1092,1612416773058781282),(1094,936862535235387531),(1095,9335137985368885264541),(1096,136354877808745),(1097,1017933926604423282),(1098,15436529706),(1099,409860003831472150),(1100,770202407363797126),(1101,1058459725644046478),(1102,76473745564589931191795826),(1103,819742001720664094),(1104,102260688543771),(1105,1058472920454586482),(1106,14430077081),(1107,1139547610761625714),(1108,1693419988130340967),(1109,126457998794886),(1110,138554573144173),(1111,1139547610761887858),(1112,517972787932479526),(1113,10604478497),(1114,108203325485551235583762487),(1115,3088695),(1116,76473745650166570851860680),(1117,1121511768218574962),(1118,66528239034471),(1119,9335137998015013806219),(1120,8634112154473641828406),(1121,1058466873409683663),(1122,9150666051479267770566),(1123,14228791499),(1124,30239187271703),(1125,1017933926738837618),(1126,544756488992145071750031548561),(1127,116562259992721),(1128,1121528813870309583),(1129,76171477279255118197964914),(1130,166033168457770),(1132,517972787932512298),(1133,64986330538815023928729714),(1134,9335169523761758765171),(1135,114363101986887),(1136,1139534964968824946),(1137,409860003831472142),(1138,14428872759),(1139,166033436925966),(1140,10604380193),(1141,124259646742642),(1142,1396182408629731366),(1143,124259109585010),(1144,1085496718316396658),(1145,8634112156672665083962),(1146,10469253151),(1147,3984978655114472939534),(1148,11437499269896189689875),(1149,1139543212648366288),(1150,130304208887976),(1151,191870416814152),(1152,7707625170971705306018316785516572),(1153,1139540462795399282),(1154,1139543212648317130),(1155,17044175241230),(1156,3481935),(1157,6912663566),(1158,8892389116448727556303),(1159,3416379),(1160,7583793184),(1161,355814609279770649),(1163,1139531116141191322),(1164,3481903),(1165,8080597252170094690443),(1166,164380478373928),(1167,623997044287575753677314777203),(1169,16711360598),(1171,16644489248),(1172,3210048738393644548118),(1173,17833685210871661313736710),(1174,517946946456313882),(1175,3547439),(1176,17594266632214),(1177,139103053766856),(1178,3416445),(1179,16644489273),(1180,71032472544650382047158386),(1181,1302582),(1182,1058466873409249419),(1183,1139547610090455154),(1185,3416411),(1186,1053936331586150541),(1188,72845344589573134576918664),(1191,8486484121853924925523),(1192,1139531664151781490),(1193,1035930179346415677),(1194,13208413754460270542886),(1195,136904768463029),(1196,1040455772025569414),(1197,8633787858466026315806),(1198,128658296430691),(1199,932325396946477194),(1200,517973337956999210),(1201,235851083202582),(1203,626470506330044367624853905523),(1204,1139547609620996210),(1205,3481969),(1207,8486488679886492393677),(1209,1121531011081502834),(1210,4206335084793312657414),(1211,3383659),(1212,76473745654661923538010226),(1214,120410080493651),(1215,3449203),(1216,6494024117452704669832),(1217,986399381619105906),(1218,1035947773277192231),(1219,11437499272096421175334),(1220,1657391190910009447),(1222,1918659564040838266886),(1223,3947837442596651810822),(1224,9298275992726473170974),(1226,1360145915297710094),(1227,1117021357562339383),(1228,1085466478122467473),(1229,9335038905074752634913),(1230,14429896761),(1232,132503232192657),(1233,136349642858551),(1234,1117021362931564587),(1235,132505379938511),(1236,1612345298024710199),(1237,623994324019996184319509495980),(1238,129207784136843),(1239,1058466322848465038),(1240,129207784038539),(1241,1139543212648267957),(1242,11807033228536776048672),(1243,1121528814205984944),(1244,1139543212648317098),(1245,66499000698567076326113426),(1246,1139547610761617589),(1248,157232243326993),(1249,1139544862318485724),(1250,9187564045424129581225),(1251,1139531116342493384),(1252,15168348274),(1255,990912327095312498),(1256,3481963),(1257,58830449360938),(1258,139104060407989),(1259,32038784983802034270830602),(1260,13355929156955451023419),(1261,1139544862318485692),(1262,3984978645767349035034),(1263,3416427),(1264,990912325082046578),(1265,1053968764360261670),(1266,8670987648570161209459),(1267,132505379938449),(1268,1085497268072161425),(1269,990912328639144093),(1271,1139544860908757149),(1273,1612416766616289350),(1274,1058466323049865370),(1275,1630362445917470779),(1276,206723823378488),(1277,76171182131349938308202610),(1278,8486470663288824971398),(1279,76472675576862014193336434),(1280,1121520564580032626),(1281,1657393389933256784),(1283,11807276326699319648270),(1284,66800678634040638034854036),(1285,1810641),(1286,1062978719843827884),(1287,120410617782426),(1288,16980254908),(1289,32437740757006),(1292,1121525514999603314),(1293,1504245711217672223),(1294,71032952232058840738758770),(1296,28521611278),(1297,16643448864),(1298,139104060407869),(1299,16980476117),(1302,9335169526508390031475),(1303,9335169523759611019379),(1304,1058466322915647686),(1305,118211594494102),(1306,819734300642762767),(1307,1139547610493157490),(1308,1058466322915647630),(1309,9187518998432672465041),(1310,76473708761182573486997692),(1312,1085497268072161446),(1313,8634067138824709456076),(1314,1058456975589851235),(1315,13356005721448725102666),(1316,1067469673812541582),(1317,1117005962520485920),(1318,1040449725517127830),(1319,1049459124130234482),(1320,32039412254177976394006534),(1322,1139539913509298381),(1323,1080990366620844071),(1325,1139547609687883890),(1326,76473450479741743289262194),(1327,126455716831366),(1330,114363102478471),(1331,990463861641951598581708652594),(1332,9335174000970690699378),(1333,8486466158589753508040),(1334,1040453024387555530),(1335,13208413754460270772294),(1336,1121523315976364201),(1337,1121520564311597170),(1338,119861130453138),(1339,1139534962821079154),(1340,8560329705974331457736),(1341,1040455772629557383),(1342,8338910223695174844530),(1343,11585037213481465954335),(1344,8671005660219488985293),(1345,8120623136),(1346,9335174026812368273522),(1347,9187442435589269823671),(1348,12765561280205473407007),(1349,74961333870937287085834423),(1350,1058472919582457970),(1351,981897982156300423),(1352,11437373169657520209951),(1354,9150404802557564420126),(1355,8671010166567828144242),(1356,7583760416),(1357,70730683825120790760251596),(1358,9335110967620418527346),(1359,1121528814205984976),(1360,1441214006856777753),(1361,1139543212648366268),(1362,8634058125577939419334),(1363,1139539913106628796),(1364,9335174027361318961352),(1365,224858516987944),(1367,129206643695786),(1368,76473450461721297466007696),(1369,927841589400092687),(1370,9335137993614417010803),(1371,175930249535520),(1372,623994324019964650324212531314),(1373,1121528814205788361),(1375,166030081343529),(1378,579425459663930110651060027592),(1380,9298240006267967611082),(1381,1017933924591100018),(1382,9298240006267967471818),(1384,33853944816845430664527916),(1385,432),(1386,1058466323184050376),(1387,8389091360),(1389,1540294300586926102),(1390,76473708761182573218447475),(1393,104576031409769848825667615),(1394,76473745564587181741637746),(1395,139103053611165),(1396,1067473522573025395),(1397,9335169526510470668403),(1399,8892389116448727548018),(1400,132506990485703),(1401,981902925864427635),(1402,8043748803866770071667),(1403,1044962120432017577),(1407,1121528813870252205),(1408,7564079388915934544008),(1409,1657391190909968464),(1410,36271648864101102147436584),(1411,127008761258150),(1412,995409880751382726),(1413,12618090908207934595091),(1414,71032472508611135775236211),(1415,139104396075209),(1416,63475173277808086433841299),(1417,124255217016946),(1418,75264524642103368145567896),(1419,1139543211507310793),(1420,1441220608355901472),(1421,990912328974811250),(1423,9298244509318174605513),(1424,2170366398229017461856369264246802),(1425,16711778457),(1426,121510733349021),(1427,458784),(1428,1044962122311057576),(1429,1139544862318362829),(1430,1085496718383489169),(1431,1139539913039519931),(1432,1085496717980852429),(1433,1414189110893436978),(1434,16711868620),(1435,8670987640872774353051),(1436,1121523315976560841),(1437,1044962122311319758),(1438,1441220604195176480),(1439,1950091077935579150),(1440,76473745587107379573063794),(1441,1139547610090717298),(1442,1139547610493149365),(1443,1139544860908806325),(1444,1139547609687875765),(1445,76473745654662473360932978),(1446,1441184320109928477),(1447,1612416766616059942),(1448,3959685149),(1449,1139539913106366621),(1450,97318256050320),(1451,129758144053347),(1452,9298280537012527595635),(1455,9335038907277064642675),(1456,130306826453197),(1459,1058466322848104590),(1460,8523364149785433104498),(1461,1121520566325100658),(1462,1139547609687761010),(1463,62870046267198069988769932),(1464,1044962122311327951),(1467,9335174018562608398450),(1468,8671010162719537586375),(1470,9335137998014544224463),(1471,986399382491603098),(1472,114363102224523),(1474,1139547061341741270),(1475,8154253602084701175944),(1476,9150666051479267508390),(1477,114363101437967),(1478,1657386792527716369),(1479,58827831918618),(1480,114363102478351),(1481,1085496716705276043),(1482,8634044614227690414194),(1483,9187537018878160076914),(1484,9298244509318241714379),(1485,1121520566324584562),(1486,1058460275534569670),(1487,76171514199766512648708300),(1488,1085485721589465289),(1489,463914196288331787),(1490,139104396075212),(1491,9298276032309361516649),(1492,1657463217445486696),(1493,16644751565),(1494,1139527816330846322),(1495,58827899101210),(1496,1058472916428152946),(1498,129208120082546),(1499,238046415151121),(1500,9335169526511544524915),(1501,1040449725315375251),(1503,1414162721406165018),(1504,6863017555619065610390),(1505,8043708259925788049435),(1506,1121530463137489065),(1507,936862535436583047),(1508,9298240006267967209642),(1510,71032915262005098922950770),(1511,1196798353319429846262175928238086),(1512,8671005660219421368459),(1513,16911917088),(1514,139104597410001),(1515,1711436585663037499),(1517,132506722214088),(1518,8855419042361449373723),(1519,58830449360955),(1520,58827899101234),(1523,4612231016110881308731),(1524,69520835506141546326319119),(1525,12765628834200420605963),(1527,579421832554398342737652990090),(1529,9187564044872695849074),(1530,1824007878944710662),(1531,70730646787462470421659686),(1532,896339319089276680710371368990),(1533,139102986346675),(1534,32039412254177976394047494),(1535,10470006845),(1536,120960977551507),(1537,139102986313901),(1538,16912957472),(1539,108203325485551235583762470),(1540,886435798775119776134854410298),(1541,9335038907826619105480),(1542,10551947455322220896270),(1543,1040448076048335047),(1547,28723617905),(1548,120410617364555),(1549,8121024568),(1550,8486430102296889712670),(1553,517972784979566618),(1554,1085485721588998279),(1555,1139531116342476954),(1558,1548320),(1559,1035941176207327271),(1560,139104060407840),(1563,9187564043226314096808),(1564,9335110967620351402099),(1565,119860592730187),(1566,13356357008817132494890),(1567,8117553798412502646899),(1568,1117019163639873575),(1569,1085495067438088337),(1570,990912328907702387),(1572,12322888959833657655327),(1573,11437373169657520111647),(1574,91276150117890668661719046),(1575,1558361475654434842),(1576,13825720335),(1577,5111707026057354508643886771110033),(1578,8670987641972487307402),(1579,344102),(1580,62870046267196970477142156),(1581,1139531660124225561),(1582,13356005721448725102651),(1583,8043618172539877081231),(1584,9187564045424532250829),(1585,8744693534779314937998),(1587,1139539913509404845),(1588,1711436585126035516),(1589,11143175551487534530598),(1590,129207314800841),(1591,1040445877024596103),(1593,1058466873409659027),(1596,1515552),(1597,1121530463808970936),(1598,1139539912234213546),(1601,1751930493697449994),(1602,9335137998015349260457),(1603,136905104269465),(1604,3691249689),(1605,932355633516232839),(1606,1139543212648267893),(1607,8117526762517664342156),(1609,9335174030110097776754),(1610,21476384800),(1611,767614100285683726121861111835),(1612,265742618007527463),(1613,9335174032310597722319),(1614,61479310120983581885907971940762877992),(1615,9597411383),(1616,13355951674954057474093),(1617,222653185146895),(1618,166030215585830),(1619,950361788171845811),(1623,11437526324480443850790),(1624,1558357077607989274),(1627,517964540790104090),(1628,1085466478122434705),(1629,72845418363038630533013646),(1630,111829881547431942942285874),(1631,1139543212648169641),(1633,11142662183469264855054),(1635,936862535235256395),(1636,1058466322848489614),(1637,8276139231400080858972935762116627),(1638,76473450484245341574242449),(1639,56826413324833400894414988),(1640,7261399777570449922909246547361830),(1642,166031557738513),(1643,1116992773615460380),(1644,9335174026809415475353),(1645,1121528813870096557),(1647,104576326557677776622018591),(1648,1121528812259319953),(1649,12765664862997775466522),(1651,8707921672962383143112),(1652,32039965665507386935296006),(1654,9150638968851158327395),(1655,1116992772810154000),(1658,995415378242396298),(1660,626446022704158281875865084041),(1663,76472675473257231524511897),(1665,1085481323140030609),(1666,102814874558598),(1667,62870046285209169762017416),(1668,26297162157928485549760526),(1669,1062978718434410635),(1670,7711459685072970612876),(1671,1117005969499996217),(1672,1139514621117661341),(1673,139100905865373),(1674,1139540462795194525),(1675,111829881506892948957519927),(1677,1824007880823758854),(1678,936862535504150543),(1680,175929444204576),(1682,8117414156033902870561),(1683,13208386729564038815799),(1685,1080992565912535083),(1686,708177872841491411418101317646),(1688,8855473096552094556231),(1689,9298240005716868702286),(1692,9335137998015013798060),(1693,8671005666816961405067),(1696,9298140900131283918875),(1699,9150666051479267893455),(1700,1135035761441079339),(1703,8117409652433872838689),(1706,1116992773749678110),(1712,55616380669045303061651592),(1714,1139531116342124698),(1716,92487031332919954129707026),(1718,76473708761179823500034248),(1720,614091105900292572028834799814),(1721,9335137998015013822650),(1722,1085484072322023622),(1725,109412029908202684592807978),(1726,6493965560761608634401),(1729,72846488553444473883279498),(1731,1117024661197946937),(1738,9187564043226314358990),(1739,8671010166567827783815),(1743,12765561280206010277919),(1746,113813212414094),(1749,936862535234707471),(1751,63774047033422727061168142),(1752,1139540462862172328),(1754,1085481323139833991),(1756,175929444237344),(1760,64986551913254707258335368),(1761,1080977170870697999),(1764,1058470170803470504),(1765,517946396431958042),(1767,8486322015906839584791),(1768,188030649032726),(1771,381),(1772,1121528813870358728),(1774,424),(1776,12322906976431257542670),(1781,14316033520725496619046),(1783,1630361895557537869),(1785,1360145918250672183),(1787,129207314800844),(1788,85214298890254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1361fd85a5088d 0x1c644bf84c5081d 0x83c38487af1b96 0x146c13888a5155e) (w 0x218c02685d30a22 0x22c41080190b02 0xc1b5839f072a 0x215441881ad0852)) (q (w 0x6600f883f001a 0x164c405814113b9 0x21540278863076e 0x2194342886110d6) (w 0x12cc434886b0656 0x224431b404d835a 0x22e0d684b310ca 0x22c32a85ed1189))) (q (q (w 0x6942548029009a 0x12cc25888b30852 0x12b447489e71416 0xa60d688a507f6) (w 0x20840b282db0d61 0xa40898109024a 0x20c4459800d034a 0x12cc4348019107e)) (q (w 0x6600f81ad1416 0x2292014c6130bed 0x7c0d688e90876 0x4bc6e540198032) (w 0xcac537876e809b 0x258414b81d5064e 0x29fc4588baf0a26 0x243c4318b950432)))) (q (q (q (w 0x5043d7874f0cca 0x29bc08e88648117 0x22c1e3815d0a22 0x20c4545880b06d6) (w 0x2c1f1800d10aa 0xda400c88e900ca 0x1d3c00184b1095a 0x7c43088690f5e)) (q (w 0x83c288841c8117 0x1c41b5858d0a5e 0x1ebc3a7889b173a 0x37cc431408f83b6) (w 0x24bc0458821011e 0xda4430883115a6 0x6447484b1095a 0x367c4c8408b803e))) (q (q (w 0x1cd42708ae70e6e 0x35428981790e12 0x2c43180db08e2 0x11344558051173a) (w 0x21841b4806b0116 0x12c4459883110aa 0x3400181a5095a 0x6b400f801911d2)) (q (w 0x7c0d6408b803e 0x26e2ff8bd6811f 0x42e43182191af5 0x2832088c66513be) (w 0x150c43285dd04b6 0x147c00c862d117a 0x4442c885ff11d2 0x21ac434879f0136))))) (q (q (q (q (w 0x20fc43085070f22 0x20c400688550116 0x42c4184111803e 0x2372085c83f10aa) (w 0x2294573810b0b56 0x277c08884ad0962 0x3445988610cca 0x42e047808b003e)) (q (w 0x2192088c1090ed5 0x10142c885a71312 0x21a42838773079e 0x218c571880a822b) (w 0x1c2439b88a5022a 0x1134474806110c2 0x20c400d801913fa 0x2c41f800d10aa))) (q (q (w 0xc045808f0222 0x45600f810b1166 0x1840918c9f015d 0x5e462f8b6e8233) (w 0x45408988210232 0x23a4430800b00c2 0x22cc00c8003034a 0x444006801b003e)) (q (w 0x22e045808f0216 0x22c00f84b30359 0x12cc01d88688117 0x21ac1f98a6d0036) (w 0x3457383691062 0x23e270808b095a 0x12742bb847d08bd 0x199439b89df0382)))) (q (q (q (w 0xedc20285910e12 0x148c5d8886307c2 0x215409780b90012 0x16c4101410b907e) (w 0x24d404d809d10d6 0x6942c8824b0cca 0x314428741118006 0x42c08884050766)) (q (w 0x21a4254883f06d6 0x3545dd883110aa 0x1ac0bc81810966 0x12542588369011e) (w 0x6400f800d034a 0x22c25681090012 0x22cc00f88e901b6 0x317c62c408f803e))) (q (q (w 0x22cc0d28d250302 0xec00d40d591d2 0x182c5738a6d10d6 0x22c00c80d509c2) (w 0x21a400688310962 0x23c00580610966 0x7c47488b30006 0x2b9c373886a8077)) (q (w 0x218a06ac8b309c2 0xb42c885ab13b2 0x24d406a8405119a 0x20c40d2866513be) (w 0xb647488b300c2 0x1014431859111ed 0x20fc016801b151a 0x57c02b805518be)))))) (q (q (q (q (q (w 0x20c4045801900e2 0x12c41b4800d10aa 0x1842598869095a 0x22cc001808f0016) (w 0xec191801f11d2 0xedc2c889dc81ab 0x1c8c431812f080a 0x215400d804f0f1e)) (q (w 0x20fc47488b300c2 0x16446eb809a8213 0x18439184048137 0xb2085c8e91166) (w 0x26c085860b02ea 0x4a4689886b0212 0x2bc41f8037024e 0xec19180d5045e))) (q (q (w 0x2c1b4886900c2 0x22cc474883110aa 0x23c25684b10966 0x7c0068003034a) (w 0x7c0d6808b0032 0xe9c02b8d06801b 0x1a54592800b0072 0x11b40b08881141e)) (q (w 0x6b400181a502ae 0x6600688e91166 0x21ec0a780db11b5 0x6b400680030016) (w 0x22940d6401f9166 0x1c44858860805b 0xb41e7805f151a 0xd2c410822700c2)))) (q (q (q (w 0x34459801f02a6 0x1014452402d91d2 0xc02f815f0036 0x1840a980190012) (w 0x6b400688b3003e 0x10a4388403b91d2 0x215443285bb0076 0x20fc038802d10c6)) (q (w 0x34941a0886b067a 0xc02f815f0036 0x1840a980190012 0x22cc00688e9003e) (w 0x279c12e80b68077 0x3840e780370076 0x34946a7833d0672 0x69402f815f0036))) (q (q (w 0x2400c81ad0006 0x7c030800d02a6 0x5da01dc8e91166 0x202a02fc0df0672) (w 0x20fc1db86c9010e 0x10a468680e1119e 0x1540e78037015e 0x6442a820f0442)) (q (w 0x18402f802d10c6 0x22cc00f815311d2 0x22e0d2800d035a 0xfc446780e11a19) (w 0xda2047c037015e 0x6c07080510702 0xcf40be817700ce 0xec02b808f039e))))) (q (q (q (q (w 0x184016805f0116 0x69400c801f02a6 0x23a445981ad001a 0x7e14783208033) (w 0x54c110802d8696 0x1a419e8ccf0016 0x3400181a5039a 0x6447488b3035a)) (q (w 0x3402f802c8077 0xd2c006402d834a 0x1444ce84cc80a3 0x6b400c84b310d2) (w 0x22cc006834110d6 0x54c0048019005a 0x6600681ad1166 0x34941a0877710d5))) (q (q (w 0x3841d3836907f2 0x9742148d0d10ca 0x1544c08863015e 0x73c01b8019044e) (w 0x340d2815300be 0xec47488b3035a 0x37041008b868033 0x17c0bc81cf006e)) (q (w 0x64005814f01b6 0x6b40068003034a 0xe01d88e91166 0x23a4001806b1149) (w 0x1e82001c1ad1166 0xd34001401989c2 0x11241ad8003801a 0x22ba006c34f133a)))) (q (q (q (w 0xa8c0bb402d8b56 0x73c069806c8077 0x14600580c904fa 0x315c503803f03b9) (w 0x2b4c49785070dda 0x15e0fb84a880ab 0x14637838f17dd 0x84415a830880bf)) (q (w 0x2cfc04286791bd6 0x24bc16b82d306a6 0x1b66e884da80cf 0x22c2045c13b1261) (w 0x274a047c0110026 0xb0a023c045008e 0x14444f9409b84e2 0xb0c1338700816f))) (q (q (w 0x217206ac1db0dd2 0xc9c35940e195b6 0x42e27a87f48213 0x126a088c51b08f5) (w 0x1e4c3418727057e 0x4562338b6a8227 0x25ca08cc269107d 0x122c647411b878e)) (q (w 0x1a603485b519b6 0x2152090c8ad0c8d 0x44c07041239142 0x22dc4c340e18e4e) (w 0x26a092c5430c66 0x3fc44b409b81fe 0x215c6e7874c824f 0x21342f288208253))))))) (q (q (q (q (q (q (w 0x52e1b183928293 0x41c0a6c1511621 0x2eba0a7c473050e 0x72c12f41538656) (w 0x15944ed8ccd0c42 0x32540acc5a5145a 0x59e1328db082cb 0x21aa0b4c1230c55)) (q (w 0x14543cd8735191a 0x1384431867f0e92 0x367c57183b901fa 0x21a422a84570b52) (w 0x5a4001884d1062 0x1a1c33289430a46 0x5ae42a87090e56 0x4440bac75f10c5))) (q (q (w 0x446001884d080e 0x29f4546841d0285 0x1e8c2658267041e 0x1d7c431851b0656) (w 0x1994487811110d6 0xc42688310282 0x21540b5840702d2 0x50e11e80c68223)) (q (w 0x338a0b4c07104fd 0x213465b80f719d2 0x1c403d808101e2 0x225c471873701ca) (w 0x20c40b5c1410e12 0x5f6088883f0ae2 0x328c0e382e7164d 0x2ebc13a826d064e)))) (q (q (q (w 0x2b4c471868914fe 0x20b45e188471086 0x108a0cfc1110306 0x213467183b30f06) (w 0x394038807501e2 0x199444b88e31286 0x67c41881a18282 0x1c5c40d417d82fa)) (q (w 0x182c536419f908e 0x238a0ddc967161e 0x10920b4c89702d2 0x2b5c43c41bd8e4a) (w 0x22944d38b9c83cb 0x73a0f5c7e7095a 0x20fa0f6c26512a2 0x328c36841f78222))) (q (q (w 0x81e14b82790403 0x1742104c55d15ed 0x257c55842219ae6 0xe2c54d888d084a) (w 0x27fc1258a26844f 0x89c21c89a71422 0x2c5c5b4824911e2 0x882113c38b0412)) (q (w 0x88652e851b087a 0x1fd2115cb091549 0x2b9c0a0886308c2 0x9161158383047b) (w 0x2ac42ec89d51971 0x8261048aa50b62 0xc9c123c2e71319 0x2e3c5d7802f052e))))) (q (q (q (q (w 0x1ec5a887f90ffa 0x3dc07e814111c6 0xdac42681411252 0x89c11082450412) (w 0x5f40fb81831062 0xb7c10c8666805f 0xda45d682278646 0x9940e787b51562)) (q (w 0x8241c1802f0686 0x60c4188141048a 0xbe0be81f70442 0x185c11e82270cb1) (w 0xbc21e8441134e 0x8840c188310282 0xd42017c17d03ee 0xbe01781f78306))) (q (q (w 0x4444168ad71091 0x9040e74209805e 0x146c00483d505c2 0x89e56b87cc8443) (w 0x2e3c2258207175d 0x110421183b30282 0x18c038881d044e 0x23c441881e50566)) (q (w 0x7dc0be802f0412 0x7440388994805f 0x2152031c541084a 0x1e4c316402f805e) (w 0x191c29c87a50a86 0x5f62ff85910afe 0x10645b881d10249 0x59e2d28166824b)))) (q (q (q (w 0x24bc24e8b8b11cd 0x218c3848ad30e6e 0x20c40cc812302ce 0x20fc47a84410f6a) (w 0x11540c188e90222 0xbc001884d10aa 0x14d40be841e840f 0x34c16785d91886)) (q (w 0x2845d58a0902f2 0x41c220812d0146 0x1cbc65840a381b6 0x18c41b58791083e) (w 0x6f405182d10f2e 0x31bc0d28b930016 0xc42684550882 0x21a443585ff035a))) (q (q (w 0x504435832b110e 0x23a442a82071062 0x44441f88f50306 0x6640f640a3805e) (w 0x54c431417d8f6a 0x5f447881bd90d6 0x23d442a88310282 0x20fc051818311d2)) (q (w 0x12a051c111005e 0x208407f88310246 0xbc001884d0146 0x23bc14281fc83db) (w 0x2ec406d8b7911d6 0x2e4c005895902ba 0x6f42208c6f0a36 0x22cc0be81a5035a)))))) (q (q (q (q (q (w 0x7b441881410146 0x60c4748111107e 0x20fa017c02f10aa 0x21540a080a38c56) (w 0x19e20bec8310223 0x86435941ed9906 0x5ac171832703fb 0x1bdc4978d211b72)) (q (w 0xacc203852315a6 0x5f4017886910ca 0x20c20b5c8551062 0x5ac0be814902d2) (w 0x330c3b2414990aa 0xd4c36f826718a2 0x1a84497818305a2 0x183c2f5416995a6))) (q (q (w 0x95407e83010cfe 0x5a4628876506aa 0x1bdc42685230306 0xc56986a1125e) (w 0x208407f804a82d7 0x115c57183b902d6 0x1a8439587370efe 0x115456987090cca)) (q (w 0x20fc41888550246 0x12e0a48003109a 0x239c12a804914a1 0x1d340c480fd01ee) (w 0x24bc39b849d07ce 0x11545698709196e 0x20c42038003109a 0x12c0a488550246)))) (q (q (q (w 0x238c03883c88097 0x3dc12388688293 0x1ec072804f109a 0x225c14d83270102) (w 0x20c454c891111c6 0xc9c192800082d7 0x348453f8c57157e 0x24bc34489a51b72)) (q (w 0x148c43b8ad30dee 0x3dc4c642078566 0x1c407280f1109a 0x225c17182e7064e) (w 0x2444509808100f6 0x5ac41882071532 0x5f4025802f10ca 0xc940fe8a9882d7))) (q (q (w 0x1bdc4978db9064e 0x5ac42a420795a6 0x5ac017825882d7 0x2a640a487d28413) (w 0x213409388208293 0x5ac0be82090292 0x2a3a093c8551062 0x83c5e68a8d083a)) (q (w 0x24bc12b825503a2 0x146c41f808715a6 0x37c3c741498006 0x21340ba883e82d7) (w 0x20c40a481410006 0x52642a81270096 0x2ed421d806518a9 0x12c0c1851b11d2))))) (q (q (q (q (w 0x306a0a4c149024e 0xc9400081758aa2 0x2ebc62b8353064e 0x48c4318219171e) (w 0x148c418886910ca 0xacc093804b005e 0xc9c49540018292 0x441aa807b03a6)) (q (w 0x1c4c37b86db1896 0x48c49b890715a6 0x213441080ff1062 0x609380010006) (w 0x73a017c67d0d7d 0x2082025c9a1190a 0x82c41f41279506 0x5f60438a128293))) (q (q (w 0x1b2c3d589ad149d 0x13c45188cb0596 0x2df46c1404f8a36 0x82601e83d10b4a) (w 0xcac0c1801902c5 0x110436040199062 0x2c945bf8525025e 0x21ac418832b0032)) (q (w 0x60c43485690412 0x524000803d07a2 0x2c3401987f48033 0x24440388329094e) (w 0x644188865049e 0x40a4803d07a2 0x2df449985248033 0x44e07f81128067)))) (q (q (q (w 0x40a48019152d 0x58e0e882528033 0x2e2401581c91419 0xf2c0f38651160e) (w 0x2b2c027815d0016 0x2ec42f0402b8a36 0x13e28d889308ce 0x664435832b0dcd)) (q (w 0x4bc036422789c2 0x1c2439586870eca 0x6140b484cc847b 0x89c0b3886b047a) (w 0x410685070f3e 0x21a441881ad109a 0x20fc00188e91166 0x21aa0b3c0190306))) (q (q (w 0x2c9427a839917ce 0x77a120c8b309c2 0x5a433e86b702ea 0x8f40c280f701fa) (w 0x314412a8257042e 0x2194569892f0482 0x429182b302ce 0xc4348831109a)) (q (w 0x59e00c8183107e 0x208449b80ff0e29 0x20c4426816702d3 0x107a0b3c0190006) (w 0x230a0bac383087e 0xf440ba8b25187e 0x22cc001800102ce 0x59e0c1801911d2)))))))) (q (q (q (q (q (q (q (w 0x234c43584cf0d35 0x22cc27084ef09ea 0x146c08b802a83bf 0x77c49e8aef06a2) (w 0x60c45988310002 0x660b380190006 0x167a015cb250129 0x5a44264117810e)) (q (w 0x20fa0b3c0031062 0x2eba08bc019022e 0x15ec0978591144a 0x300423483b3184e) (w 0x18c1c1893306d2 0x2edc3e581698882 0x21dc41c8b5f134a 0x2c05d8ad3125e))) (q (q (w 0x77e01e852114f6 0x277c0ef8ad71105 0x6441c80010cca 0x2dc42ae802683bf) (w 0xc9c10a8308847b 0x4f400882d7179e 0x26c39f850d1522 0x1a0c344823d109a)) (q (w 0x1ebc56982710d0e 0x21dc0ef88290e12 0x77e00c85211072 0x29ec01e80bb0015) (w 0x2edc0b487c28177 0x2ec4978b5f0432 0x2ee01e8a7b0016 0x4cc274835f0aa5)))) (q (q (q (w 0x1a9c590873d0eae 0x191c17383ef038e 0x2cf458c87a1065a 0x2ec435832b0bfe) (w 0x20c4431800b0172 0x148425f852314f6 0x1bdc2e18001007a 0x141c3cf879115a6)) (q (w 0x45c0ef866513be 0xb6c09240bb8032 0x44c41041259042 0x1ebc2908125109a) (w 0x640ef80bb1062 0x7f443140bb822e 0x244414d8831064e 0x148c15988651532))) (q (q (w 0x6405d8ad3125e 0x24dc1388a908227 0x1a0c08988311042 0x2ec6a3884d0f5e) (w 0x2ee08b80190a42 0xda45f084690505 0x5e41c1832300d6 0x24bc113806302f6)) (q (w 0x41c2838ad30f3e 0x218c41881a50a42 0x2c0a881ad01b6 0xf4474844118de) (w 0x45c00081671166 0x2ec00c818310d2 0xc8c0c38bae80c7 0x36c0a8817b11ce))))) (q (q (q (q (w 0x90449780350016 0x18c4328ad302ce 0x20c443488b310c6 0x60c05d81a5035a) (w 0x408b803d0032 0xdac0388dae80c7 0x13cc6ba842309b2 0x2ee1b383c50872)) (q (w 0x2d32089c323175d 0x1bb40998329056e 0x8343e141258a0e 0x316c24f81cf0fb6) (w 0x5a627a895104ca 0x5f6418817d107d 0x2efa0efcc510b3d 0x5a43fa82190266))) (q (q (w 0x45e98ad30d12 0x21a4418801910c6 0x81c432416980c6 0x5a44318831040f) (w 0x5a615980190a46 0xd40a7c14f0015 0x60c0b481ad1166 0x408b803d00c6)) (q (w 0x82c423400183ee 0x45e176885480c7 0x2e920b4c3290bd1 0x428f82159662) (w 0x2e84605423d82fa 0x15dc2258728848b 0x225c471800f13a6 0x91e2bb8a8907de)))) (q (q (q (w 0x108c220881d0f85 0x1c44ef82470766 0x1c2447186650e6e 0x170c4ae885510c6) (w 0x8f40be863d0002 0xecc5ef42479062 0xc1c3fa4245848a 0x168a124c12f0266)) (q (w 0x274c19383e90eda 0x8645d789f71946 0x18f4122884d01ee 0x19944ef88630b86) (w 0x1c24343818f1262 0x19944bf89df0492 0x2bac4ae88630f5e 0x5f411e8831048e))) (q (q (w 0xf9c5fe417d8002 0x3c65b8cdf01ee 0x188415382ce847b 0xc8c30382d10b22) (w 0x244454c898903a2 0x1dcc02b836b12aa 0x1c43d7874f0a0e 0x39411e884d024e)) (q (w 0x218443288e3112e 0x101c42a812310d2 0x438487370222 0x15e418857102fa) (w 0x44628f838500c5 0xecc30c818b0f01 0x13d46b284dd089a 0xdcc09781330fea)))))) (q (q (q (q (q (w 0x1fd427a8524848b 0x83c2e281690852 0xf442c2858f0b22 0x141c2a287730292) (w 0x444418886110ca 0x15c0be80010a3e 0xc9413a81dc80af 0x244453f807b0b2e)) (q (w 0x21944718c071312 0x218c418886910c2 0x1d3c283877310aa 0x15c56986890f5e) (w 0x21b2088c00102fa 0x2a0c411416983fa 0xc9403d870a83fb 0x86448881d513a6))) (q (q (w 0x101c28387731312 0x924603818f0292 0x20c4434886110ca 0x44425f895d10c6) (w 0x1a1c3a7897f13be 0x15c38487af0cca 0x15e602800102fa 0x19f2088c1dd18ad)) (q (w 0x63c4e9800f0086 0x9d418183011262 0x1a040e3878d08fe 0x1c243438325064e) (w 0xfb20bec7af12fe 0xb9c4c485cb046e 0x2402123c54505c6 0x4cc18187a108fa)))) (q (q (q (w 0x91c54c42618282 0x141c3b985711222 0x9fe6818d6c84c7 0x152141c9a70849) (w 0x2082142c325064e 0x35943fa428d8e2e 0x269c13f87c2851f 0x99441f81cf093e)) (q (w 0x1c6462487f512a2 0x13741d988610e12 0x11b4233884d0216 0x4bc02b8001051e) (w 0x48c418886b0266 0x244410c828484ff 0x91441f83d110c6 0x137409c886510c2))) (q (q (w 0x409781330216 0xa3c02b846d109a 0x48c418812f0266 0x2e92099c86b04fe) (w 0xe046b64245823a 0x147447089a7014a 0xe8c2b640a5848a 0x1f0c22088fb084a)) (q (w 0x176a13fc0710b4a 0xf7c00280cb1342 0x11046b885a10846 0x9fc28e8a770f86) (w 0x1a1c0c7828100e2 0x7dc05180a50e12 0x2102052c00100ae 0x18ac6dc8d21048e))))) (q (q (q (q (w 0x1dcc37681831b86 0x98c43040cb8a0e 0xb9c36641f790ca 0x2a645c78325064e) (w 0x219415988631222 0xb9c3f541f783ee 0x244454c8325064e 0x40fb8930848f)) (q (w 0x20c443480a500ae 0x21ac43481270266 0x11ec05b88fa814b 0x185c5e38d6c824f) (w 0x2a0fbc5f30016 0x2c3c2b640ef81de 0x11b407742638b4a 0x35a213fcacb007a))) (q (q (w 0x328c5c78baf0da2 0x7da147c877050b 0x1104212836b0fe6 0x63c14080710f86) (w 0x213438486870e56 0x82428e8acb04fe 0x18a051c0a3007a 0x1a1c0c785710196)) (q (w 0x289436f40638e12 0xf744658b6104ce 0x16c49980630a3a 0x3442368a33138e) (w 0x16c077893101ca 0x34451980cd138e 0x1c449880e508da 0x16e3848687031e)))) (q (q (q (w 0x20fc432849310c1 0x1e44031851d10d2 0x2134384872b0a0e 0x1fca031c0a300b6) (w 0x33244d789c706d6 0x1c4384872b07a2 0xacc14740cb909a 0x91c142887481df)) (q (w 0x3dc03180cb01de 0x1a1c0c7805b109a 0xacc05187091262 0x15c000883110d6) (w 0x20da02dc0a50266 0xa3441c40638cd6 0x25c1e5851c8147 0x12b423682ab1636))) (q (q (w 0x1ff442687e509ea 0x20a409280ff01da 0x1cfc41040cb81ca 0x13dc04b40ef909a) (w 0xc8c4dd83cb0afe 0xd5c28e8933138e 0xaac0688a33019a 0x32c077846d1042)) (q (w 0x15c05281830146 0x1c407285070dda 0x24c43848687031e 0x25e099800100b6) (w 0x28cc28e89391149 0x21343f3846d0556 0x49407f80ed0ffe 0x39404b883b1056))))))) (q (q (q (q (q (q (w 0x15c000805b1262 0x98a02bc0a50266 0xccc3b8405b8356 0x15c56b8830812f) (w 0x9e4100818e80af 0x1ec33883d28147 0xc5e8815c814b 0x3f40c940cb91d2)) (q (w 0x13ac39c8671011e 0x2fac3cd845104ea 0x32c431895d197a 0xecc1f387b3107e) (w 0x1a1c39b897f19c6 0x6a438487af196e 0x20c400088610a3e 0x213422a818310d2))) (q (q (w 0x215409180570006 0x1c41db87808197 0x1d3c09380b510c6 0x33641f83730f5e) (w 0x1d1430b89c310c5 0xdc066842913ce 0x9944a881cf04ba 0xc42681a50332)) (q (w 0x23a40d688551166 0x1d2c63440cd907e 0x62413440ef8382 0x496001884d0f02) (w 0x1c2439581278982 0x45a099c003109a 0x132c107813301de 0x2154066886b0656)))) (q (q (q (w 0x1cdc283879f0306 0x1832066c83f0e12 0x141c3c886f1089e 0x1cac09387030f12) (w 0x45e001884d0e12 0x17e2092c3b70249 0x45c1958133085a 0x151453781250a32)) (q (w 0x20fc1b980cd10ca 0x1bb442a8003109a 0x1ebc3a785070f3e 0x340c65f8ac4819b) (w 0x9942d08951039e 0x45e22080030332 0x191c2a580eb15a1 0x1e4422685f70bfa))) (q (q (w 0x13942b88ad30d12 0x132c10780ef09c6 0x141c3cf87090e6e 0x29ac1cc83c081d7) (w 0x3ac24e83b30092 0x15c407784e509c6 0x1cdc283879f0006 0x132c10784070e12)) (q (w 0xcac3d18267037a 0x170c220811710d6 0x1a2447488551166 0x218443480cd15a6) (w 0xfac58140eb8306 0x1cec35d860c822f 0x11f408b812589d6 0x45e2a2849d0382))))) (q (q (q (q (w 0x172a093ca4514dd 0xdac09341338852 0x45c1d98133083e 0x1dcc0d4800317a2) (w 0x1c2439b85070f22 0x45e2a287af0e9e 0x1712093c8ff09d5 0x11f4092859507d6)) (q (w 0x1e443b9849d0382 0x49638487370a0e 0x113445485fd0be5 0x12041b881268267) (w 0x4cc37888a90322 0x14744318125076a 0x23a40d4884d022e 0x1c2439585070f22))) (q (q (w 0x218443485450006 0x45e0c180570002 0x496454863f1311 0x3be32180ef10c5) (w 0xcac265820f024a 0x3340758865022e 0x1dcc3c8879f0e6e 0x215406585070e12)) (q (w 0x21a4418800110c2 0x2f9a065c0570246 0x1e443b9842d024a 0x37444cd40cd8a0e) (w 0x1c243958003109a 0x3ae0c2812f0306 0x45e00182691099 0x1cd42f3854b04c1)))) (q (q (q (w 0x17fc113852512ba 0x25fc283879f0f22 0x20fc47484410f5e 0x614075886b022e) (w 0x17ca092c18310c2 0xda2093c9f50a3a 0x11cc233800b1b6a 0x49a099c03d11d2)) (q (w 0x141c3cf86490bfa 0x4cc26d84e10656 0x23a4220896f024a 0x21ac08b883f025e) (w 0x2184434818501d6 0x1b2075c1830006 0x61407588650482 0x1c24395884d025e))) (q (q (w 0x1b60c188690006 0x3112075c6870ec9 0x45e0c487810766 0x20c4036870901d6) (w 0x20fc06581a90216 0xc426800110c2 0x5cc25d40eb80ae 0x2d40568a431336)) (q (w 0x64c24c8071089a 0x1a1c001884d0306 0x2b60d289490e56 0x1b0c26e81710259) (w 0x208421483b305e2 0x62407f854d0f02 0xdc12e80ad01ca 0x9940758951039e)))))) (q (q (q (q (q (w 0x6b43848719034a 0x20c403688e91166 0xdcc06581a90216 0x60c0008861107e) (w 0x2b602b8003109a 0x1f437d842b0b95 0x21340c980830932 0x1a1c28387730006)) (q (w 0x45c21687090e56 0xdcc2a281a90216 0x124c001884d10c2 0x2b44328a6f0a22) (w 0x1e44426883f06e6 0x1d3c384872b0a0e 0x21a443080030f5e 0x15c000883100da))) (q (q (w 0xbc43ba407d8196 0x33e40838cff025a 0xd4005815101b6 0x23a445981ad034a) (w 0x4cc3d34083807a 0x11042d085250a3a 0x23a445989e10106 0x21942a28632815b)) (q (w 0x20c0b38937015a 0x6a4435810b00fa 0x21a443085070f22 0x402b80cb0306) (w 0x10dc2ba850480fb 0x19fc387871f0786 0x15343c083e50092 0x258c0c480fd01ee)))) (q (q (q (w 0xc4268373019a 0x1d3c3848719035e 0xcac26588610f5e 0x2c63981bc8093) (w 0x59c3d0803509c2 0x20fc01e832b0c7a 0x21a4036807d0092 0x15c00084bf1062)) (q (w 0x28e40de40838196 0x532056c8e90882 0x2440c9800b01ca 0x25bc09980ad00e2) (w 0x22cc0d680030882 0x2b601e818311d2 0x208449b8c991895 0x9044f0800b006a))) (q (q (w 0xf404180ad10ca 0x132c1338049107e 0x1f431e832b0dbe 0x20c443488b300da) (w 0x32c25f884d0306 0x1ebc34187090d0e 0x600080570006 0x23ec5ea861b13cd)) (q (w 0x2d1461b40358b4a 0x156457f861f039e 0x279c255864e8093 0x2ed2024c5590092) (w 0x1ccc28d80578e5a 0x185417b863a80db 0x20e2f78bc080fb 0x2142056cae71805))))) (q (q (q (q (w 0xb5c1ad40b581fe 0x3360168b348197 0x18446498bc5039d 0x2b2426e40eb85de) (w 0x37241e58bb481fb 0x42e28d8a7114e6 0x159208bc1551235 0x35cc4dc8d390476)) (q (w 0xd42908048824b 0x1bcc43940498ab2 0x4b62af8368824f 0x20c4435870d13ed) (w 0x536255822e8267 0x37da0b3cbab1769 0x1320b8c90d18c2 0x116414e89f50f6e))) (q (q (w 0x179c0ec81d3089a 0x1a0c4bf809b0bd6 0x3fc13887af0e26 0x5ce6368b24809b) (w 0x28a0c2c5fd0ec1 0x24c434380bd052e 0x28e3848b8f175e 0x3ec07a870506f5)) (q (w 0x9ac4c740fb81fe 0xddc161808104e6 0x263a0c4c7af0d06 0x9cc1358c5706f2) (w 0xb0c5fb81918a92 0x206441981db1812 0x1ebc3a78683106a 0xb0c13d82c08327)))) (q (q (q (w 0x6ae01f81db0102 0x6320d7c18b1215 0x1a8436d80770356 0x22433a868c831b) (w 0x16945788a308113 0x1862019cb7d0066 0x9bc4ba810101aa 0x76c1b986e91746)) (q (w 0x1d3c56986db0ae2 0x12bc0a641ab8f5e 0x6f628a85ea829b 0x70649f8ca71685) (w 0x17ac2268c1913a5 0x26a20fbc7af12fe 0xc42642019a62 0x144468b851a8413))) (q (q (w 0x25640a583da844f 0x1edc184414b82ba 0x8ee000880a845f 0x18e16d80631065) (w 0x2b4c36d841b11d9 0x2b74434806304e2 0x24bc65240638a3e 0x76c2a28ad305aa)) (q (w 0x18c2b8886110ca 0x98a120c8691062 0x1694481805b13ce 0x1dc41918a3c80b7) (w 0x14ac2a188fb087a 0x91e43887af0e9e 0x213402d801b1861 0x16943d7874f0dd2))))))))) (q (q (q (q (q (q (q (q (w 0x21c46208247108e 0x144403182b31506 0x2e1202dc241024a 0x16e120805b0006) (w 0x26a2031c26f00cd 0xcac08142418a32 0x21a402d883110d6 0x147c52a8b3480b7)) (q (w 0x3344b4801a848f 0x2a041fc802c8037 0x2c8c27c802c819b 0x9bc0808c4c805b) (w 0xc0412ec1db0586 0x98e159835084c3 0x242c46a804113ad 0x97464e42659066))) (q (q (w 0xa6c1328271064e 0x1bb448880cb1532 0x2b4c36d892f0a0e 0x219412ec7af12fe) (w 0x147c52a8b35109a 0x16c31e86290ae2 0xb4453486d684cb 0x18444888a990646)) (q (w 0x2a74255886504f3 0xb445728a5a84f7 0xa164888a990646 0x99413d80cd10ca) (w 0x974426426580b6 0x18f43148a9911ca 0xa36080867084f7 0x1f84259884d04de)))) (q (q (q (w 0xb0c6f58ba305b2 0x295c42287ad130e 0xacc13d886f106e 0x9ee56986db125e) (w 0xa1419185ab114d 0x80443742859222 0x144400d884d050a 0xacc132827b062e)) (q (w 0x16c3d7874f0ae2 0x87c05e802e8037 0xb04020800f0466 0x242c46a8987057a) (w 0x74c64e402f83b6 0x9c41938987064a 0x8061aa802f1066 0x10a42a180ab0849))) (q (q (w 0x161c2c885c90b8e 0x242c46a8071041e 0x84464e426594aa 0x20cc138827b8612) (w 0xd4c16b82d304ca 0x18f42b8820105a2 0x24bc28387730dda 0x25fc56986890db6)) (q (w 0x18a428f801b0f5e 0x1f6a132c86500b6 0x28dc59182d101e6 0x76c1d640f38412) (w 0xa7e59187da851f 0xa3e2a1828f10c1 0xc5c066851101e6 0xc02d82b304ca))))) (q (q (q (q (w 0xbc1aa40cd8036 0xb0c146867884cb 0x20c4138826f0422 0x10413282d705a6) (w 0x15c40ed890b11aa 0xb5c169827a851b 0x20cc138820106a6 0x16c3148571051a)) (q (w 0x261a13dc2090c7a 0x1bb413d406380c6 0x1a2436d892f0a0e 0x6c3d7897f15a6) (w 0x1d3c374883e84f7 0x144443082090f5e 0x9ec02d82b3062e 0x19c200dc01b019a))) (q (q (w 0x242c13782c3001e 0x84464e867903b6 0xb5c16984d70612 0x9c4104820106a6) (w 0x19745648094819b 0x2b5c40b420187a2 0x97449187e684f7 0x1bb43148ad71542)) (q (w 0x6c602428d8a0e 0x189c0a0880a854f 0xaa6435820910aa 0xec433484e11a49) (w 0x4bc2c381c30b22 0xcac379892d041e 0x6c418827110d6 0x332155c2a70a3e)))) (q (q (q (w 0x1b6c49785070dda 0x1ebc4bf8ad30d12 0x39407c86ee855b 0x11640de42af8412) (w 0x19e433881bd8e92 0x76c0ec82b78d02 0x1c4c16182d705a6 0x135c108812f055e)) (q (w 0xab419586f3125a 0x25fc155883104e2 0x2b4c3d786db0d12 0x18a42b882a70412) (w 0x4bc15742ab80b6 0x40426b8670855b 0xafe6f582c304de 0x28c4048843f0055))) (q (q (w 0x1444297836b084e 0x24aa015c38507a2 0x85c10882d70102 0x94c1aa87a31216) (w 0xac42a832b1016 0x23a40ed81ab107e 0x22cc430883110d6 0xa9c10482ab0036)) (q (w 0x1a2449785070dda 0xae3d7874f15a6 0xb2e43981ab1091 0x22435680130481) (w 0x235448582171bd6 0x8240ed826f0f3a 0x1d3c56986db125e 0x19c2009c1830f5e)))))) (q (q (q (q (q (w 0x95c6f58073042e 0x4c1aa826f04a6 0x21ac19588610c0a 0x6c2b884071062) (w 0xa9c10482ab0566 0x1b6c49785070dda 0x20fa009c02b15a6 0x6e41888610356)) (q (w 0xa9c10482ab0026 0x19c410b81448027 0x12cc426826f0202 0xb0c6f582d90fce) (w 0x21cc42f81db130e 0x9c456986db125e 0xa6c16b82608057 0x24bc3b88b2711aa))) (q (q (w 0x1ce4268ad30db6 0x4745d28873166a 0x20c456b805b0026 0x51615488308113) (w 0x24b456982ad0ed1 0x20c4138802b0656 0x147c10a8385028a 0xacc009805b0112)) (q (w 0x15fc14785d48057 0x108c0e78a190a22 0x110467080931976 0xd4459181b50362) (w 0x2240d2802b023a 0xae02d80130566 0x3012044c45d1645 0x6ae009851f024a)))) (q (q (q (w 0x20c441f860500c5 0x1b6c15981ab0412 0x18e0158ad30d12 0x36159800d06a1) (w 0xac4188ad70595 0x36006884d00c6 0x342d28c2d114d 0x36031805b0026)) (q (w 0x18c006801b0411 0x5cc639400d8056 0x6e26688168027 0x94433e803f1b95) (w 0x261c16e8b3f038e 0x40407c8327064a 0x1c4c104879d0db6 0x200c54c827115a6))) (q (q (w 0xacc40a889f1022 0xb4c193871c8057 0x16e48887af05ae 0x2a0c43e8a9915ae) (w 0x9c400685230ae2 0x94459f4063826e 0x261c377812f1b96 0x1c4c36d80e501f2)) (q (w 0x4de138820915a6 0x6401581739062 0x6ae16d8063001a 0x17aa0dac6f70dd5) (w 0x76428a867d08b2 0x71c33c82c30d5a 0x135c0978211055e 0x1a244bf86df0612))))) (q (q (q (q (w 0xd4c16b82d30db6 0x9c409b8ad30f5e 0x18c10481ab1072 0x6429185710056) (w 0x764161402b801a 0xb7430140638202 0x844031867d10d2 0x276c191830909ae)) (q (w 0x17ac2f384590bfa 0x1ebc36d868912fe 0x824291857115a6 0x20c4092851104e2) (w 0xae006802b1446 0x49616d81371015 0x6ae26b8211056d 0xcac37982d705a6))) (q (q (w 0x49440a8883026e 0x1b6c344897f00c6 0x8242b88ad30f5e 0x148c418802b04e2) (w 0x66511800d0032 0x2b4c09b81b5102d 0x49600181668057 0x6600680191446)) (q (w 0x1f4205ac0b51099 0x158459d42179646 0x14e40fd80aa8483 0x2a62130c5610a76) (w 0x20c4432827100b6 0x18f431485230ae2 0x177a02dc019001a 0x29c00283930966)))) (q (q (q (w 0xe9c10288c71546 0x2f5412f861b1936 0x16943df88fb006a 0xacc02d8559018a) (w 0x6b2002c00d0032 0x30e459140359646 0x8744f7405b8006 0x29e30e8b230362)) (q (w 0x16b4594855f1551 0x279413080a7039e 0x17467a41b18006 0x107452a858513aa) (w 0x98202ec0a70b56 0x2c8a053c24114aa 0x73c633821d07e6 0x6c402e80a71b92))) (q (q (w 0xc00680190566 0x16c0d6405d800a 0x4dc16c829e80b7 0xc00c8c3900b6) (w 0x89a02dc831000a 0x17402d88550dca 0x14104800d1062 0x16e59a884c800b)) (q (w 0x1402ec5c11419 0x5c459a8d94814f 0x29e0068019014e 0x11741e58b3701f9) (w 0x25f2053c005014e 0x9c46e585eb025e 0x83c2c187af12fe 0xb5c11741b18a22))))))) (q (q (q (q (q (q (w 0x1a2409b835305a6 0x17ac22c827115a6 0x20c41388c0500c6 0x1ebc36d897f06a2) (w 0x2cd4426851115a6 0xacc00c8005014e 0x162c0d88830840b 0x29e10283cb014e)) (q (w 0x29c57480031809 0x14a2053c205000a 0x2a6448880cb05a6 0x8760028c04840b) (w 0xc220a2c0050289 0xd4c16982d70356 0x1a244bf80630056 0x82456987af0db6))) (q (q (w 0x5140c1883104e2 0x342918571043a 0x29e0538145800a 0x162c16985910d39) (w 0x1340d8802b0ee6 0x144441888650a0e 0x148c1e881711b92 0x1400c8629001a)) (q (w 0x29c11881c9039a 0x6f2015c21d0412 0xb4c16b80670d02 0x1bb4344897f06aa) (w 0xcac2838ad30f5e 0x20c4138886b107e 0x8c400285230ae2 0x3410e8209014e)))) (q (q (q (w 0x2e5a002c1450056 0x3012015c3750236 0xacc0068019150a 0x31541b4404d800a) (w 0x172033c0091736 0xa2c23a81cd06ce 0x2ce403385e114fa 0x29e28d8a850402)) (q (w 0x3f61eb815b01f9 0x157c3fd81c900b9 0x3f40ae83cb06d2 0x13e28d8a85009e) (w 0xa2c1b381cd1355 0x146c2f08a7d08ea 0x1c004814a80bb 0xd4202ec51b00ba))) (q (q (w 0xc053805d009e 0x3400c8a85009a 0x15a026c0050566 0x1428d804d0e66) (w 0x13b2002c00d0032 0x1e8c42a400d86ca 0x1b84437401990d6 0x1aac1398a66809b)) (q (w 0x8cc047804f931e 0x36e4169825704a6 0x1df40ed85450a92 0x23cc6048835106e) (w 0x141c37682b31066 0x25fc3a78ad3125e 0x248a02bc0050f5e 0x1443a87df04ba))))) (q (q (q (q (w 0x2a0c55088770c52 0x1428386ed10ea 0x346c68a898480bb 0x1a740e381d90b22) (w 0x254c54c80cb04a6 0xc9c6f9886f03fa 0x308c5f08323064a 0x15c138805d0432)) (q (w 0x141c3b986ed0566 0x15e31e8ad3125e 0x263c2f582990e69 0x40407c8253092e) (w 0x64c0ed89a90a92 0x23cc6048835106e 0x2b4c49782b31066 0x143d7897f0e9e))) (q (q (w 0x33416d826480bb 0x24bc28386ed10da 0x25fc56986890db6 0x17431e80050f5e) (w 0x373a053c0570412 0x37cc3d4812f055e 0x17405382191846 0x24bc15980570412)) (q (w 0x1084416405795a6 0xecc206842900e2 0x291c501825706d6 0x20dc41d81db1352) (w 0x1dcc41988f3106a 0x1d3c569892f0a0e 0x1433289df0f5e 0xa341ae405d80ae)))) (q (q (q (w 0x141c37682b310ea 0x29e02e8057000a 0x9c410c8df3024d 0x76c15f8208819b) (w 0x21b405381b50656 0x17413880cd10f2 0x24bc36d868900ae 0x22e202bc00515a6)) (q (w 0x1a7202ecb5f1266 0x22e2053c5930666 0x21d2066c933122e 0x9c428386ed040a) (w 0x195a07ec7af12fe 0x164433880c3030a 0x19e434e81d9007e 0x32c690825311ce))) (q (q (w 0x24bc28387730dda 0xc8c611821915a6 0x9c45f08327064a 0xd1c23b8d648203) (w 0x3f408088648237 0x18f42918a230c52 0x3014418800500ae 0x122406d847680af)) (q (w 0x3f627a8d6502f6 0xc9c07c81d31319 0xfc3d48253064a 0x167c10c8c2317c2) (w 0x9c4031892f10c6 0x8240028ad30db6 0x16f201fc0571062 0xacc49f81c10546)))))) (q (q (q (q (q (w 0x313202bc03f000a 0x1dcc34e406381ea 0x244428382d30666 0x3ca080ca831532) (w 0x296c57384f90abe 0x49e30882f91a26 0x1e421785730821 0x225203cccd5171a)) (q (w 0x218c41882190566 0x145c6504145800a 0x1a8c35286ad0d52 0x21607c80848297) (w 0x165402186fd0e15 0x27dc2be854f06fa 0x1d2438385170c66 0x1c2439587910d02))) (q (q (w 0x74c473866513be 0x24bc10c825303b2 0xd54193832515a6 0x56e28386ed05b6) (w 0x52c4958645036d 0xc9c0ad807900fe 0x74c0ec8329064a 0xb6c129835511ce)) (q (w 0x1dcc37682090a46 0x1c64569892f0a0e 0x86433289df0e12 0x4418886910c6) (w 0x14511803f028a 0x19e404287128003 0x443240799256 0xd5415a8c568003)))) (q (q (q (w 0x164445383231666 0x1bb434489df13ee 0x8642838ad30cca 0x402b851110c6) (w 0x374418803f000a 0x14ea000c831000a 0x74c03c403f8c72 0x290202bc01100fe)) (q (w 0x223c0e8855b007e 0x40c1918bad18ae 0x218c10c866513be 0x16444fc85d4807f) (w 0x24c21183b30af6 0x277c28387910882 0x15c62b40798cca 0x40c193832511ce))) (q (q (w 0xfc0d98079107e 0x5144188219026e 0x218c104826305b6 0x288c0008ad3125e) (w 0xd4c5f0403f800a 0xfe01f886880af 0x2fec2478b3515c9 0x24fc0e082a10546)) (q (w 0x1fe10988d480f3 0x7ec5918b351629 0x7e461b871b0b62 0x1f7a042c5590a76) (w 0x37cc04d80939246 0x2b4c36d892f03b6 0xc9c0ec898c8137 0x2f8409c813d192e))))) (q (q (q (q (w 0x26c4368219171e 0x9c456986db125e 0x1f7c25980728137 0xb64569892f1be6) (w 0x41408d885680e7 0x440d18d1b021a 0x239c62b81b900e2 0xc8c1938953038e)) (q (w 0x8645c78be1025e 0x202c039886d0fba 0xb4c16c82d70136 0x24bc0028271164e) (w 0x1e401f883115a6 0xfc00282b30a3a 0x148463c8a368023 0xacc0088559010a))) (q (q (w 0x4601f8001000a 0x202a039c07f0ac5 0x2b4c36d8a9102e6 0x20c413880110412) (w 0x218c418827100ae 0x2d0202bc011000a 0x120c1508bfb113a 0x15c5a1893f0382)) (q (w 0xfc00282b30a3a 0x2caa03cc0110006 0x3cc04dc36317b6 0x1e42ac80570c22) (w 0x6000803f0022 0x2e62008c2d719a1 0xa0c211836b169e 0x25bc5cf403f934e)))) (q (q (q (w 0x3644184057934e 0x6002800110c6 0x2082002c11500ad 0xd9c00640798002) (w 0xa62358028801b 0x1e603c834f0475 0x24ea06cc4290df1 0xc9408440dd8002)) (q (w 0x2b4c4888a99125e 0x4103886281e7 0xc9c18280548207 0x244467180b9064a) (w 0x204440688090016 0x15466f885480ab 0x19940ae89430766 0x295459a884d1a76))) (q (q (w 0xe1403c83510042 0x16a02ac8310a3e 0x1f34082c23d1136 0x217c03880751262) (w 0x250c3438d2d1a82 0x101c332870915ae 0x147c1c2857100f2 0x15641880551016)) (q (w 0xa1454e84ab04f1 0x42602a886500f2 0x2d842c5820f05bd 0x4bc0a887ed0a06) (w 0xa1c239802913ea 0xf41e880950016 0x2a2014c0790042 0x226c59a884d1646)))))))) (q (q (q (q (w 0x217c28480710f9a 0x1c2456b86871a5a 0x154014807904f6 0xa6084883106a2) (w 0x24cc66481750131 0x15601e83d1012a 0xf1c63e8a3b1131 0x1f6204acb35029a)) (q (w 0xb941d987d119be 0x31f464e858b1646 0x1a7410783010b22 0x250c3bf877301e6) (w 0x19942838325064e 0x18a400089111532 0x15431e85230ae2 0xd440108095109a))) (q (q (w 0xa4418886500f2 0xf5400540a9980a 0x2ce453980671b92 0xa4054851b14e2) (w 0xa603c83510042 0x6544678b9d06d1 0x41c6b084b50072 0xc0108bd10016)) (q (w 0x6b417a88e91166 0xf4009800a8153 0x1e41a888b30042 0x1945a982288027) (w 0x2c8c27c8c7d0876 0x144439a40f380f2 0x164431f83b30b12 0x83c108869d19be)))) (q (w 0x1e744a1877304da 0x141c36f84cb196e 0x18a409188650cca 0x215419584550a46) (w 0x21ac41882090026 0x23a403c80a901e6 0xa41a881ad1166 0xf39016)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1761313),(2,41875732783973988844926441405564969074),(6,9335174029561348972757),(8,59485386977857125768495071762244272166),(9,8670956116773820416033),(10,238046415151118),(12,11585690305246423040031),(13,9297870648418910011422),(14,15436406921),(15,465521978768795551508016021619),(16,136903090692231),(18,954876934013198478),(19,8523413693780991590568),(20,8855495615104953860128),(21,616565172294882412766738841714),(22,9335174026807401980018),(23,767614102499545250082788409399),(25,1139543212648259791),(26,136902889160737),(29,54710497992602620552970380),(30,14698537099),(31,7261726632733512506316498951528486),(35,58830448975883),(36,76473745654668520271782003),(37,76473450479741741410123921),(38,8855491124144945102947),(39,4125806661722910745488932868929089597750968326),(40,626459624078972236524669714566),(42,76473229100791863128080518),(43,5111783787106199810167836115632335),(44,15436529835),(45,16711778390),(46,5132066196407619976145780923236467),(47,70730683825116388485349511),(49,6125438745612245945675302423420934),(50,936862535705043083),(51,616565172294882412767007105138),(52,75264524642080826546430097),(54,1121528814138876018),(55,1121528813870399654),(57,4126125196258468221875584620486876022484443191),(59,1288047087694594070),(60,2031802),(62,1121523862712033394),(63,1360145918250639405),(65,606659232653117013927694352498),(66,9335174030110903517366),(68,9187564045425337655449),(69,409845160357314579),(71,517972787932028935),(73,1121524957189947416),(74,626472924181683594133886976134),(75,8388976672),(77,1139544862318461133),(81,34458333727990772299718682),(82,37783396119155231135227910),(83,7464236255425580095622086169927732),(84,75264303276667035645624353),(85,9335174025161289031864),(86,1139520668767199389),(90,981902374228910111),(91,1612416774937829446),(93,40047435733292929892423957012279459871),(98,139104395567159),(99,4462669911486872350414054800588938),(101,175925551767584),(102,626472924366164547868888203418),(104,986406526230118514),(106,886458763679773548575596142614),(107,950359589014364275),(108,932323193627697223),(110,1523871),(112,127248593081348227099713558),(113,55315034689386229911437448),(116,68727597850679),(117,76473745654668521144508530),(119,7708172355278779772847694530707482),(120,1040449725315334286),(121,8855495615104953860211),(125,23576710133417695275835402),(126,5131991912145547659635698408038515),(128,4612194984565754224672),(129,8855491099954816442400),(130,2121160173947243844932241711368817450691839092935178248207),(133,9187537021628080119922),(136,3800263490556865429514),(137,103911029956634),(138,1121520566727778418),(139,986401031759044747),(140,113256610586646),(142,1085496716705767610),(143,1135039063399309484),(144,114857251103395483030028348),(145,119859249930267),(146,1117021915707228193),(147,626472924033776341080682717217),(148,69521278227999316228489303),(150,1121524415823773900),(153,109417084915129655837417570),(154,9150287688078612226075),(161,36558191909944769534374045653771845770),(163,27202970889757340920266758),(164,13824688159),(166,1121523315238363278),(167,66195440839381188409868402),(169,68726657867802),(172,626472622171607642554435346547),(175,7637663695530825400353),(176,990912328974418034),(177,20268245034),(178,6490997545790706143305672766152736),(179,1117021915708047474),(180,6125867125758188055376654693204012),(181,66497598507309101627875467),(183,436943330585811472800078855681969345478671),(184,9187564045425673199823),(186,1040445326933696657),(190,20605468108577185647608628124340977695),(191,1117024661197520928),(196,2332742040212665789989130447609878),(198,1072090532207288853195393327126),(199,1288047087694594062),(200,19109944616644284822007526763276951590),(202,126458200121478),(203,127008760782983),(204,1139543211708235809),(205,581898015048859899945064489075),(206,37783396483989136042557480),(207,11807033213143613030432),(208,596756922039106047840857882655),(211,111234457600773039487164461),(214,10604445729),(215,463901000269520919),(221,76473450479741743759220851),(225,9298240006267967348906),(226,43432857034774),(227,222104838832168),(235,13208413748962376736809),(238,3800263490556664102922),(239,128656686399646),(242,1135035756071837728),(244,9150666037732418633760),(245,623994626251401542333050617880),(246,16624648679265192862998538),(248,1612345298024603689),(249,891425031574052344718489616454),(251,66194370739048437453832234),(256,9298240006267967594703),(257,72543223797119520225738892),(260,704545),(261,5301862431),(262,8892371075658583056529),(266,1139543212648317135),(267,1121508468004732952),(272,4766938251050645703121184612245618),(277,8634071641874446803142),(284,61964384938171274156474513),(285,16644522142),(287,70729835063185730297741448),(288,9187519004480456212649),(290,1139543212648161466),(291,76473745627646373356232819),(292,61484137663792733836753941482558447643),(295,2147737614),(300,1117024661197946912),(306,792375328036014902455224959031),(308,56630687948822),(315,17531416866987303042629638),(316,76473745551075277307519008),(317,1134993971475644446),(319,8338914727846504489074),(320,1288047087694594065),(323,100617327632498),(324,102816350888050),(328,837768498751094899),(356,1040445322906222615),(372,517972787999858726),(373,26297162157928485549760538),(375,9187564043223428407410),(380,1121530463137374361),(381,5111783787106199814651092227203186),(392,4612167953621134778447),(410,1135033560404377661),(411,37478951172067865624117276),(426,21475328056),(428,21475328032),(432,36272091640008665385730100),(438,26297235985448724523532298),(439,9335174021863693795442),(442,9187577556224219463794),(443,17594266599438),(450,1058470171944542394),(454,515045622238861879591110434838),(459,1121530461862592696),(464,121509995208846),(469,128103306305670),(472,138554573168781),(479,508966138433789994),(484,1040449725315358862),(512,103371201177208933120139334),(513,103367400792108542871592982),(517,8080637785666051260531),(522,1504245711217672206),(523,113808983597131),(524,1040455773166624934),(526,129207784546474),(536,1139531115805499549),(538,3099417838839076028432),(549,409868250168680467),(555,856757880895007686586643243027),(566,120410953375858),(569,120410684416114),(575,921139219441970303187357696050),(579,9335038901779036323954),(588,1540278906820018198),(589,188022327492630),(591,2147737617),(592,14943150779228091572246),(604,9335043406478376927403),(609,6912663594),(611,171154380106678286),(612,8388870173),(613,32989308600346),(627,391843406298734606),(637,9187537021624724537458),(639,109412398870107955571318843),(640,8523413693780991590534),(643,413),(645,4243233078744013463607),(646,10551929453568162258958),(653,129208120270962),(655,15436898419),(656,15705333875),(662,113260302041103),(682,7261726632732959085979889155498082),(683,891425031574052344718489354278),(689,503677388511116232134092336718140674596908),(690,1139543212648005808),(691,111834161457776018038775858),(710,56628540162062),(718,12215058464),(719,15704997902),(724,10551947481162623213590),(727,1058458625931321514),(730,1121528812594897041),(731,9335151492319476555933),(734,9335174029561348718773),(739,202317723697256),(740,202317723697232),(744,9335137998013873062076),(754,517963990765592607),(762,134155586650226),(763,134154512908402),(765,124258908258418),(768,503677388511116232134092336718140540289056),(770,15436529703),(772,8855491084563197567006),(773,14832722120),(776,139104933027954),(777,136905641074802),(780,47834259308566),(783,1085494517749325969),(786,138554908246131),(789,43432857034778),(791,13872514559911175979064),(792,206716307144760),(793,206716307046456),(801,563012083009683516),(803,1711436585663037500),(805,37782916774041237999403034),(806,4612203994514123972650),(809,32438948806682),(816,1540278906819895327),(818,416),(822,72846488431799449416040480),(825,8486466158039661658246),(827,218254266155014),(828,213308745809960),(829,34456525915544702910005266),(830,222652312666118),(831,224851335921670),(832,224853617901608),(833,3449143),(834,66528037625936),(835,3514655),(836,3547451),(839,1085496717980688557),(841,936862535503691847),(843,3383583),(847,10994750418568285085706),(848,3547423),(858,1121517817948725405),(860,3186987),(867,9298240005717674803242),(871,1666430276136091730),(873,1697887849535553558),(877,3547447),(878,3383611),(879,32989308665882),(891,3547457),(900,428),(905,30790016974870),(907,175929981067296),(912,71335294367430789385797746),(915,3449175),(917,3514711),(918,1085496717980836020),(920,1139547609016713330),(921,1121525515335147634),(922,63779392733266),(923,3514715),(927,10551929453568162258970),(928,1058466323049701515),(929,1062974317032202355),(934,63228026216470),(935,3449191),(936,3481959),(937,76171514199766513923932342),(942,8523413693231168536710),(943,3948013107173992423450),(945,311),(946,1288072926217846806),(948,1035927973544738838),(952,491552),(956,202324166189164),(958,1080966169043075104),(959,3416435),(961,132505178595344),(962,9150666053128802877545),(963,9003029041347177382002),(972,986403230916870298),(974,491576),(983,420),(984,8670960626972396986483),(985,517970588104056911),(988,127004733890631),(1016,93700901424897285605965855),(1021,8671014676762847412338),(1033,7626810007714714941075601494573086),(1063,1139539913509134509),(1065,224308023312483),(1075,136351656902688),(1085,842271545871089778),(1092,1612416773058781282),(1096,136354877808745),(1099,409860003831472150),(1101,1058459725644046478),(1103,819742001720664094),(1105,1058472920454586482),(1106,14430077081),(1107,1139547610761625714),(1109,126457998794886),(1110,138554573144173),(1112,517972787932479526),(1113,10604478497),(1114,108203325485551235583762487),(1117,1121511768218574962),(1119,9335137998015013806219),(1120,8634112154473641828406),(1124,30239187271703),(1125,1017933926738837618),(1127,116562259992721),(1128,1121528813870309583),(1130,166033168457770),(1132,517972787932512298),(1135,114363101986887),(1137,409860003831472142),(1140,10604380193),(1144,1085496718316396658),(1145,8634112156672665083962),(1146,10469253151),(1148,11437499269896189689875),(1150,130304208887976),(1154,1139543212648317130),(1155,17044175241230),(1156,3481935),(1157,6912663566),(1158,8892389116448727556303),(1159,3416379),(1160,7583793184),(1161,355814609279770649),(1164,3481903),(1166,164380478373928),(1167,623997044287575753677314777203),(1169,16711360598),(1171,16644489248),(1175,3547439),(1176,17594266632214),(1178,3416445),(1179,16644489273),(1181,1302582),(1183,1139547610090455154),(1185,3416411),(1186,1053936331586150541),(1191,8486484121853924925523),(1192,1139531664151781490),(1195,136904768463029),(1196,1040455772025569414),(1197,8633787858466026315806),(1198,128658296430691),(1200,517973337956999210),(1205,3481969),(1211,3383659),(1212,76473745654661923538010226),(1215,3449203),(1217,986399381619105906),(1222,1918659564040838266886),(1223,3947837442596651810822),(1224,9298275992726473170974),(1227,1117021357562339383),(1228,1085466478122467473),(1229,9335038905074752634913),(1233,136349642858551),(1235,132505379938511),(1236,1612345298024710199),(1237,623994324019996184319509495980),(1238,129207784136843),(1240,129207784038539),(1241,1139543212648267957),(1242,11807033228536776048672),(1243,1121528814205984944),(1244,1139543212648317098),(1246,1139547610761617589),(1248,157232243326993),(1250,9187564045424129581225),(1252,15168348274),(1255,990912327095312498),(1256,3481963),(1257,58830449360938),(1261,1139544862318485692),(1262,3984978645767349035034),(1263,3416427),(1265,1053968764360261670),(1267,132505379938449),(1268,1085497268072161425),(1269,990912328639144093),(1275,1630362445917470779),(1277,76171182131349938308202610),(1280,1121520564580032626),(1281,1657393389933256784),(1285,1810641),(1289,32437740757006),(1293,1504245711217672223),(1294,71032952232058840738758770),(1296,28521611278),(1297,16643448864),(1303,9335169523759611019379),(1306,819734300642762767),(1307,1139547610493157490),(1308,1058466322915647630),(1310,76473708761182573486997692),(1315,13356005721448725102666),(1316,1067469673812541582),(1317,1117005962520485920),(1318,1040449725517127830),(1322,1139539913509298381),(1323,1080990366620844071),(1325,1139547609687883890),(1327,126455716831366),(1330,114363102478471),(1332,9335174000970690699378),(1333,8486466158589753508040),(1335,13208413754460270772294),(1336,1121523315976364201),(1338,119861130453138),(1340,8560329705974331457736),(1342,8338910223695174844530),(1345,8120623136),(1346,9335174026812368273522),(1347,9187442435589269823671),(1354,9150404802557564420126),(1356,7583760416),(1359,1121528814205984976),(1360,1441214006856777753),(1363,1139539913106628796),(1365,224858516987944),(1367,129206643695786),(1369,927841589400092687),(1370,9335137993614417010803),(1371,175930249535520),(1372,623994324019964650324212531314),(1373,1121528814205788361),(1375,166030081343529),(1381,1017933924591100018),(1382,9298240006267967471818),(1385,432),(1386,1058466323184050376),(1387,8389091360),(1389,1540294300586926102),(1395,139103053611165),(1399,8892389116448727548018),(1400,132506990485703),(1401,981902925864427635),(1402,8043748803866770071667),(1407,1121528813870252205),(1408,7564079388915934544008),(1410,36271648864101102147436584),(1413,12618090908207934595091),(1417,124255217016946),(1419,1139543211507310793),(1423,9298244509318174605513),(1425,16711778457),(1426,121510733349021),(1427,458784),(1430,1085496718383489169),(1431,1139539913039519931),(1432,1085496717980852429),(1434,16711868620),(1436,1121523315976560841),(1440,76473745587107379573063794),(1441,1139547610090717298),(1442,1139547610493149365),(1443,1139544860908806325),(1444,1139547609687875765),(1445,76473745654662473360932978),(1450,97318256050320),(1451,129758144053347),(1452,9298280537012527595635),(1455,9335038907277064642675),(1456,130306826453197),(1459,1058466322848104590),(1461,1121520566325100658),(1462,1139547609687761010),(1464,1044962122311327951),(1467,9335174018562608398450),(1471,986399382491603098),(1472,114363102224523),(1479,58827831918618),(1480,114363102478351),(1483,9187537018878160076914),(1484,9298244509318241714379),(1486,1058460275534569670),(1487,76171514199766512648708300),(1490,139104396075212),(1491,9298276032309361516649),(1492,1657463217445486696),(1494,1139527816330846322),(1495,58827899101210),(1499,238046415151121),(1500,9335169526511544524915),(1506,1121530463137489065),(1508,9298240006267967209642),(1514,139104597410001),(1517,132506722214088),(1518,8855419042361449373723),(1524,69520835506141546326319119),(1529,9187564044872695849074),(1530,1824007878944710662),(1532,896339319089276680710371368990),(1533,139102986346675),(1535,10470006845),(1538,16912957472),(1539,108203325485551235583762470),(1542,10551947455322220896270),(1543,1040448076048335047),(1547,28723617905),(1550,8486430102296889712670),(1554,1085485721588998279),(1558,1548320),(1559,1035941176207327271),(1565,119860592730187),(1566,13356357008817132494890),(1572,12322888959833657655327),(1573,11437373169657520111647),(1574,91276150117890668661719046),(1575,1558361475654434842),(1576,13825720335),(1577,5111707026057354508643886771110033),(1579,344102),(1582,13356005721448725102651),(1584,9187564045424532250829),(1585,8744693534779314937998),(1589,11143175551487534530598),(1591,1040445877024596103),(1597,1121530463808970936),(1601,1751930493697449994),(1603,136905104269465),(1604,3691249689),(1605,932355633516232839),(1610,21476384800),(1613,9335174032310597722319),(1617,222653185146895),(1623,11437526324480443850790),(1630,111829881547431942942285874),(1635,936862535235256395),(1637,8276139231400080858972935762116627),(1639,56826413324833400894414988),(1643,1116992773615460380),(1644,9335174026809415475353),(1645,1121528813870096557),(1648,1121528812259319953),(1649,12765664862997775466522),(1651,8707921672962383143112),(1654,9150638968851158327395),(1655,1116992772810154000),(1658,995415378242396298),(1666,102814874558598),(1668,26297162157928485549760526),(1669,1062978718434410635),(1671,1117005969499996217),(1672,1139514621117661341),(1674,1139540462795194525),(1678,936862535504150543),(1680,175929444204576),(1682,8117414156033902870561),(1683,13208386729564038815799),(1685,1080992565912535083),(1686,708177872841491411418101317646),(1689,9298240005716868702286),(1696,9298140900131283918875),(1699,9150666051479267893455),(1700,1135035761441079339),(1703,8117409652433872838689),(1706,1116992773749678110),(1712,55616380669045303061651592),(1725,109412029908202684592807978),(1726,6493965560761608634401),(1731,1117024661197946937),(1739,8671010166567827783815),(1746,113813212414094),(1749,936862535234707471),(1756,175929444237344),(1761,1080977170870697999),(1772,1121528813870358728),(1774,424),(1776,12322906976431257542670),(1783,1630361895557537869),(1787,129207314800844),(1788,85214298890254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce403382210015 0x4c079851b14e2 0x1e41a880210152 0x11fa009c0290006) (w 0x1ec65182770f16 0x1dfc14d80298102 0x2e43328911049e 0x4479877d0016)) (q (w 0x8443280130c52 0x19e01e835100f2 0xf141b483a30155 0x3ce4678025084a) (w 0x2c10c80b90221 0x1ec0b480f30f8e 0xc9c168807100ea 0x2a64509892f064a))) (q (q (w 0x21940008ad31222 0x341a8803d0042 0x18f403380790026 0x164468a87e880cf) (w 0xc8c4018bf90652 0x1994488806713be 0x263a033c8650026 0x7c432680b90102)) (q (w 0x23cc41d800b049e 0x1ebc3a788351066 0x3ce54c89110536 0x2e403d8d490221) (w 0x284c1938ad702d2 0x24bc14d80f30016 0x456989111532 0x3cc13d880281e7)))) (q (q (q (w 0x84432801300ce 0x19e01e835100f2 0x22c22d80bd0bd5 0x93c3bf829b0052) (w 0x1df441786651222 0x441b880311e6 0x3ce00980790c52 0x7740e3854913c5)) (q (w 0x24a084c07b1946 0x2e3c49880f701ce 0x24e03c82750272 0xa6c193810902d1) (w 0x44888a991426 0xc32073cad3125e 0x2f745938abf02fa 0x39c6958875009a))) (q (q (w 0x2b4c487892f0126 0x4c03c86290cca 0x24e31e806701e6 0xef43408ccb03b9) (w 0xa6c19381d50efe 0x1dc462b866513a6 0x20244078219164e 0x3cc049880d12b6)) (q (w 0x4c03c86290c7a 0x2a033cc0500ce 0x84049c03d1596 0x194a073c51d00f2) (w 0x272413c8d2b17ba 0x20c428e893f04ce 0x792079c07901ce 0x2b5c0798d410146))))) (q (q (q (q (w 0xd4400080e71062 0x9e2073c0670026 0x2724143800b007a 0x204456b8817127e) (w 0x147403380e71006 0x4c03c83510042 0x29e14d80a680cf 0x19c29181031061)) (q (w 0x11cc39840678026 0x8401e800b050e 0x10940328c0e81cf 0x282c11540f3919e) (w 0x73c51b8b6d0a62 0x2d0c39888bb058a 0x40e3088bc501ce 0x8642898abf02f9))) (q (q (w 0x28a084cad3125e 0x1c433940a39a82 0x218446c83b30b3e 0x8641a880030042) (w 0x1e4009883110c6 0x44c063410d80ce 0x1ac42a80650282 0x2c8c02e8ae70876)) (q (w 0x69403c810d1672 0x23a40d688f50006 0x4c29088631062 0x144c099406580ce) (w 0x4c33289df10c6 0x5e40508024821b 0x36c0a884b51ac2 0xf4592800b020e)))) (q (q (q (w 0xbd447481a50042 0x5040a94025835a 0x218c41880a190aa 0x446032886b0026) (w 0x4440128c3d10c9 0x21ac08688611672 0x148433289df00ca 0x8641a888f500f2)) (q (w 0x19c418801310c6 0x196073836e804b 0x19443580930141 0x218c00180210a3a) (w 0x2f142db8d1080cb 0x18445348b23096e 0xf40a7409385ea 0x8ac06340a1835a))) (q (q (w 0x233c589806b0a6e 0xb3c62984b706d2 0xa1c08380db096a 0x23a40d280130016) (w 0x2840d6809305ea 0xd4403c802100ce 0x36e25a80f2818f 0x6b447480c7011a)) (q (w 0xd82046c07900ce 0x191c501829d073a 0x138c1f38ba906aa 0x25ac2c9864b13ba) (w 0x1b743cf86ed0dc6 0xc8c4328219061a 0x28442a8141011a 0x94032809310d6)))))) (q (q (q (q (q (w 0x18a40d6883110c6 0x23d400980790042 0x4e405835100ce 0x250c3e680710209) (w 0x225c332849f11c6 0x15c42038d4110be 0x147c0098215070a 0x964188ad700f2)) (q (w 0x2c9c12481090995 0x218c10c886112ba 0x18a433289df0efe 0x20c403c863d004a) (w 0x19e012886280cb 0x2365938109175d 0x18a403388610246 0x19441880790c7a))) (q (q (w 0x26459a867280cb 0x19e01084410872 0xecc46c8ab710e5 0x284a033c21900ce) (w 0x1d3c289855500e2 0x2b5c43940998f5e 0x20c40f280670132 0x4c1a885070dda)) (q (w 0xf4032802500f2 0x3504046887280cf 0x218c56b80790c52 0x19401280671062) (w 0x14e416380aa804b 0xcc5af852100de 0x2e92032c8d10ab2 0x326c32f406798c2)))) (q (q (q (w 0x73c2d98aff19b6 0x2f6c033852114e2 0x15645a28065162e 0x1c400a406591a2) (w 0x1ef42208b990846 0x315a046cad3093e 0x1bc0e88ad71a92 0x1e42ac808d0a42)) (q (w 0x4c012806502e2 0x217a037c07906a2 0x1bc41881a115ae 0x4c012835100ca) (w 0x914009402580f2 0x2d2c4d3822a80cb 0x14745a189c91156 0x840738b1700ca))) (q (q (w 0x196009807906a2 0x110459a81950849 0x34b45db80710f9a 0x19400983510042) (w 0x1e4384868715a6 0x4746fb883115ae 0x12037c0250026 0x28a002c51d04fe)) (q (w 0x2664318ad70002 0x94032806f000a 0x20c403c83510026 0x269c5b08a9e800b) (w 0x11cc2fb8613173e 0xf400580eb050e 0x120c54340218042 0x15640818a37162e))))) (q (q (q (q (w 0x232032c02111a2 0x8403285590132 0x4c00288f106a2 0x108a002c02500f2) (w 0x1440540219732 0xecc55d8a6a800b 0x964b088d90b22 0x2fcc032c5b5039d)) (q (w 0x218c10c8025096a 0x6b400188610152 0x964748ce10882 0xac403589570301) (w 0x31ec5ed8b23039e 0x942ac8aff096e 0x20c417a844119c2 0xd440d688b311d2))) (q (q (w 0x140d280790026 0x524400400581ba 0x140a4880a8027 0x1be000893b004b) (w 0x23600e8a5f1af9 0x215422683d709bd 0x1cac1b984030c32 0xea04cc2090e12)) (q (w 0x3941678291054a 0x26b44d8808d0132 0x22cc002883f034a 0x20840d682f510c2) (w 0xee005851f0002 0x21541d981550815 0x218c10c8d7b11b2 0xc00580610076)))) (q (q (q (w 0x20c44598005107e 0xee4308ddd13a2 0x247c0e780ad1af9 0xb3c035802303c2) (w 0x38c14884b71646 0x69401d810f0062 0x20840d682f51166 0x8e03c800100de)) (q (w 0x15ac028827d16b1 0x7401b8369059e 0x41c25a8d61096e 0x22cc01180070012) (w 0x1bc41081ad05ea 0x202a00ec0790002 0x314412b40239892 0x64405403b800a))) (q (q (w 0x99c36f812f1572 0x8c1d98665121e 0x661958ddd1212 0x8e16780e504d1) (w 0x824016801910d5 0x8c0ef88b3035a 0x246400e803b03a2 0x20c443082f51bba)) (q (w 0x2084104883f035a 0x1403c800100de 0x76474806e8033 0x1d7416785110d9d) (w 0x73c029816a8047 0x16bc2d5811f0406 0x94c1078d0b155e 0x115401181d103c6))))))) (q (q (q (q (q (q (w 0xda41e7811710aa 0xbd400181a5096a 0x1ebc4bf8ddd1232 0x208425b80050412) (w 0x6b403c80190002 0x7403788b300c2 0x21541eb8b7e8077 0x16443a1880b0b52)) (q (w 0x1d7429f85430b8e 0x2c01d80e5059a 0x20c428387731166 0xe4c41f87090d0e) (w 0x640008821096e 0x6b400e807910ca 0xee0378003000a 0x34c22a819b10a9))) (q (q (w 0xc00282cf0046 0x41c10482f51166 0x8e0d680011042 0x90c312860b154d) (w 0x2cc31d81cd0b5e 0x107455785330406 0x8c0e88253041e 0x27425a836900d6)) (q (w 0x22cc0d2803b0012 0x25fc6ee891905ea 0x208425b80050f5e 0x7403c80190002) (w 0xa42004c06f035a 0x43c01882cf01c6 0x20840d2800703ce 0x58c2a040238002)))) (q (q (q (w 0x2443185210432 0x246425b80230726 0x7400c80031bba 0xbd400288311166) (w 0x40378821035a 0x8940a1400980f2 0x29c447e81cf0e42 0x42c28d8733083a)) (q (w 0x441081a5000a 0x14fc2a18ba88047 0x24bc3b9825303a2 0x218c10c876712ee) (w 0x45c005403b9062 0x13fc28888551596 0xc1c9803b18ba 0x1441f80011042))) (q (q (w 0x218c43588311166 0x1a24187405180de 0x1e642e3812f0ef6 0x65c2a180af1602) (w 0x20c400181a514f2 0xc4459806b000a 0xbd408782cf04ce 0x441081e7035a)) (q (w 0x18ec298803a8063 0x20c4288808313ee 0x441081ad05ea 0x21ac43288630b26) (w 0x18d43c3403b80de 0x43c01d8a790062 0x8642c9805103ce 0xda4035802310c6))))) (q (q (q (q (w 0x24c43584b7096a 0x6b445988310012 0x44108003000a 0x1bc03c88650032) (w 0x5da004c0dd003a 0x8ea00cc0d30192 0x215200ec0090112 0x21842cf801d0f66)) (q (w 0x21c104851f035a 0x202c0028025107e 0x37c0358180803b 0x2d646ec8b2312ae) (w 0x6b445982f5096e 0x40128821034a 0x7400280490ab2 0x2cb200ec23b0012))) (q (q (w 0x110c4e28b97016e 0x21c62483b30b3e 0xdcc6ee89090ea2 0x1441f820910c2) (w 0x2400e81ad1646 0x1611d802511d2 0xbbc034820d039d 0x8c002880a8047)) (q (w 0x23a400e88b3035a 0x8ec01281a51042 0x2d0a000c0090002 0x374000400594ea) (w 0x18ba004c2ff0003 0x21dc43c8785132e 0x762838791104a 0x2011c33b0001)))) (q (q (q (w 0x21ec00040258446 0xee0ab80008063 0x2028c3190001 0xd0400040538642) (w 0x1e6004821e80df 0x2041c34b0001 0xc740004089869a 0x24e18f8000811b)) (q (w 0x204cc3130001 0xcfc000409d8512 0x28e18d80008143 0x2054cb2f0001) (w 0x2d2400040ab9306 0x2be5008000815b 0x2059c9bd0001 0x1d0400040b793d6))) (q (q (w 0x3260048c6a818f 0xcda069c9cf0001 0x240a340dd8012 0x39e682800081c7) (w 0x2075cd4f0001 0x2433d40f3909e 0x41634780008207 0x1a7a083ccd90001)) (q (w 0x10c400041098012 0x43645f80008217 0x2087cb470001 0x333c000401f803e) (w 0x446004818c8003 0x12e2004c0090051 0xa6037810b09ea 0x2f405f88c10bd5)))))) (q (q (q (q (q (w 0x134452d40bd81ea 0x33b4438405180a2 0x208c326882a8227 0x46e5418800822f) (w 0x320c07d875503e5 0x844448424823b 0x46c40a411f8a26 0x209408b88268237)) (q (w 0x24fc0288b42822f 0x63c007893080a3 0x2132007c7090d0e 0x48e384872b0802) (w 0x349a099c7f11041 0x20ac4398879174e 0x295c6c38c4a826f 0x23545f441399022))) (q (q (w 0x63a09ec25304aa 0x9920a0c377035e 0x1a0c4108861126e 0x37743d786ed1232) (w 0x1bc45941438a0e 0x35e4cd80d700a6 0x38610480ff01c1 0x38440688b51029)) (q (w 0x1d4434181390286 0x208406b8ddd0f5e 0x35e02c89270412 0x14a070c1c300a5) (w 0x70c1d8801f0032 0x99c02940198b0e 0x6a400c87f4828b 0x204a00cc1a50a3e)))) (q (q (q (w 0x22442e341479aaa 0x4dc28387730b26 0x4e40a38019003a 0x1a0c49382091042) (w 0x37743d787910ea2 0x6602c80d70a0e 0x2d9c59a81291099 0x147c46a813d14aa)) (q (w 0x7c05c8c4c803b 0x35e107825100b3 0x1bb400c80cb003a 0x244454c829b0646) (w 0x2b4c00a808100e2 0x762838ddd1232 0xefc2938b0b0011 0x94c28387730b8e))) (q (q (w 0x128209bcddd1232 0x8dc0e381dd01ee 0x377448c8253026e 0x1ec4888a990536) (w 0x7bc06b8ad3002a 0x2cd440f81cf109a 0x206c52a8b6701e6 0x1c4040801d1046)) (q (w 0x18a428f820b002a 0x1a1c569863d0032 0x19943bf87090e56 0xa6c1918ddd1232) (w 0x32200ec9111532 0x4de11980f7923a 0x20040ed88d50196 0x1bb42b8801d101a))))) (q (q (q (q (w 0x2a6414d8ddd1232 0x8fa00ec5071222 0xf406688cf0072 0x12cc4268129001a) (w 0x235409e87dd0f8a 0x54038849f041e 0x2a846ee891915a6 0x69a006c5070dda)) (q (w 0x31343ac81c703b6 0x3400f80b90cfa 0x1bb400c86290196 0x244454c829b0646) (w 0x5403d8081003a 0x1dcc6ee891915a6 0x3040fb400d8a0e 0x7c498881f041e))) (q (q (w 0x2405c80bd0116 0x5400688c1104a 0x2b4c31e80190c52 0xa6c19186650efe) (w 0x2600e89111532 0x32c107808f00b1 0x203c0ed88d51216 0x74004880d1002)) (q (w 0x244454c83230536 0x141c6ee86ed1232 0x3607981ce8013 0x7611a891d0211) (w 0xb4c01ccc4d0ee1 0x7bc07f8c4b0116 0x216c59a81cf109a 0x20452a8b6701e6)))) (q (q (q (w 0x1a0c0a080711b86 0x37743d786871232 0x204400c851f0e12 0x2452b886f104e) (w 0x1d4403f860080b3 0x19946ee877f1232 0x21bc02c804d10ea 0x18a431e8009104e)) (q (w 0x2fd40e340098032 0x24c4199805990ae 0x4f446488730402 0x32c4888c5711aa) (w 0x20454c82d30dda 0x377448c8507049e 0x93c04080d70117 0x2a64065832305a6))) (q (q (w 0x141c376851f1222 0x35e4108ddd1232 0x104079c6b900f1 0x95c19983310cf2) (w 0x76c48880cb04a6 0x35c4068801102e 0x141c6ee86ed1232 0x29c43940d78ae2)) (q (w 0x2e400f410990da 0x76c46a8c4d041e 0xc8c16980810212 0x244454c80cb002a) (w 0x141c3b986ed15a6 0x2aca094cddd1232 0x944458807101b2 0x20941278a03148e)))))))) (q (q (q (q (q (q (q (w 0x208c41588c1022e 0x1dcc33289df0252 0x347440240d98a0e 0x10a420482570766) (w 0x22c45018a4706d6 0x203c40b81db12b6 0x246406c880d1002 0x141c6ee89df0ee6)) (q (w 0x35e31480d70cca 0x36613582d30579 0x1af43b883330191 0x2b341d9844b0cee) (w 0x1ec100889b10b6 0x5040388dc30102 0x127c3e4887f0ae2 0x4a66ee89191022))) (q (q (w 0x21d403f8011164d 0x3640948011809a 0x1a1c48c87510d06 0x295c3848ddd0f5e) (w 0x2406b882710de 0x2600c86290a3e 0x7c01b80cf1ac1 0x83c168800d00a6)) (q (w 0x147c2b8825304ca 0x377448c85070dda 0x6b447487af0d06 0x21840ed88b300de) (w 0x64465e400d9042 0x3443188b105d2 0x1bc07e81db10aa 0x69445981ad10c2)))) (q (q (q (w 0x219441082090006 0x382006c6650efe 0xb0c1298267041e 0x82428f80ff0c0a) (w 0x1a0c6ee89191042 0x218a00cc80b0f5e 0xb5c1398081131e 0x36412982c304ae)) (q (w 0x82407f86051896 0x1a0c6ee89191042 0x10a46d540378f5e 0x291c12b836b183a) (w 0x256c0ed88b11406 0xdc406880f102e 0x1dcc48c800d0032 0x19942838ddd13be))) (q (q (w 0x2443288210412 0x169404c8a2e8013 0x2428f800d9372 0x8cc08985628033) (w 0x130c59387711506 0x25fc6ee87510b86 0x2a0c43840cf8f5e 0x38631e80cf01af)) (q (w 0x25842c88c2d145d 0x51e1288014827b 0x1c40a4c4410849 0xdac10580151036) (w 0x1eec09e81470a5e 0x208c4608825176e 0x37743a88ad301c2 0xc8c1078144802b))))) (q (q (q (q (w 0x2a540ed813d057a 0x200440a880f113e 0x1ebc3418015101a 0x2e9200ac0090032) (w 0x338442140198e5a 0x1ca070c7c7039e 0x1d40708b270a26 0x18a42e1890b010e)) (q (w 0x25fc6ee87511232 0x248c3ee40738f5e 0x71448980ff01c3 0x2edc3e28ce11082) (w 0x18f40628073039e 0x202c039c82115a6 0x2428f80150032 0x665418882802b))) (q (q (w 0x4f638486870281 0xb0404080f50149 0x1a0c0ed813d05b6 0x50600a80190f5e) (w 0xecc22580971319 0x2d9c220885d0846 0x211c3e580d903de 0x1ec03a8141039e)) (q (w 0x4f40388081010e 0x41400a81db0032 0x1ebc34180090a3e 0x21c40748872812f) (w 0x25e00a80970283 0x51616d87910c61 0x112a04bc0970235 0x110440f84230766)))) (q (q (q (w 0x20455980a516ce 0x127c3dd824f00e2 0x25c400882b1052 0x62204bc0150012) (w 0x315c10d821303da 0x1d4443c851303ae 0x1a0c0ed8caf1bba 0x2f4052414b8f5e)) (q (w 0x4f404087af12fe 0x54622088de829f 0x52c16d814f0581 0x52e0ed87af0d06) (w 0x1c40438149108d 0x26a448587cb06d6 0x1d440a58113093e 0x17fc0a241139bba))) (q (q (w 0x141c089887110e6 0x1664021898c828b 0x16344b089d3011e 0x5c6aa82c08087) (w 0x32bc1398043131e 0x76c0eb89a90bce 0x2054407881712b6 0x1d440a2880d1322)) (q (w 0x1ebc4bf86831bba 0x2404b8821002f 0x3fc02d4097802a 0x1a0c0ed82c3028b) (w 0x7d462541498f5e 0x14ac2ab839b06f6 0x16a0a5c1db1352 0x1e0c212414f8c32)))))) (q (q (q (q (q (w 0xb5c01c415380e2 0x9cc09e89190102 0x514160814904d6 0x76c3d786831bba) (w 0x143407680e08073 0x386384868706ee 0x1d44208ce10f89 0x73c0708155810e)) (q (w 0x25c39681050072 0xe6405851f0012 0x178c3e38151029d 0x1d64383814b0a26) (w 0x5241398ca30cfe 0x170c01f8367028a 0x1a0c6ee87510c52 0x20403881db0f5e))) (q (q (w 0xfe03a807b010e 0xa540f8898f0085 0x24c416082c30182 0x349c458839b023a) (w 0xfc42188490a26 0x4f4040808700f6 0x1d4431485c303b6 0x10e3d786831bba)) (q (w 0x4ac1d540e181c2 0x318c00f80b1000e 0x176412588fd049a 0x73c220825b0042) (w 0x1d40aa88410f8a 0x10c0708071010e 0x25c00a80391016 0x48a003c8210012)))) (q (q (q (w 0x11045b3842506d6 0x242c0388087107e 0x1c410800311d2 0x155a00ac8610012) (w 0x265c28982db03e2 0x3140e740398b86 0x20fc01c803f19c2 0x21c651875911d2)) (q (w 0xb0416182731216 0x82441080ff03b6 0x1ebc3418ddd0ea2 0x1c004801510c2) (w 0x3444f801a802b 0xd2006c51f102a 0x3628f800d0e5a 0xb0407c898f18ad))) (q (q (w 0x1d4465781d7113e 0xde43d786831bba 0x23a200dc1db1162 0x242c03884250882) (w 0x142c458880506d6 0x20340ed800d101e 0x1c1048821002a 0x107445240078012)) (q (w 0x147c62b820f10ce 0x31340bf400983b6 0x1cfc06582c30182 0x204004884d01fe) (w 0x1c149813d03b6 0x141c37687090d0e 0x1ebc3418ddd1232 0x122c1cb400981ae))))) (q (q (q (q (w 0x2cd44268c4b05a2 0x2b43d7868303b6 0x41c3ee400d8c3a 0x16ac006886f1542) (w 0x1bb400380090166 0x7345e440098a0e 0x5628f808a801b 0x1c2434381db0251)) (q (w 0x34107801510de 0x26003851f0012 0x94a006c0f30cf1 0x244469082d7026e) (w 0x203440881db002b 0x1bb400382930012 0x15c46ee89190a0e 0xe6c07d40099042))) (q (q (w 0x82c07d81888073 0x349c1cd821b0a92 0x76c4588ddd0ea2 0xfc03d800c807f) (w 0xb5c129890b0466 0x141c37689111a42 0x360ed8ddd1232 0x76c49386290022)) (q (w 0x37743a889190526 0x4242de88708023 0x244469082db0646 0x1dcc376801110de) (w 0x2fc2f540118a0e 0x23c4c782730586 0x349c2a482531216 0x2044407895b03b6)))) (q (q (q (w 0x24641498011101a 0x25fc3418ddd0ea2 0x331c4e940118f5e 0x1a14128836b0852) (w 0x37743a88c0714de 0x1a4c458403f80e2 0x291c0a384290766 0x16f441581171406)) (q (w 0x1c4559803f1052 0x2094488824f0646 0x208c40088271182 0x1dcc4e880090022) (w 0x1c2838ddd15a6 0x465108ddc8013 0x210403b8b6700b1 0x74c46480710666))) (q (q (w 0x1dc4105868703b2 0xa4c3848c570022 0xfe439880d000e 0x10745918c890fb9) (w 0xfe28f803f041e 0x1c01f85a50165 0x1660a0803f8012 0x2d542fe84450cd9)) (q (w 0x16942b289db147a 0xb6c02c80231372 0x72c28f803f10e2 0x14a01fc009000e) (w 0x10740a48267192a 0x1bb428f84c3041e 0x3da02cc03f0a0e 0x1dc416b80778666))))))) (q (q (q (q (q (q (w 0x377448c81db164e 0x23e204bc5710032 0x16404b40b181ea 0x16601f80070526) (w 0x83c16c841d042d 0xfc28f84c3164e 0x16602c811b00b2 0x1644dc820f0985)) (q (w 0xfe004851f007e 0x208202cc6bf0191 0x74c0f6403f807e 0x95c1bb82130436) (w 0x25e6ee89190022 0x328c11c8b0b00b5 0xccc3ee81c701be 0xb6416b87f70646))) (q (q (w 0xdac59384c90ee2 0x21043e28441084a 0x25c038808700ea 0x21cc384872b0526) (w 0x20340048007002e 0x2b202dc03f10da 0x110406b80ad8742 0x21c03a88410f8a)) (q (w 0x16c149809700e2 0x24003880d10da 0x8cc1ac405b807e 0x1d6c0a5851300f2) (w 0x19dc33f86bd0e0e 0x170c0588081010e 0x202c020862903b6 0x1bb4261890b0083)))) (q (q (q (w 0x1a0c6ee87510a0e 0xfc00b805b0f5e 0x10406740178012 0x141c37684c31216) (w 0x1ebc3418ddd0ea2 0x2402d80170c7a 0x2f40ee4017807e 0x95c1bb821b0426)) (q (w 0x25fc6ee89190022 0x51c45840418f5e 0x10941d9836b0afa 0x2acc51a84410846) (w 0x2b4c149804100e2 0x20044118ddd13a2 0xfc00b88251182 0x2152004c0070012))) (q (q (w 0x20fc1d98b6719c6 0x61c04387370b1e 0x242c384820f00e2 0x82428f88610986) (w 0x3554017879c802f 0x2464341841d006a 0x130c6ee87af041e 0x208428f8017101a)) (q (w 0x218a00bc0090ae2 0x21c41f8441023e 0x23a4430890b00e2 0xd2017cddd0ea2) (w 0x20141b588151b4a 0x142c458801b00e2 0x203c4ad81db1216 0x5c104802f101a))))) (q (q (q (q (w 0x8b200dc0091042 0x43c02982b101d6 0x8c0cc89b317f6 0x2400381cd0036) (w 0x5c01b80088037 0x280c20b8804805f 0x256c40b850b148e 0x1dcc432802f101e)) (q (w 0x6c6ee89d10a0e 0x218448580710412 0xbe0048821002e 0xde440a80b10cf9) (w 0x86c6038549038e 0x94c693807f1162 0x16f40ed81390286 0x1a0c017802310c2))) (q (q (w 0x37743d789190ea2 0x824410801b002e 0x1e00382930012 0x253c17540099bf2) (w 0xcd40b78358802f 0x213461280e70fee 0x109442b836b002e 0x1d43e284411472)) (q (w 0x170c2b8800900e2 0x4bc315884110e6 0x5144934009800e 0x211a00bc9311662) (w 0x21243ea80a50966 0x3b407a884d002e 0x4f4498800f01fe 0x1c097862b0012)))) (q (q (q (w 0x1262004c80b0a3e 0x24410401781aa 0x32c198801c8013 0x21bc48881010116) (w 0x141c376857110e6 0xf1c5248ce68037 0xbe2578b350956 0x5fc651833300b1)) (q (w 0x24642b8802f0032 0x1c449880f51bba 0x1a1c39f884d031e 0x660ed812f0e12) (w 0x36e4017c0cb1899 0x646e180d9006b 0x3d403d801b03b6 0x147c498800f031e))) (q (q (w 0x1c243438007025e 0x377448c85070dda 0x6600487af0d06 0x3646dc80cb00ed) (w 0x203440b881103b6 0x141c37685710032 0x1ebc3418ddd1232 0x42004c8210012)) (q (w 0x269c578842500e2 0xfcc67a849106d2 0x28c32d865709a6 0x16940868905041e) (w 0x313200cc51f1372 0x36e406582d30572 0xde437801b9a42 0x91c0bf80d9005d)))))) (q (q (q (q (q (w 0x1bb4007803703b6 0x1a0c6ee89190a0e 0x3fc42680f50f5e 0x4bc00480191262) (w 0x8cc03c400f800e 0x328c35f82531b72 0x1ec0078c2f1b86 0x1bb448c80f5031e)) (q (w 0x141c6ee89310d0e 0x4bc31580190e12 0x202c0048571000e 0x151c07d40099042) (w 0x14aa007cd271162 0x1d4402689a90072 0x22c200cc1db1bba 0x210c017cd270072))) (q (q (w 0x21840218112806f 0x36400640398012 0x21840ed80390032 0x18ac498818f00f6) (w 0x1c243438007025e 0x202c00487af0d06 0x33c0568072801b 0xbc31e87c70882)) (q (w 0xbe0ed8ddd0ea2 0x3a01bc1db006d 0x36400a400f83b6 0xdc0178019001e) (w 0x1c403d886103b6 0x24c4140862b031e 0x24bc28386ed025e 0x1d3c56986db0d42)))) (q (q (q (w 0x7d4027400f8f5e 0x25fc0478a83164e 0x84c3d7874f1a4e 0x1b6c0ed80d918ae) (w 0x2b4c497825715a6 0x2034407895b03b6 0x1c006863d001e 0x2112004c8210012)) (q (w 0x3d442680f10036 0x1c4498873f01ca 0x141c37680870102 0x36569892f0d42) (w 0x24bc28386ed0069 0x5346a3400f95a6 0xb0414a800e8033 0x1b6c04080b10586))) (q (q (w 0x1de41c6400f95a6 0x1c4a00dc5070ee6 0x1ec4c6826b05a6 0xbe0e9818b0102) (w 0x165c01780c30935 0x1cac00782510036 0x216a007c18b0e12 0x2ce402e801b8e9a)) (q (w 0x64426800f04b2 0x340c580710a42 0x69c0e3400f8012 0xa43f740358eb2) (w 0x2e4098883d003e 0x16f401a8ca30942 0x244406582d30646 0x21140f48d211506))))) (q (q (q (q (w 0x141c3b986ed010e 0x62c0978ad30d42 0x21645fa8034803f 0x32c59c805d05a6) (w 0x26d46908a831222 0x7c00c800f10ea 0x14840048523001a 0x1dcc376808100e2)) (q (w 0x263c129400f8a0e 0x7e16080d905ae 0xbc22082370719 0x94454187710f96) (w 0x24bc03a8081003e 0x14840428ad30db6 0x3f442e401f8316 0x33bc03781bf0832))) (q (q (w 0x335c0e882db1346 0x4ec09880b10e26 0x4bc0c5801f0182 0x21456986db00ea) (w 0x1cfc164401f8a42 0xa656986a11262 0x292a00fc071003e 0x7c4da402f810e)) (q (w 0x1bb40078085005e 0x3e29080090a0e 0x6600c81970a01 0x93a00fc8c904ad) (w 0x3e410880b001e 0x56201bcd9700a9 0x1a5c60687ef00de 0x82c0cf883d0dda)))) (q (q (q (w 0x3c40580091772 0x17442fe866c8073 0x12a01fc5a513b6 0x343c4f4803f0046) (w 0xe4043852d108e 0x1694062880b0012 0x2645574039801e 0x186c55a83a706d2)) (q (w 0x2a7c0248bd504be 0x169401c8085136e 0xe6004800f018a 0x2b4c1bb892f003d) (w 0x2132020c80b007f 0xbc020404389ce 0x2a441e40499016 0xd43ea84a11646))) (q (q (w 0x62c16b82d905a6 0x2a6448887730d42 0x148c2838ad3001a 0x1046e180870c52) (w 0x2400780390092 0x2a457940399016 0x1060a68b35012a 0xd465184590cc1)) (q (w 0xb5c169872b0ee6 0x2a6448887090a0e 0xd42f2885a806b 0x19c0218071006e) (w 0x148c3148041109a 0xe44058009001e 0x9644d18a98806f 0x6ec01f80710792))))))))) (q (q (q (q (q (q (q (w 0xe44058009001e 0x202c0218041806e 0xd654180348087 0x24291804304b2) (w 0x10442680371016 0x21740b281348087 0x2b4c49886f70e2e 0x213407f80430066)) (q (w 0x202c01c80370082 0x3e4108009001e 0xad41078b570bcd 0x1644320801104ae) (w 0x24bc0808a991222 0x20443d7897f15a6 0x3c291803f102e 0x2f6c3d840338012))) (q (q (w 0x1f4201bcb23096e 0x1f4201cc4b31912 0xde2ac8c89006e 0x1cac01b8adb1011) (w 0xe400f88070e12 0x24569892f0066 0x3a440a401f807e 0xfc40b801f0067)) (q (w 0x40200fcc51001e 0x21c6e188491a66 0x3c0048523007e 0xbc01f4037803e) (w 0x3c00480370ea6 0x402017c01f0a42 0x2429188110c12 0xbc0078817003e)))) (q (q (q (w 0xdc3a98032806f 0x205c00f85210012 0x95a00fc02f001e 0x144422685eb0576) (w 0x3fc4268019149a 0xddc497897f01ca 0x219a017cad30f5e 0x2400f814d0792)) (q (w 0xd400d403380e2 0x62c5b38033109a 0x1c4291800d025e 0x36004801f005e) (w 0x64426803510c9 0x148c017800d0a42 0x1f92006c009003e 0x2e7439a88a50bfe))) (q (q (w 0x120c28089a70a22 0x293457a81eb089a 0x2134486838b11a2 0xddc07280ed01fe) (w 0x24007801f001a 0x6e26480e28033 0x2c2c24c845510be 0x2d9c019836b109a)) (q (w 0x1cac097818b02a6 0x7c00687090052 0x1ec0388009001e 0x6600c80750102) (w 0x1f2c005844118dd 0x2dc40ff8026805f 0x2e400d40278832 0x6e01e84bf005e))))) (q (q (q (q (w 0x6c09982730149 0x1c456980290db6 0xddc03a808100f6 0x1484013884d01fe) (w 0x2d4290875310d6 0x1484013800f001a 0x202c004801f0032 0x1dcc05340099042)) (q (w 0x362838a991222 0x82007c0230b79 0x20c00440198f06 0x11642b38b0a8013) (w 0x7440ec80e304e6 0x1d940088257008a 0x1a1c07f883f18a2 0x2b4c49787090e56))) (q (q (w 0x6e10487af12fe 0x82407f874d10a9 0x12fc00d8820803f 0x2200dc0090352) (w 0x6e410801b003e 0x208407f8c51120d 0x1c09780090412 0x2dfa00dc0830036)) (q (w 0x2da00fc03b02ea 0x22cc59283690906 0x20c29089588043 0x841c1843f18de) (w 0x6c00f83d1078a 0x6e00488b311d2 0xec00d8083000d 0x17a003c0091166)))) (q (q (q (w 0x1984410401b8122 0x1c24395885508aa 0x20c00380090412 0xf1458f8020800f) (w 0x1e003880a8013 0x36435800d10c5 0x1a010c373002d 0x157c56a40078112)) (q (w 0x8e12087fb172e 0x37ba013c11115a5 0x10543a3836d0a2e 0xa65fa8de1027e) (w 0x73c1b185611439 0x146c05780251356 0xbe28d8200804b 0x1f12019c0830b39))) (q (q (w 0x4444e0815500ca 0x2b4c350800706ee 0xde3b18c4a806b 0xce04481ad0065) (w 0x2b4c0e281111081 0x1c0134039800e 0xfe2598032804f 0xfc577802f0045)) (q (w 0x146c0418a85022a 0x31c0184023800e 0x146c23688cb1146 0x1c0118167000e) (w 0x181462884c6805f 0x3fc40540419016 0xbc01f884d0082 0x24c2c540138026)))))) (q (q (q (q (q (w 0x2c8c25b83fb0f32 0x2ac0058a650066 0x1c00983d1007a 0xb4c00a40138106) (w 0x249a00ac9190dda 0x3fc01c40138026 0x4a01ec84d005f 0x9c43040138106)) (q (w 0x107409687fa8083 0x184c01f80250482 0x1c542851b06ea 0x11346848820804b) (w 0x234038836b0bf6 0xfec20e8a49083e 0x2ce4673836907ea 0x184c01f884d004a))) (q (q (w 0x4c405851b06ea 0x3fc0134013800e 0x10e426882110c2 0x377454c81db0029) (w 0x200440688110a0e 0x15c4009803f0086 0x1b2009c083124e 0xfc01e4015800e)) (q (w 0xf64108013002a 0xcc01f8c611645 0x249c4058013007a 0x1c01640138106) (w 0x1b4c319402d8066 0x16940cc865a807b 0x22cc01681248087 0xf2022c0070026)))) (q (q (q (w 0xb6c02286051122 0x21a4104882101fe 0x1bc0218865005a 0xb640580131166) (w 0x5e393874f002d 0x95c0e884fb0055 0x146c59c8ddd1232 0x313c5b5402b800e)) (q (w 0x226c4fd83690766 0x2ce40158071030e 0x21543328943004a 0x4c01688e90046) (w 0x59c00a80070a36 0x5600980070006 0x95c3628683002d 0x82441f8c5106e6))) (q (q (w 0x2ac048815e802f 0x22cc01d83d116ce 0x8e00988e9000e 0x138c272854706c1) (w 0x7407786470b8e 0x312c16b82d306a6 0x1a0c03d8187041e 0x130c39b89350ee6)) (q (w 0x199428387af1216 0x5c0118855182e 0xb44358571000e 0x1814410820901fe) (w 0x18a4009801510c2 0x2c8c6308118802f 0xc019801710ca 0x2184410820901fe))))) (q (q (q (q (w 0xda00bc013002a 0x543028017126e 0x202c00982091042 0x13c45bb40138106) (w 0x3c3088b2305f2 0x2c8a00ac033000e 0xcc00386110136 0x1ad40b040178ab2)) (q (w 0x25e200ec03b000e 0x1c0198b43096e 0x3fc068884c8047 0x404432402581ca) (w 0x54015c8ad10d6 0x2ffc3b8402d8a46 0xb400b803790d6 0x540068864802f))) (q (q (w 0x2c8a006c5230c52 0x20fc01d80330176 0x94426800d038a 0x1c00b803b003a) (w 0xcc25b80cc801b 0x1c02880250072 0xcd46dc40158a3a 0x141c01386ed10de)) (q (w 0x5401f884d01fe 0x940204015801a 0x3400380150076 0x213402b802e802b) (w 0x45400a8023007e 0x4c003800d0a3a 0x6fc0348998801b 0x1c2ac807d05f6)))) (q (q (q (w 0x13d452d40158066 0x34410401780de 0x28464388a6801b 0x184417c81cf16da) (w 0xac0038033001e 0x73a007c5230026 0x1f430880c505f2 0x7601980070ab2)) (q (w 0x14b2011c00f006e 0xddc03880750032 0x213407f8023002a 0x3c2ac801d007e) (w 0x12cc002400f8026 0xcc003893f013a 0x76c0318026800b 0x1dcc48c80810212))) (q (q (w 0x377412782d705a6 0x219454c89110a0e 0x3c314851d000a 0xd2002c013001a) (w 0xfc42680ff096a 0x3c28e80af000a 0x208400380130066 0x164108a231016)) (q (w 0x12006c9e70c3d 0x14745a040058106 0x5c0378bad024e 0x3e0018033000e) (w 0x274018815f01b5 0xb4c0608712802f 0x7640e98b0501c6 0x4412b82130436))))))) (q (q (q (q (q (w 0x3fc41f8c510eca 0x1c243438ddd1232 0xf1459140198412 0x280c1ce8019003e) (w 0x148c00a88651752 0x18a40b688e90066 0x3c43585070ee6 0x208400988631166)) (q (w 0x48200cc4bf000a 0xd4c2fa80570bfa 0x846258267107e 0x21843028769022a) (w 0x3fc00180190a3a 0x1a0c43585070f3e 0x3c3d7874f0e4e 0x208400980071166))) (q (q (w 0xdb200cc0050412 0x115c2158a1b0436 0x20fc61d86c70622 0x19944a1886b10c6) (w 0x377448487af0e4e 0x215410487090d0e 0xc8c321401d90ca 0x83c21a805309c6)) (q (w 0x95a010c5791bde 0x1d1c0e880b91946 0x144428b853b14fa 0x377448c80070042) (w 0x6c07380170a46 0x150c1ce801d080e 0x21944568ba91406 0x27c0018033002a)))) (q (q (q (w 0x21ac283877311d2 0x3c33289df10c6 0x208400980071166 0x3e002801910aa) (w 0xb5c53e80b90205 0x1fc6258267052a 0x147443086050ed2 0x1a0c48c8019001e)) (q (w 0xc07f87af1bba 0x824410801310c6 0xe4058007000a 0x121c1ee80911915) (w 0x3494030806b0016 0x1bc27a810b01a6 0x22cc01d88e90026 0x37ba007c007000a))) (q (q (w 0xd540ce8aab10a6 0x1c43288ad1406 0x1bb433289df10c6 0x21ac00985070ee6) (w 0x2084001886905b6 0x11c3dc8a1a802b 0x1d9406080e30776 0x2200bcddd1212)) (q (w 0x5c41f801f0882 0x74c0ed8605002a 0x4cc62581d103b2 0x218c25f800f05b6) (w 0x21a4459816d11d2 0x1ebc34180ff0006 0x208400987090d0e 0x30ea004c0050412))))) (q (q (q (w 0x4421483b31722 0x8dc10985c90af6 0x1bb41aa829701ba 0x32007c5070ee6) (w 0x6644a881cf175a 0x18140078865018a 0xb6c0998c4b03a6 0x23a4431863d00de)) (q (w 0x21a400388b302da 0x1a0c33289df0006 0x82441080130f5e 0xa2006c009000a) (w 0x30ec3af831108ae 0x824003883f18a2 0x19944ef894310c6 0x377448487af0e4e))) (q (q (w 0x215400987090d0e 0x40054007800a 0xcc02989451702 0x419183548003) (w 0x1c00d844101ce 0x74c0ed8605002a 0x4cc625826703b2 0x24006886b05b6)) (q (w 0x141c3d786ed0d06 0x4c47488b3034a 0xc43482091042 0x224041880b000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1007 82),(R u98 Z1949 98),Z2968⟩,⟨⟨(R u23 Z317 23),Z4166,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1267,(R u34 Z2134 34),Z3328⟩,⟨Z532,Z1452,(R Z2379 u112 112),Z3641⟩,⟨Z723,Z1777,Z2736,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4041 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,(R Z2006 u111 111),(R Z3013 u114 114)⟩,⟨Z380,(R u82 Z1316 82),(R u108 Z2198 108),Z3467⟩,⟨Z565,(R Z1498 u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3697⟩,⟨(R u95 Z767 95),(R u108 (R u98 Z1827 98) 108),(R Z2778 u50 50),Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2047,Z3195⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),Z2281,Z3536⟩,⟨Z634,Z1536,(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1875 u33 33),(R Z2805 u114 114),Z3908⟩⟩,⟨⟨⟨Z275,(R (R Z4135 u48 48) u112 112),Z275,Z275⟩,(R (R Z1230 u87 87) u96 96),Z2091,(R u63 Z3235 63)⟩,⟨Z498,(R u32 Z1406 32),Z2329,Z3593⟩,⟨Z664,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z3805⟩,⟨Z951,(R Z1904 u97 97),Z2922,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3971,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),Z1959,Z2978⟩,⟨Z322,Z1280,(R u98 Z2152 98),Z3339⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),(R u63 Z2398 63),Z3661⟩,⟨Z729,Z1781,(R Z2749 u119 119),Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1070 u81 81) u87 87),Z2011,Z3071⟩,⟨Z398,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨(R u108 Z606 108),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),Z2783,Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4113,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),(R Z2059 u112 112),(R Z3200 u61 61)⟩,⟨(R u65 Z440 65),(R u95 Z1379 95),(R Z2299 u61 61),Z3542⟩,⟨Z645,(R Z1548 u96 96),Z2654,Z3774⟩,⟨(R u82 Z906 82),Z1882,(R (R Z2883 u24 24) u55 55),Z3914⟩⟩,⟨⟨⟨Z287,(R (R Z4139 u48 48) u112 112),Z287,Z287⟩,Z1236,Z2097,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z515,(R u32 Z1413 32),(R Z2351 u48 48),Z3602⟩,⟨Z669,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3810⟩,⟨(R (R Z964 u81 81) u87 87),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3977,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z1025 23),(R Z1982 u55 55),Z2992⟩,⟨Z333,(R Z1286 u81 81),(R u98 Z2160 98),Z3427⟩,⟨Z547,(R u95 Z1474 95),Z2488,Z3680⟩,⟨(R Z749 u31 31),Z1792,Z2753,Z3858⟩⟩,⟨⟨⟨Z172,(R (R Z4056 u48 48) u112 112),Z172,Z172⟩,Z1076,Z2027,(R (R Z3094 u44 44) u59 59)⟩,⟨Z402,(R u82 Z1334 82),(R u108 Z2258 108),Z3496⟩,⟨Z619,(R u32 Z1513 32),Z2623,Z3735⟩,⟨(R u32 Z789 32),(R u98 Z1841 98),Z2793,Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1141 23),Z2067,Z3222⟩,⟨(R u65 Z447 65),Z1394,Z2309,Z3560⟩,⟨Z651,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2665,Z3789⟩,⟨Z917,Z1892,Z2901,Z3919⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,Z1248,Z2106,Z3317⟩,⟨Z520,Z1428,Z2363,Z3616⟩,⟨Z702,Z1754,Z2700,Z3823⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z2958,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z1038 23),Z1988,Z2998⟩,⟨(R Z347 u87 87),(R u18 Z1297 18),(R (R Z2191 u44 44) u59 59),Z3462⟩,⟨Z556,Z1479,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u95 Z758 95),Z1799,Z2762,Z3864⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,(R u18 Z1095 18),Z2040,(R u108 Z3117 108)⟩,⟨Z406,Z1349,(R (R u108 Z2270 108) u112 112),Z3512⟩,⟨Z630,Z1532,(R (R Z2641 u119 119) u123 123),Z3742⟩,⟨Z804,Z1867,(R Z2800 u114 114),Z3897⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2080,(R (R Z3226 u125 125) u128 128)⟩,⟨Z455,(R u32 Z1400 32),(R Z2324 u111 111),Z3577⟩,⟨Z657,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2678,Z3799⟩,⟨(R u23 Z934 23),(R Z1899 u97 97),(R (R Z2909 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4161,(R u23 Z310 23),(R u23 Z310 23)⟩,(R Z1259 u17 17),(R Z2115 u97 97),Z3323⟩,⟨Z528,Z1440,Z2375,Z3620⟩,⟨Z719,Z1766,(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R Z2963 u125 125),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3965,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1008 82),(R u98 Z1950 98),Z2969⟩,⟨⟨Z318,Z4167,Z318,Z318⟩,Z1268,(R u108 (R u98 Z2145 98) 108),Z3333⟩,⟨Z534,Z1453,(R Z2381 u112 112),Z3642⟩,⟨Z724,Z1778,Z2745,Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114)⟩,⟨Z385,(R u82 Z1319 82),(R u108 Z2200 108),Z3469⟩,⟨Z593,Z1500,Z2594,Z3704⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),(R Z2779 u50 50),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2053,Z3196⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),Z2283,Z3538⟩,⟨Z637,Z1545,Z2647,Z3765⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1877 u33 33),Z2859,(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z276,(R (R Z4136 u48 48) u112 112),Z276,Z276⟩,(R (R Z1232 u87 87) u96 96),Z2093,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z509 u66 66),(R u32 Z1407 32),Z2335,Z3594⟩,⟨Z665,(R u98 Z1735 98),Z2690,Z3806⟩,⟨Z952,Z1905,Z2932,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3972 u48 48) u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1012 82),Z1967,(R Z2989 u50 50)⟩,⟨Z328,(R Z1282 u81 81),(R u108 (R u98 Z2154 98) 108),Z3341⟩,⟨Z543,(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3665⟩,⟨Z735,Z1789,(R (R Z2750 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1071 u81 81) u87 87),Z2014,Z3086⟩,⟨Z399,(R u82 Z1329 82),(R u108 Z2252 108),Z3491⟩,⟨(R u108 Z609 108),(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨Z782,(R u98 Z1838 98),Z2787,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4114,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),(R Z2063 u112 112),(R Z3201 u61 61)⟩,⟨(R u65 Z441 65),Z1381,(R Z2300 u61 61),Z3543⟩,⟨Z646,(R u127 (R u95 Z1592 95) 127),Z2655,Z3784⟩,⟨(R u82 Z907 82),Z1886,(R (R Z2884 u24 24) u55 55),Z3916⟩⟩,⟨⟨⟨Z288,(R (R Z4140 u48 48) u112 112),Z288,Z288⟩,Z1239,Z2100,(R u63 Z3269 63)⟩,⟨Z516,Z1414,(R Z2355 u48 48),Z3613⟩,⟨Z670,Z1746,(R Z2696 u114 114),Z3813⟩,⟨(R (R Z965 u81 81) u87 87),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1027 23),(R Z1983 u55 55),Z2994⟩,⟨Z335,Z1288,(R u98 Z2161 98),Z3445⟩,⟨Z548,(R u95 Z1475 95),Z2499,Z3682⟩,⟨(R Z750 u31 31),(R Z1794 u97 97),Z2755,Z3860⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u18 Z1081 18),Z2030,(R (R Z3096 u44 44) u59 59)⟩,⟨Z403,Z1341,(R u108 Z2259 108),Z3498⟩,⟨Z621,(R u32 Z1515 32),Z2624,Z3737⟩,⟨(R u32 Z791 32),Z1852,Z2794,Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2070,Z3223⟩,⟨(R u65 Z449 65),(R u32 Z1395 32),Z2311,Z3572⟩,⟨Z652,(R u32 Z1618 32),(R Z2670 u50 50),Z3792⟩,⟨(R u23 Z922 23),Z1893,Z2904,Z3923⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4157,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1251,Z2109,Z3318⟩,⟨Z522,Z1429,Z2364,Z3617⟩,⟨Z705,Z1763,Z2710,Z3826⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4038,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1039 23),Z1991,Z3003⟩,⟨(R Z349 u87 87),(R u18 Z1299 18),(R (R Z2193 u44 44) u59 59),Z3463⟩,⟨Z557,Z1481,Z2525,Z3688⟩,⟨Z761,(R u34 Z1802 34),Z2767,Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4064,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),Z2041,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1355,(R (R u108 Z2271 108) u112 112),Z3517⟩,⟨Z631,Z1533,(R (R Z2642 u119 119) u123 123),Z3745⟩,⟨Z805,Z1868,(R Z2801 u114 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨Z486,(R u32 Z1401 32),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨Z659,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2679,Z3800⟩,⟨(R u23 Z935 23),(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4162,(R u23 Z314 23),(R u23 Z314 23)⟩,(R Z1260 u17 17),Z2117,Z3324⟩,⟨Z529,(R Z1441 u96 96),(R Z2376 u112 112),Z3632⟩,⟨Z720,(R Z1768 u33 33),(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3969,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1955,Z2971⟩,⟨(R u23 Z319 23),Z1271,(R u98 Z2148 98),Z3335⟩,⟨Z539,Z1455,(R u63 Z2394 63),Z3644⟩,⟨Z725,Z1779,(R (R Z2747 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,(R (R Z2009 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨Z392,(R u82 Z1322 82),(R u108 Z2205 108),Z3471⟩,⟨(R u108 Z595 108),(R u32 Z1501 32),Z2598,Z3718⟩,⟨Z777,(R u98 Z1829 98),Z2781,Z3876⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2056,(R Z3198 u61 61)⟩,⟨(R u1 Z426 1),(R u95 Z1368 95),Z2294,Z3539⟩,⟨Z638,Z1546,Z2652,Z3771⟩,⟨(R u18 Z890 18),Z1880,(R Z2880 u55 55),Z3912⟩⟩,⟨⟨⟨Z277,(R (R Z4137 u48 48) u112 112),Z277,Z277⟩,(R (R Z1233 u87 87) u96 96),Z2094,(R u63 Z3265 63)⟩,⟨Z512,(R u32 Z1411 32),Z2337,Z3595⟩,⟨Z667,(R u98 Z1736 98),Z2691,Z3808⟩,⟨Z953,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z1021,Z1971,(R Z2990 u50 50)⟩,⟨Z330,(R Z1283 u81 81),(R u108 (R u98 Z2157 98) 108),Z3384⟩,⟨Z545,(R (R Z1471 u31 31) u61 61),(R u63 Z2401 63),Z3668⟩,⟨(R Z747 u31 31),Z1790,(R Z2751 u125 125),Z3849⟩⟩,⟨⟨⟨Z139,Z4053,Z139,Z139⟩,(R (R Z1072 u81 81) u87 87),Z2017,(R (R Z3092 u44 44) u59 59)⟩,⟨Z400,(R u82 Z1331 82),(R u108 Z2253 108),Z3493⟩,⟨Z612,Z1509,(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨(R u32 Z783 32),(R u108 (R u98 Z1839 98) 108),Z2788,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4115 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),Z2064,Z3220⟩,⟨(R u65 Z443 65),(R u95 Z1384 95),(R Z2302 u61 61),Z3553⟩,⟨Z648,(R u127 (R u95 Z1595 95) 127),Z2656,Z3786⟩,⟨(R u82 Z910 82),Z1887,Z2897,Z3917⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,Z1242,Z2102,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z518,Z1423,Z2361,Z3614⟩,⟨Z671,Z1751,(R Z2697 u114 114),Z3816⟩,⟨(R (R Z966 u81 81) u87 87),(R u34 Z1917 34),Z2946,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R Z1984 u55 55),Z2995⟩,⟨Z341,(R u18 Z1290 18),Z2170,Z3452⟩,⟨Z551,(R u95 Z1476 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3683⟩,⟨(R u95 Z753 95),(R Z1795 u97 97),Z2756,Z3861⟩⟩,⟨⟨⟨Z175,Z4060,Z175,Z175⟩,(R u18 Z1083 18),(R Z2033 u48 48),(R u108 Z3111 108)⟩,⟨Z404,Z1343,(R u108 Z2265 108),Z3500⟩,⟨Z622,(R u32 Z1516 32),Z2630,Z3738⟩,⟨(R u32 Z794 32),Z1860,Z2795,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4124 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),Z1398,Z2320,Z3574⟩,⟨Z653,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z2671 u50 50),Z3793⟩,⟨(R u23 Z924 23),Z1894,(R (R Z2906 u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4158,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1254,(R Z2112 u97 97),Z3319⟩,⟨Z524,Z1430,Z2365,Z3618⟩,⟨Z707,Z1764,Z2719,Z3827⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),(R (R Z3952 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,Z1997,Z3004⟩,⟨(R Z352 u87 87),(R u18 Z1303 18),(R (R Z2195 u44 44) u59 59),Z3464⟩,⟨Z558,(R u95 Z1484 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3691⟩,⟨(R u95 Z762 95),(R u34 Z1811 34),Z2768,Z3868⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,(R u82 Z1107 82),Z2043,Z3177⟩,⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),(R (R u108 Z2275 108) u112 112),Z3521⟩,⟨Z632,Z1534,(R Z2644 u123 123),Z3747⟩,⟨Z808,Z1872,(R Z2802 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,(R Z2086 u33 33),(R Z3228 u125 125)⟩,⟨Z492,Z1403,(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨Z660,(R u34 Z1719 34),Z2680,Z3801⟩,⟨(R u23 Z936 23),(R Z1901 u97 97),(R Z2911 u128 128),Z3934⟩⟩,⟨⟨⟨Z315,Z4163,Z315,Z315⟩,Z1264,(R u34 Z2122 34),Z3325⟩,⟨Z530,(R Z1442 u96 96),(R Z2377 u112 112),Z3635⟩,⟨Z721,(R Z1769 u33 33),(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z2965,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1958,Z2977⟩,⟨(R u23 Z320 23),Z1277,(R u98 Z2151 98),Z3337⟩,⟨Z541,Z1464,(R u63 Z2396 63),Z3651⟩,⟨Z726,Z1780,(R (R Z2748 u119 119) u125 125),Z3845⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨Z395,(R u82 Z1323 82),Z2211,Z3488⟩,⟨(R u108 Z600 108),(R u32 Z1502 32),Z2604,Z3719⟩,⟨Z779,(R u108 (R u98 Z1836 98) 108),Z2782,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R Z2058 u112 112),(R Z3199 u61 61)⟩,⟨(R u65 Z437 65),(R u95 Z1372 95),(R Z2297 u61 61),Z3540⟩,⟨Z643,(R Z1547 u96 96),Z2653,Z3773⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1881,(R (R Z2881 u24 24) u55 55),Z3913⟩⟩,⟨⟨⟨Z282,(R (R Z4138 u48 48) u112 112),Z282,Z282⟩,Z1235,Z2096,(R u63 Z3266 63)⟩,⟨Z513,(R u32 Z1412 32),Z2339,Z3596⟩,⟨Z668,(R u98 Z1739 98),Z2692,Z3809⟩,⟨Z963,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3976,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R Z1979 u55 55),(R Z2991 u50 50)⟩,⟨Z331,(R Z1285 u81 81),(R u108 (R u98 Z2158 98) 108),Z3424⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),(R u63 Z2402 63),Z3670⟩,⟨(R Z748 u31 31),Z1791,(R (R Z2752 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,(R (R Z1075 u81 81) u87 87),Z2021,(R Z3093 u59 59)⟩,⟨Z401,(R u82 Z1332 82),(R u108 Z2257 108),Z3495⟩,⟨Z618,Z1510,(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨(R u32 Z785 32),(R u108 (R u98 Z1840 98) 108),Z2789,Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,Z2065,Z3221⟩,⟨(R u65 Z446 65),(R Z1391 u123 123),Z2307,Z3559⟩,⟨Z650,(R u127 (R u95 Z1598 95) 127),Z2664,Z3787⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1888,Z2898,Z3918⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4154,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,Z2103,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z519,Z1424,Z2362,Z3615⟩,⟨Z695,Z1752,(R Z2699 u114 114),Z3817⟩,⟨Z970,(R u34 Z1922 34),Z2947,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1037 23),Z1985,Z2997⟩,⟨Z344,(R u18 Z1293 18),Z2185,Z3460⟩,⟨Z554,Z1478,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3684⟩,⟨(R u95 Z756 95),(R Z1796 u97 97),Z2757,Z3863⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,(R u18 Z1094 18),(R Z2037 u48 48),(R u108 Z3113 108)⟩,⟨Z405,Z1344,(R u108 Z2269 108),Z3505⟩,⟨Z628,Z1525,Z2636,Z3739⟩,⟨(R Z799 u48 48),Z1866,Z2799,Z3896⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z452 65),(R u32 Z1399 32),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨Z654,(R u32 (R Z1629 u31 31) 32),(R Z2673 u50 50),Z3794⟩,⟨Z926,Z1898,(R (R Z2907 u119 119) u128 128),Z3929⟩⟩,⟨⟨⟨Z309,Z4160,Z309,Z309⟩,(R Z1256 u17 17),(R Z2114 u97 97),Z3321⟩,⟨Z525,Z1436,Z2374,Z3619⟩,⟨Z718,Z1765,(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R Z995 u24 24),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1048 u17 17),(R (R Z2005 u111 111) u119 119),Z3010⟩,⟨Z353,(R u18 Z1306 18),(R Z2196 u59 59),Z3465⟩,⟨Z562,(R u95 Z1487 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3696⟩,⟨(R u95 Z764 95),(R u98 Z1826 98),(R Z2776 u50 50),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4105 u48 48) u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2044,Z3194⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),Z2276,Z3524⟩,⟨Z633,Z1535,(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨Z814,(R Z1874 u33 33),(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨Z244,Z4132,Z244,Z244⟩,(R (R Z1229 u87 87) u96 96),(R Z2088 u33 33),(R Z3229 u128 128)⟩,⟨Z497,Z1404,(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨Z663,(R u34 Z1720 34),Z2681,Z3803⟩,⟨(R Z941 u17 17),(R Z1903 u97 97),Z2912,Z3935⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4164,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1265,(R u34 Z2125 34),Z3327⟩,⟨Z531,Z1447,(R Z2378 u112 112),Z3639⟩,⟨Z722,(R Z1770 u33 33),Z2732,Z3835⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2966,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
