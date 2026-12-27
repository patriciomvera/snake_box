import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136354877866086) (lf 90119) (lf 90119)) (lf 96768768655502) (lf 66526963769417) (lf 3219847)) (node (lf 113811198697611) (lf 66524279136281) (lf 123709890863261) (lf 3260743)) (node (lf 50031738707987) (lf 127008023109831) (lf 59930565173291) (lf 3309941)) (node (lf 3825541159) (lf 6510190609) (lf 68727597867061) (lf 102266795671606))) (node (node (lf 10134610055) (lf 32439284441139) (lf 136904298930329) (lf 3162395)) (node (lf 96766755176584) (lf 103916399583387) (lf 8657838169) (lf 3359067)) (node (lf 8043618171440365453450) (lf 1663051) (lf 62129722712109) (lf 3408255)) (node (lf 32438747504683) (lf 120410953392339) (lf 1990839) (lf 128655343566906))) (node (node (lf 5033385995) (lf 1482805) (lf 120960977617098) (lf 3408175)) (node (lf 99516339658901) (lf 103916399665309) (lf 57731273482311) (lf 3342691)) (node (lf 1261710) (lf 129207314768011) (lf 1135039063399170220) (lf 131951059927056)) (node (lf 129204361715851) (lf 16443416787) (lf 136905641238745) (lf 119860592590926))) (node (node (lf 1171471) (lf 11437260579666835947558) (lf 68725987057741) (lf 3440955)) (node (lf 14429642887) (lf 1745097) (lf 62129454243881) (lf 3178861)) (node (lf 30239724216359) (lf 113813078204559) (lf 64329148555347) (lf 138548666662936)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 139104060407996) (lf 123159932829786)))) (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 62125695688745) (lf 123709622509781) (lf 3350935)) (node (lf 13892968591) (lf 136901614297241) (lf 8265136760400524181660) (lf 3408207)) (node (lf 10537361547) (lf 1646665) (lf 1630362445917470762) (lf 3408249)) (node (lf 7046766601) (lf 7583899665) (lf 139104933028083) (lf 119858981978166))) (node (node (lf 13355901063) (lf 32439284424723) (lf 1794139) (lf 3293473)) (node (lf 5570256915) (lf 103366643761306) (lf 1843420) (lf 3490139)) (node (lf 51131384569883) (lf 58829979639883) (lf 13429734148749316948012) (lf 3539327)) (node (lf 58827831894059) (lf 120410953375891) (lf 1117025763931635894) (lf 138550948364346))) (node (node (lf 11476787339) (lf 7852236853) (lf 120410617757850) (lf 3211569)) (node (lf 47832446984211) (lf 139100906021021) (lf 1612345848116297766) (lf 3457383)) (node (lf 53328528777241) (lf 1679437) (lf 62129722695729) (lf 85772107743256)) (node (lf 1053937981860438154) (lf 16443482325) (lf 68727329366077) (lf 131955220676686))) (node (node (lf 43433863536647) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3178813)) (node (lf 48932092846103) (lf 56630151028807) (lf 66528037642281) (lf 3285391)) (node (lf 56628540203047) (lf 13893157006) (lf 1666395641519816754) (lf 117658213859356)) (node (lf 15906218125) (lf 14430134471) (lf 1056831) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 138555109113976) (lf 2617368583) (lf 2617368583)) (lf 132503030849709) (lf 136904298930391) (lf 3514795)) (node (lf 26940249612303) (lf 1116994424628740248) (lf 6510338127) (lf 3162451)) (node (lf 102814874558603) (lf 860233) (lf 130307900137643) (lf 3187075)) (node (lf 15637749927) (lf 63227757764691) (lf 1135043461982863540) (lf 133053121708086))) (node (node (lf 92919001391241) (lf 11289668611578937106450) (lf 12765570287955625001034) (lf 3260709)) (node (lf 12013723795) (lf 68723570860085) (lf 194620672491619) (lf 3408225)) (node (lf 990895282651873428) (lf 12175328513094859710474) (lf 132507057873069) (lf 102264245534736)) (node (lf 10994736881380184383498) (lf 1744981) (lf 66528305946681) (lf 1835104))) (node (node (lf 13624500363) (lf 12685090997) (lf 68725987057755) (lf 3408183)) (node (lf 118207768879251) (lf 1135011022027194524) (lf 128108608413863) (lf 3260777)) (node (lf 368681) (lf 893005) (lf 13577380161132188991536) (lf 113259898847256)) (node (lf 7315234859) (lf 48934106587159) (lf 14020102025498824769596) (lf 119861129461846))) (node (node (lf 113809185431691) (lf 12282388631) (lf 123709890977949) (lf 3178821)) (node (lf 972878684850667668) (lf 56630151012359) (lf 136905372803303) (lf 3391859)) (node (lf 100617059377319) (lf 5302231057) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 11142112670088899641358) (lf 1777753) (lf 8658067569) (lf 128657893703776)))) (node (node (node (lf 4765048839) (lf 132503030800529) (lf 123709622493337) (lf 3375377)) (node (lf 82208726765350394861289480) (lf 11584834534455804051498) (lf 1843297) (lf 3473751)) (node (lf 14698111115) (lf 15638143177) (lf 129207784521898) (lf 3416479)) (node (lf 15637881001) (lf 50033618214931) (lf 2040023) (lf 117660227125306))) (node (node (lf 1138699) (lf 133603213631667) (lf 121510733439179) (lf 3162411)) (node (lf 14161436819) (lf 68723570810909) (lf 15705358563) (lf 3539297)) (node (lf 10403111055) (lf 129207314784459) (lf 139104396091565) (lf 119856431841296)) (node (lf 102815948431499) (lf 7852466261) (lf 13872528070709319761976) (lf 1982578))) (node (node (lf 95118293049483) (lf 1499191) (lf 51133398229021) (lf 3522871)) (node (lf 118207768879239) (lf 630857) (lf 15503777959) (lf 3441003)) (node (lf 1482921) (lf 15906611405) (lf 16175169712) (lf 126454038577176)) (node (lf 90673421238059478307651596) (lf 52232641470487) (lf 139104127525053) (lf 131955757547606))) (node (node (lf 13892722831) (lf 31339772813337) (lf 121510733389981) (lf 3293509)) (node (lf 32437539397651) (lf 118211393167559) (lf 136905372803241) (lf 3178869)) (node (lf 127005338427527) (lf 7584096335) (lf 66528306159669) (lf 113261375242286)) (node (lf 96218744414351) (lf 53332287348761) (lf 8657969249) (lf 138553498501216))))) (node (node (node (node (node (lf 155659) (lf 138553901154406) (lf 155659) (lf 155659)) (lf 96218677297294) (lf 53332287234073) (lf 3285391)) (node (lf 11745222791) (lf 11511308765289616048152) (lf 139103322218653) (lf 3162443)) (node (lf 50031738707979) (lf 118211393151111) (lf 59930564976683) (lf 3342709)) (node (lf 7046766631) (lf 7583932433) (lf 13724918087124272185396) (lf 1490998))) (node (node (lf 11208351879) (lf 63225610018867) (lf 136903761928345) (lf 3522845)) (node (lf 1204243) (lf 846779546229620890) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 1286173) (lf 50033081294923) (lf 68726792478765) (lf 3441023)) (node (lf 58827026571307) (lf 118211795902611) (lf 1892567) (lf 131953878499386))) (node (node (lf 11476770955) (lf 4094074931) (lf 990912328639266970) (lf 3440943)) (node (lf 1237015) (lf 139100906021045) (lf 57731273482279) (lf 3359079)) (node (lf 1228942) (lf 981897982156300426) (lf 1974385) (lf 133050571571216)) (node (lf 129205167022219) (lf 14295916693) (lf 136905641238713) (lf 123159127523406))) (node (node (lf 25839664226311) (lf 11437260579666835947542) (lf 68725987057693) (lf 3473723)) (node (lf 14429905047) (lf 1745101) (lf 66527500755017) (lf 3244397)) (node (lf 56628003282983) (lf 13893189830) (lf 64329148424243) (lf 102265050841116)) (node (lf 11879686285) (lf 14564384979) (lf 1139544861982818492) (lf 126458467762266)))) (node (node (node (node (lf 1204363) (lf 138554572243056) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 136903762043093) (lf 3416479)) (node (lf 7600842263877932630150) (lf 136901614280857) (lf 9298154428528259072156) (lf 3440975)) (node (lf 12550643867) (lf 598087) (lf 1630362445917274154) (lf 3424633)) (node (lf 11879653543) (lf 7584096273) (lf 139104664576181) (lf 123157516910646))) (node (node (lf 13356032135) (lf 63225878470707) (lf 51133398278171) (lf 3178789)) (node (lf 10403094675) (lf 102816283967642) (lf 1843416) (lf 3244381)) (node (lf 51131384602653) (lf 50033081278475) (lf 13429788193594314162220) (lf 83572547584016)) (node (lf 58827026554891) (lf 133605361344659) (lf 2039929) (lf 1687630))) (node (node (lf 13624270987) (lf 12416622771) (lf 1810525) (lf 3162419)) (node (lf 47832446984199) (lf 139100905971869) (lf 1612345848116068390) (lf 3506535)) (node (lf 53328528777233) (lf 630859) (lf 8657969261) (lf 100065759117336)) (node (lf 1053944578930204810) (lf 9003002018649834406036) (lf 68727329235005) (lf 133054732320846))) (node (node (lf 9961593089371192508422) (lf 12416639155) (lf 123709890978005) (lf 3309885)) (node (lf 48932092911641) (lf 56630687899719) (lf 13282160193960348811304) (lf 3375473)) (node (lf 56628003266567) (lf 113813011087502) (lf 1666395641519685682) (lf 119857237147676)) (node (lf 1433647) (lf 14430134423) (lf 778303) (lf 136354072559706)))) (node (node (node (lf 4764852231) (lf 132503030849705) (lf 136903762043081) (lf 3547567)) (node (lf 2214731791) (lf 1116994424628641944) (lf 6376087639) (lf 3359063)) (node (lf 12550627475) (lf 7047159881) (lf 129758144512202) (lf 3219847)) (node (lf 12416589993) (lf 63228026200147) (lf 1117027414004367540) (lf 136351656640566))) (node (node (lf 756688309946753158) (lf 102816619602099) (lf 12765570287955625000986) (lf 3309861)) (node (lf 14161207443) (lf 33539064438813) (lf 194621209362531) (lf 3440993)) (node (lf 990895282651873420) (lf 12175328519691929477130) (lf 139104127639757) (lf 1179664)) (node (lf 102816082665643) (lf 6241820755) (lf 13872528070710125199448) (lf 1884262))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 53332555816989) (lf 3424567)) (node (lf 10268893319) (lf 4228341815) (lf 15504007367) (lf 3309929)) (node (lf 434217) (lf 14832738507) (lf 132507057856689) (lf 117657945423896)) (node (lf 4094042157) (lf 52232775720983) (lf 14020102025498287898684) (lf 123159664394326))) (node (node (lf 9731956871) (lf 12282290327) (lf 139103053766869) (lf 3195205)) (node (lf 7969822186296669536392) (lf 56630687883271) (lf 132506789404873) (lf 3424627)) (node (lf 127005338443943) (lf 6510207049) (lf 2007157) (lf 136349911810076)) (node (lf 11142112669538808283150) (lf 53332287348821) (lf 8658067553) (lf 131956428636256)))) (node (node (node (lf 9597689991) (lf 797232803100295312) (lf 136903762026649) (lf 3277079)) (node (lf 792713258540826760) (lf 11584834534455804051482) (lf 6510321753) (lf 3490135)) (node (lf 14698373275) (lf 14564270217) (lf 1941613) (lf 3473789)) (node (lf 15637749897) (lf 63227757748243) (lf 2039991) (lf 119859250413626))) (node (node (lf 1812062219) (lf 133603213598867) (lf 121510733439131) (lf 3244331)) (node (lf 7748434236364146507923) (lf 68723570745373) (lf 16242229475) (lf 3162467)) (node (lf 10335993998) (lf 129207314800843) (lf 132507057627309) (lf 123154966773776)) (node (lf 129205167038635) (lf 7852499029) (lf 16712114409) (lf 2031736))) (node (node (lf 112711552966797) (lf 34638441930803) (lf 68725718605853) (lf 3211577)) (node (lf 12282159251) (lf 696393) (lf 1044962122311188646) (lf 3457387)) (node (lf 1482925) (lf 15906480269) (lf 16175136944) (lf 131951596797976)) (node (lf 11879686315) (lf 12617996333166656897094) (lf 139104597410012) (lf 133055269191766))) (node (node (lf 113811198713999) (lf 66524279136309) (lf 139103053766813) (lf 3342661)) (node (lf 32437539397643) (lf 127007486189767) (lf 132506789159081) (lf 3195253)) (node (lf 127005875298439) (lf 6510206993) (lf 68727329415253) (lf 117659421818926)) (node (lf 96768768688294) (lf 66526426882073) (lf 3162371) (lf 128658296356966))))) (node (node (node (node (node (lf 141838208024582) (lf 131957099724906) (lf 141838208024582) (lf 141838208024582)) (lf 1450033) (lf 66526963769369) (lf 3293443)) (node (lf 13892706439) (lf 101717107974297) (lf 139103053717661) (lf 3244363)) (node (lf 10404368996933625331722) (lf 127007486173319) (lf 58830516477995) (lf 3252619)) (node (lf 7046832169) (lf 7584096329) (lf 13724936101522781667380) (lf 113261912113206))) (node (node (lf 13355835527) (lf 63225878454323) (lf 9150593986187843240088) (lf 3178785)) (node (lf 3422740499) (lf 103366643826858) (lf 15101296856) (lf 3440987)) (node (lf 33537319477275) (lf 58829979623499) (lf 68727060930637) (lf 3473791)) (node (lf 58827831877675) (lf 133605361361107) (lf 1892535) (lf 133053390143546))) (node (node (lf 13624254603) (lf 7852171315) (lf 120960977617050) (lf 3457327)) (node (lf 30238247673875) (lf 103916399599773) (lf 57731273252903) (lf 3408231)) (node (lf 10335993998) (lf 1053955576194228362) (lf 70926084186217) (lf 136349106503696)) (node (lf 837765199746654346) (lf 14832836821) (lf 1121530463204868280) (lf 126457662455886))) (node (node (lf 43433863553039) (lf 11437260579666835849238) (lf 68725718556701) (lf 3506491)) (node (lf 7896026202252887867526) (lf 14228750536) (lf 66527500754985) (lf 3309933)) (node (lf 56628540153895) (lf 113813011087502) (lf 63228563054643) (lf 1277980)) (node (lf 15906250925) (lf 14564384967) (lf 1139544861982818492) (lf 128657491050586)))) (node (node (node (node (lf 9799024774) (lf 136355683172466) (lf 9799024774) (lf 9799024774)) (lf 11216124826914795126824) (lf 119311441764505) (lf 3449251)) (node (lf 1187857) (lf 136901614182553) (lf 6510338139) (lf 3457359)) (node (lf 14698127515) (lf 7047028807) (lf 1630361895557480490) (lf 3449251)) (node (lf 12416524455) (lf 1728595) (lf 139104933028053) (lf 126456051843126))) (node (node (lf 22541666230281) (lf 63225610002451) (lf 51133398212635) (lf 3195173)) (node (lf 14161191059) (lf 1548349) (lf 1859683) (lf 3318163)) (node (lf 51131384569869) (lf 58829174300683) (lf 139104396091627) (lf 85771570872336)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 66528306077785) (lf 1753174))) (node (node (lf 11476885643) (lf 12685058227) (lf 53332555817045) (lf 3326259)) (node (lf 10256777027746147745798) (lf 139100905906333) (lf 1612345298024710182) (lf 3178857)) (node (lf 53328528744465) (lf 7315497035) (lf 7584194609) (lf 102264782405656)) (node (lf 1053944579064422538) (lf 1761367) (lf 14020102025498824900700) (lf 136353267253326))) (node (node (lf 9731956875) (lf 12416639143) (lf 123709890977997) (lf 3350935)) (node (lf 84628054252200188107194376) (lf 56630687948871) (lf 13282196222757367775272) (lf 3482023)) (node (lf 56628540137479) (lf 6510207053) (lf 1666395090623021106) (lf 123155772080156)) (node (lf 11142112670088899674150) (lf 14430036119) (lf 210015311609918) (lf 138553095848026)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 119311441666201) (lf 3383707)) (node (lf 3288473615) (lf 1531963) (lf 6376087631) (lf 3408215)) (node (lf 14698111123) (lf 14564270279) (lf 129758144512170) (lf 3375485)) (node (lf 11879653513) (lf 63227623530515) (lf 2040051) (lf 1523770))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 12765570287955624935450) (lf 3326245)) (node (lf 12013756563) (lf 68723570860077) (lf 194621209395299) (lf 3490145)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 139104127639725) (lf 113259361976336)) (node (lf 96218878664843) (lf 7852433491) (lf 13872528070710125199416) (lf 1917034))) (node (node (lf 42333143965709) (lf 12685058197) (lf 68725718605909) (lf 3473719)) (node (lf 12282175639) (lf 4228341807) (lf 15504007335) (lf 3342697)) (node (lf 160532187676712) (lf 15906480331) (lf 16175169768) (lf 119856968712216)) (node (lf 7315267629) (lf 48934106488855) (lf 139104664527069) (lf 126458199326806))) (node (node (lf 113809185431687) (lf 828762948696850582) (lf 121510733455517) (lf 3227973)) (node (lf 972878684850667656) (lf 12027664488512367419398) (lf 132506789404841) (lf 3473779)) (node (lf 100617059360903) (lf 7583948873) (lf 68727597867123) (lf 138548935098396)) (node (lf 97318524510375) (lf 53332287348809) (lf 8658034801) (lf 133055940280416)))) (node (node (node (lf 11208302727) (lf 1080961229026328744) (lf 136904298930377) (lf 3293463)) (node (lf 96766755192972) (lf 11584834534455803985946) (lf 8657838173) (lf 3539287)) (node (lf 120409073868947) (lf 15638012041) (lf 68727060930667) (lf 3359103)) (node (lf 8560118009301034123400) (lf 63228026183699) (lf 1990887) (lf 123157785346106))) (node (node (lf 5033287691) (lf 1089973376620331187) (lf 121510733373595) (lf 3457325)) (node (lf 86321931657363) (lf 11658617006051033448476) (lf 16242262243) (lf 3260771)) (node (lf 10335993998) (lf 120410416439435) (lf 1080994218401956012) (lf 126453501706256)) (node (lf 102816082649227) (lf 14564368595) (lf 16712114393) (lf 2064508))) (node (node (lf 918828892453707914) (lf 31339772796951) (lf 68725987057749) (lf 3359035)) (node (lf 14429642899) (lf 178126521466952) (lf 1908841) (lf 3506539)) (node (lf 12081004712) (lf 1695823) (lf 132506990739632) (lf 133051108442136)) (node (lf 12684992683) (lf 12617996333166656897046) (lf 139104597409980) (lf 136353804124246))) (node (node (lf 11745222795) (lf 31339772715033) (lf 139103322218709) (lf 3162439)) (node (lf 50029725442059) (lf 113812943986823) (lf 1117020816129196200) (lf 3228021)) (node (lf 1035923583082487942) (lf 7583948817) (lf 68727329415221) (lf 119858445107246)) (node (lf 792729753094504590) (lf 66526963769429) (lf 3187075) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 133056611369066) (lf 1138823) (lf 1138823)) (lf 62125695688749) (lf 103972048137830297449857048) (lf 3326211)) (node (lf 113811198697607) (lf 101717107875993) (lf 139103053652125) (lf 3342667)) (node (lf 10537361555) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3375481)) (node (lf 7046897705) (lf 6510157841) (lf 13724936103172250435636) (lf 117659958689846))) (node (node (lf 11208417415) (lf 63225475784723) (lf 9150562459341049888920) (lf 3211553)) (node (lf 5570224147) (lf 103366643826842) (lf 15101296856) (lf 3473755)) (node (lf 51129505521691) (lf 58829040082955) (lf 68727060930605) (lf 3506559)) (node (lf 32438747488267) (lf 120410819158163) (lf 1761463) (lf 136351925076026))) (node (node (lf 10403045515) (lf 7852204085) (lf 120960977551514) (lf 3522863)) (node (lf 47832447000599) (lf 139100906021037) (lf 1612345848116297798) (lf 3424615)) (node (lf 18143888220177) (lf 1053962173263995018) (lf 7584194665) (lf 138548129792016)) (node (lf 1053944579064430763) (lf 16443449557) (lf 2072701) (lf 128656685744206))) (node (node (lf 43433863536651) (lf 11437260579116744491030) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 1253401) (lf 1630279) (lf 66528037642313) (lf 3342701)) (node (lf 30239724199943) (lf 13893189774) (lf 1666395641519816786) (lf 113260167282716)) (node (lf 15906349229) (lf 14564384919) (lf 1056863) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 138554706460786) (lf 1543626759) (lf 1543626759)) (lf 97318524526737) (lf 123709622509769) (lf 3482023)) (node (lf 1140973581) (lf 1116994424628740264) (lf 6510338135) (lf 3490127)) (node (lf 102814874558611) (lf 729161) (lf 130307900334283) (lf 3539321)) (node (lf 11342766217) (lf 50033618231379) (lf 139104933028021) (lf 128655075131446))) (node (node (lf 84122371432583) (lf 63225878437907) (lf 50033349713947) (lf 3227941)) (node (lf 10403111059) (lf 33539064504349) (lf 63229100089443) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 58829979607051) (lf 132507057873101) (lf 100065222246416)) (node (lf 10994736874783114616842) (lf 1089990970819895442) (lf 66528306077753) (lf 1785946))) (node (node (lf 13624369291) (lf 16443154611) (lf 53332555817037) (lf 3359031)) (node (lf 10268893331) (lf 851282596235411612) (lf 15638257891) (lf 3211625)) (node (lf 1297054836503805968) (lf 761933) (lf 7584161841) (lf 1245208)) (node (lf 3288703019) (lf 52232775721043) (lf 14020102025498824900668) (lf 138552290541646))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 139103322218715) (lf 3547567)) (node (lf 828746454143238280) (lf 47834057990151) (lf 13282196226605859799080) (lf 3359091)) (node (lf 10847144907794660253702) (lf 7583948877) (lf 16309313747) (lf 128653330300956)) (node (lf 11142112670088899674126) (lf 972895731106496662) (lf 8658067577) (lf 126458870415456)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 136904298930389) (lf 3211535)) (node (lf 3288604689) (lf 32439015923739) (lf 6376054863) (lf 3424599)) (node (lf 12550627467) (lf 15638012103) (lf 129758144315562) (lf 3391869)) (node (lf 15637815465) (lf 63228026216531) (lf 2040039) (lf 113262180548666))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 12765570287405265141786) (lf 3309863)) (node (lf 14161240211) (lf 68723570860061) (lf 133606435250403) (lf 3514795)) (node (lf 990895282651824268) (lf 129206509478091) (lf 139104396091597) (lf 117657408552976)) (node (lf 129204361732267) (lf 5704933397) (lf 13872528070710125068344) (lf 1966192))) (node (node (lf 95117487743115) (lf 16443220149) (lf 51133398294557) (lf 3506487)) (node (lf 14429659287) (lf 4228309039) (lf 127008828350631) (lf 3391851)) (node (lf 1417385) (lf 13758980237) (lf 132506990739632) (lf 123155503644696)) (node (lf 7315365933) (lf 52232641470535) (lf 139104664527037) (lf 128657222615126))) (node (node (lf 11745239183) (lf 1515577) (lf 139103053766861) (lf 3260741)) (node (lf 1269787) (lf 12027736546106405347334) (lf 136905372803273) (lf 3506547)) (node (lf 127005875364007) (lf 5302198289) (lf 66528306159701) (lf 1425454)) (node (lf 97318524510351) (lf 66526963769431) (lf 8658034785) (lf 136354475212896)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 123709622395033) (lf 3375385)) (node (lf 96766755192968) (lf 11584834533905444192282) (lf 6510321697) (lf 3178841)) (node (lf 120409073868939) (lf 1044953874296258696) (lf 62129722712141) (lf 3383707)) (node (lf 1400875) (lf 12470512453668838203410) (lf 1990871) (lf 126456320278586))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 120410684874907) (lf 3359023)) (node (lf 117108257235091) (lf 11658900734476825231388) (lf 1892455) (lf 3309923)) (node (lf 1261718) (lf 129206509461643) (lf 1135037413930401964) (lf 128652524994576)) (node (lf 129205167055019) (lf 14832804051) (lf 16712016089) (lf 117661569302606))) (node (node (lf 918828892453732493) (lf 30239992635415) (lf 53332555767837) (lf 3391803)) (node (lf 12282159239) (lf 1679561) (lf 66528037642343) (lf 3539307)) (node (lf 1368103) (lf 12322848423038629232654) (lf 1990771) (lf 136349643374616)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 139104597278908) (lf 138552827412566))) (node (node (lf 13892706443) (lf 66524279136297) (lf 139103322218701) (lf 3211591)) (node (lf 50031738724379) (lf 118210990497927) (lf 1925227) (lf 3277173)) (node (lf 1035927981128999046) (lf 7584096333) (lf 68727597867093) (lf 123156980039726)) (node (lf 96768768688270) (lf 53332287332377) (lf 3195139) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204e399820b0eed 0x190a40ac71f0d85 0x1241b348178e1a 0x1fbc26f87f69033) (w 0x2076386870a9037 0x1aca20ac41505c9 0x1c2e385881f8e1a 0x17b2410c4df0b65)) (q (w 0x1c1a411c6150e3a 0x1c7c38e48258e3e 0x209e2f686af0e3b 0x1cf2414c71f0cb9) (w 0x18ca415c7fd0716 0xb740aa86790d5a 0x20be30786c8905b 0x1c743834831899a))) (q (q (w 0x2084419c5ed0e3b 0x2096412864e906b 0x3241bc33b0881 0xd9a41cc0210096) (w 0xcf4223883b808e 0x20fe0df8202907b 0x17b2420c16903d9 0xb9c1b548438e4e)) (q (w 0x211e1738368908b 0x1cca424c0d30285 0xb543bb484b8716 0x123424787d0909b) (w 0x1f4c24987e0909f 0x6a40f7484f909e 0x214e11d800c90a3 0x512325c7110c95)))) (q (q (q (w 0x134427e485581c6 0xac42e744d1862e 0x154242bc5ef0b02 0x177242cc20909d2) (w 0x1ef242dc1dd03be 0x21763d787b108de 0x12a242fc52d0aa9 0x1c1433a486188de)) (q (w 0x119e23382dd0d56 0x12aa431c52d0a25 0xb243ca4865883e 0x1c6435848678f7a) (w 0x108425548698e2e 0x21b606b814290d7 0x502437c0d7027d 0x185438a48718112))) (q (q (w 0x1ad635b86b490e7 0x1a3a346c6ed0d19 0x1834329468f8d6e 0x21de38f86a090eb) (w 0x184433248798d5e 0x21ee38c865e8ccb 0x1fe2332c6650d51 0x213a43ec79d0592)) (q (w 0x21dc38a487f90de 0x2206084800c90ef 0xea40064883820e 0x1c8e39185ec910b) (w 0xb94443c47f0951 0x2226255841f0832 0x222e23f847d05c9 0x111a446c33d0f55))))) (q (q (q (q (w 0x1052447c477066a 0x2243e0440d881a 0x1fc3e044158efa 0x183c3224891801a) (w 0x3403f87c29127 0x225e03f800c912b 0x226644a848f0f7e 0x226e24884970fa5)) (q (w 0x33c06b88999132 0x1dfa44ec141027e 0x1eb244fc7c30112 0x1dea450c7b1091e) (w 0x227c24787bf0112 0x229608c800c9147 0x125c3e888a7822a 0x12343f647d1892a))) (q (q (w 0x1c7c32748a98ff2 0x184630886569157 0x1a4a32bc70d0d2d 0x22b638386938e3e) (w 0x17b432286ed0e49 0x191a457c1f10c8b 0x195c34546478c26 0x22ce23b82e49163)) (q (w 0x18b245ac7190e2d 0x196e0aa865b0e26 0x50245bc0890289 0x2240ff48b980fe) (w 0x22f633882dc9177 0x18260aa86090c69 0x50231ac0b30889 0x45c3bb88bf80fa)))) (q (q (q (w 0x1e543c1800d05ae 0x230e067813e9183 0x1e5446088c58226 0x231e462800c9183) (w 0x46c0a248c98f2a 0x1e7424787989197 0x233e0de800c919b 0x234603f807d0ef1)) (q (w 0x45c469c1130019 0x235e0df81fa91ab 0x1eaa46cc07d0289 0xb5c3bb4897912e) (w 0x1eac3c1808911b7 0x237e08a813e91bb 0x1a54351c7190d45 0x1eea471c43311c3))) (q (q (w 0x1b1c26548e58bde 0x23a62fa87ba91cf 0x239a475c88b0951 0x17dc3dd48e78c1a) (w 0x20bc34c48ed8f62 0x23c61ef88ef8996 0xb9240bc8170ca5 0x23ce254836306a6)) (q (w 0x23d63ff83970fc5 0x23de3d783970f71 0x1eba47cc4df0995 0x225c3d681150926) (w 0xb3409a47d18fa2 0x1adc3934135890e 0x23ee18c855a8e4f 0x1db43fc845b0fc1)))))) (q (q (q (q (q (w 0x23fe279831e91fb 0x156a480c30506d1 0x6a414e490389ba 0x5641484905856e) (w 0x156c3f942918526 0x241e38686f28527 0x16d426e881b0525 0x15a437786150e0e)) (q (w 0x1fc43f784af0bce 0xa4e3fb87f90aea 0x155a40dc71f0ddd 0xc0c1b449098a36) (w 0x24361a983449217 0x224487c4450892 0x502488c1eb082a 0x64c10d49138092))) (q (q (w 0x245e042800c922b 0x4fa48cc0b1027d 0x10341f7491b81ba 0x194248fc361123b) (w 0x1122490c6f10e32 0x1bba491c36307d2 0xadc2b485d110e6 0xdaa439c5e70456)) (q (w 0x118c43949258606 0x249e38385b890e7 0x1c1a494c38b0fb1 0x2432495c2991052) (w 0xaac22484450092 0x8ac1c687970236 0x24362b48567043e 0x384496c0dd0019)))) (q (q (q (w 0x168c2cf87fe925f 0x1f542ce87da9263 0xa41b449319262 0x2bc07088a49267) (w 0xa9a49ac1430282 0x1c2249bc24b04a2 0x38446a4939916a 0x1e6c49dc1430282)) (q (w 0x185437785690456 0x24f620285b70e0e 0x21400680dd11bd 0x211249fc07f11bf) (w 0x30c0a148458642 0x87c15587989283 0x7cc130819f0352 0x250e2f5863f0c9e))) (q (q (w 0x7cc40bc81704c1 0x25162f5822b0352 0x1b242b683d70999 0x1954305860f0de2) (w 0xf5e2f582610ca2 0xaac4a3c1dd0391 0x46c03f8949854e 0xf3424b884f0f86)) (q (w 0x21446a89489297 0x1244a3494d80fe 0x1f824a3c2a70556 0x46c4a7c7c3092a) (w 0x17ea4a8c947129a 0x1431589538e22 0x25443ce495582aa 0x7ac03087f5128a))))) (q (q (q (q (w 0x15dc2db4957843e 0x55429084ee92b3 0x3b40a482bc92b7 0x15ec2e88567076e) (w 0x624270852b08ba 0xffc4ac895b02a2 0x1424286832705ba 0x186c00280cd0356)) (q (w 0x19c436686e10bfe 0x1804301862b0cd2 0x19f433f86810bfa 0x1334186801705ea) (w 0x194c36382650992 0x1c1c38a86d70de2 0x1854305860d0c3e 0x179c31f86410c86))) (q (q (w 0x12bc24784910bd6 0x6262cc88a081db 0x87c155811b0f5d 0x24fc46642bd833e) (w 0x124424687970f36 0x3b40f982bd05eb 0x17ac4a2822d0446 0x1f6a076c48d00c2)) (q (w 0x3b43e587e9127e 0x255c2468491091e 0x1f1c4a687a081db 0x1fc440384910456) (w 0x3b610f81eb01da 0x1c1c111c4050b6d 0x15c430a87530ae6 0x4541d58943113a)))) (q (q (q (w 0x12e403f8085001a 0x123c3eb87dd0f7e 0x226c2ca80610bce 0x99215ec59f109e) (w 0x1c1c32985b707a6 0x190c2b986150c1a 0xeac0f985710c7e 0x2143ce800d0352)) (q (w 0x1f0c4a884b900fe 0xaf43f887d30fee 0x167c2ca889b109e 0x17ac2f3821f01da) (w 0x3b60f584bf00c2 0x12bc2cc83d70fa5 0xa4e3f884bf0526 0x254411d80851129))) (q (q (w 0x1fd42cf889b0f86 0x1fc40d4879d0526 0x7c410281f303d6 0x984329860d0c86) (w 0xa4e2f5806101da 0x1fc006823b0f31 0x1efc04281a9057a 0x123c248859f0fae)) (q (w 0x13742ad87d88477 0x12bc39b84c90416 0x8143df87db00f2 0x93448c823e8417) (w 0x21446a82ab0552 0x15d4257890c857b 0x1f343e787cb0f82 0x9641058599057a))))))) (q (q (q (q (q (q (w 0x1b24328860b0de2 0x7c40cf86550c1e 0x8ec2478491091a 0x183432181f30526) (w 0x17ac07682610ca6 0x1f92105c4bf00c2 0x8ee3eb87c7127e 0xaf62478491091a)) (q (w 0xaf40d4820b05e9 0x194c306864303e6 0x1842f580ed04c2 0x1c6437840ed8526) (w 0x4541d4890e8417 0x1f404187e1001a 0x1dfc1ae84951136 0xea44884293913e))) (q (q (w 0x1de4041800d022a 0x234446f88d1082a 0x124445182bd882a 0x3b4193c293091a) (w 0x3b40b4832681db 0x16dc1e9826281db 0x185430587070ca2 0x17ac2f386ef0de2)) (q (w 0x98c41285b6864f 0xc9c2b583d9079e 0x1e72193c5eb0bce 0xc9c10f822b1296) (w 0x1fdc3e185750112 0x165c3fa889b0fa6 0x1fe43f7859d0b46 0x2244a6432781da)))) (q (q (q (w 0x12443df8799076f 0xedc3cf43cf891e 0x8ac1e785a30f8a 0x123c4988491043e) (w 0x1f1449f87e2876f 0x124424683d38b46 0xf66102855887af 0x146c28087d903de)) (q (w 0x111422585cd0716 0x1c5c2b4856b071a 0x1854305863f0dde 0x179c2db87070e12) (w 0x1e439b80610bd6 0x1fc042800d022a 0x138624784910f7e 0x138420288c30ea5))) (q (q (w 0x21400681151146 0x123c24887bf00fe 0x165c3ee87df109e 0x24c41eb87d70faa) (w 0x3b419383b7091e 0x15d42cb87dc876f 0xf5e49887df0faa 0x168c40085751005)) (q (w 0x24c41db83d70b32 0x3b60768327091e 0x169c3c4893f0f09 0x124424680ed064f) (w 0x138606d813e876f 0x2140068501822a 0x1efc3c3860180fe 0x123c1db8603909e))))) (q (q (q (q (w 0x1f0a1dbc0ed0922 0x169c44d884f0c02 0x3b607683b70f16 0x1d5a1dbc2371299) (w 0x2484133460f8502 0x1b1230dc5eb0ad2 0x3230fc6f10e32 0x19fe0238669822a)) (q (w 0x21417a88730ecd 0x19fc248811b021a 0xc6c01a42f58f62 0x123417a87ae806b) (w 0x22743a842f58f62 0x19fe48d800d00fe 0x19fc340c021027d 0xa043d8849105ea))) (q (q (w 0x12fc2d484af01da 0xbd62af82590b56 0xbd4454893f0f9d 0x1ec424884bf0b52) (w 0xbd62d5855f04b2 0x22a43e7893f0fbd 0x1fc334889c8d93 0x213c3df8753010a)) (q (w 0xa0417a83d30d9b 0x123c248848d01da 0x168c3ee42f58f62 0x16643ea43d39002) (w 0xf3a1e9c3d30b2e 0x30c058861b0456 0x1efc03f8085001a 0x186e09f848f0922)))) (q (q (q (w 0x1fc0b4800d022a 0x213c3df88a3010a 0xbd41e984af0922 0x1f32378c7b1091e) (w 0x16643bfc7eb127e 0x1ec4248848d0de2 0x15d436442f585ea 0x1b243ee877f0d93)) (q (w 0x1bc627c855a8d93 0x8ec17a81890d91 0x1ec42468491091e 0x16542cc87da8313) (w 0x20342cf87dc8477 0x24fc3f4423b8476 0xa04366859f0f96 0x123407681890476))) (q (q (w 0x3b63d8848f0922 0x6263c385a10fb5 0x6242d3859f0f21 0x3b419386028313) (w 0x1ec42468491091e 0x17f42fd800481db 0xc9e19e836685eb 0x37c2fdc0db0019)) (q (w 0x180e08681408bfb 0x512366c02b06d1 0x15aa31ac1150c6a 0x76c0e5477f8aea) (w 0x200601381428f23 0x1c643204807801a 0x1b363668202901b 0x1e4610187910401)))))) (q (q (q (q (q (w 0x21ce3fa84910f95 0x22763c584910f09 0x227e3fb84910f99 0x23463e784910ff1) (w 0x112246fc11b0889 0x3b449a490d80a2 0x12443e049119142 0x24f2490c94f091a)) (q (w 0x179c43687550502 0x1fac2ba85a70f12 0x167c24687e90b32 0x1f943f187e9095e) (w 0x24f62cf85a3091a 0x1ec249fc90b11a9 0x228448888a9127a 0x183c2db40ed81da))) (q (q (w 0x992307c3f1081a 0x8ac14f491182d2 0x5a40f9493d8bd6 0x184e30986669297) (w 0xadc289851b0ba5 0x1f7c3b484bb08c6 0x179c1b58303060a 0x15d42e84305891e)) (q (w 0x118c15b889f0ccf 0x1efc46887670b32 0x454086800d060a 0x123c24880ed0bce) (w 0xadc3b543058abe 0x146c00685cf020e 0x1fac28983030aea 0x16642d184bb06d6)))) (q (q (q (w 0xc1442788a91242 0x157c24680ed0bce 0x118c15b85d0860b 0x3840a1494f8bce) (w 0x253c3b58107001a 0x22a42cc87eb0aea 0x185438a848d109e 0x15d444f49518cba)) (q (w 0x23443b38599129e 0x254419d810d0f7e 0x1244076804d060a 0x197430a8715091e) (w 0x252c3f143058282 0x254603085eb082a 0x1de414080830cfd 0xe34224833b0f9a))) (q (q (w 0x123407686c90ad6 0x19fe2cc848f0922 0x19fc13180c3027d 0x1bcc328822b0bd6) (w 0x168c4a886610c1a 0x197c3058641060a 0x19fe2468491033e 0x3404180850ef1)) (q (w 0x2544024867f022a 0x182c32083050b46 0x1234248819f0cbe 0x12ec19d85128cff) (w 0x5a40e287c503be 0x254433f81eb03e6 0x123407685eb0b46 0xa542af819f0922))))) (q (q (q (q (w 0x18432f860b0c82 0x144a33fc3050092 0xf5c0ef8569095a 0x7cc0b4833b038a) (w 0x213c45187bf03d6 0x123c24880ed0bd6 0x19041158295033e 0x1834379865f0c16)) (q (w 0xc1402480610cc2 0x88e1408222860b 0xc12364c86f0ea2 0x8449643058cfe) (w 0x3233fc049027e 0x3743bcc3eb121a 0x19fe33f814501c2 0x4fc02480851259))) (q (q (w 0x19fe33f89210282 0xefc09f80b30759 0xcec486c449088e 0x3dc33f884f0f7e) (w 0x12440768305127a 0xc162af819f091e 0x243233fc0b3027d 0x1efc3cc833b0236)) (q (w 0x123c24880ed109e 0x157c182891b121b 0x4fc0708778925b 0x157c182890d125a) (w 0xcec04289248ef3 0x13408a8797001a 0x124407687790236 0x1de62af8305121a)))) (q (q (q (w 0x2354496c0851215 0x994061814492af 0x185431f864f12a2 0x1d5414082230e0e) (w 0x1df40b4895710fe 0x1f8c3cd8575037e 0x1de445489210fd6 0xc1448685990b46)) (q (w 0x123407685eb0bce 0xc162af819f0922 0x18fe42785a70f11 0x71400680891249) (w 0x248c08d804d022a 0x12ec19d851303be 0x169c2d187850ef3 0x21fe04483668efb))) (q (q (w 0x243414a804d038a 0x169425d851303be 0x1df43df833b0f0e 0x18fc24784910abe) (w 0x248e076848d060a 0x2c06d88b70389 0x112422383bf075a 0x12ec28981df1246)) (q (w 0x1e1c19d82950b4a 0x18fc3be87bf121a 0x1234076855f060a 0x2262182c48f0922) (w 0x11241d58367010a 0xd9a3bec0ed0676 0x24960068923810a 0xcec3be804d022a)))))))) (q (q (q (q (q (q (q (w 0x124407687bf0fb6 0x1f2a4a8c48f060a 0x3b44a8859f0ef2 0xc1449884bf0922) (w 0x167c3f44779891e 0xc143bc87e9909e 0x12ec28c4305891a 0x13323bcc7cb0676)) (q (w 0x1b0c3bd895182d2 0xb9c01586150406 0x2142e9836b0e2a 0x23343b4800d056e) (w 0x45408681190896 0x146c22484410236 0x146428b84ad0ade 0x167c3ef87bf0676))) (q (q (w 0x62425f87e90ef2 0x123407685e71262 0x1b0e182848f0922 0x111c38a844b0b99) (w 0x226437781150c2a 0xdac11580850ad2 0x169426983d70f0e 0x12b425d851b097e)) (q (w 0x243419d85190a2e 0x3b42f387df0f7e 0x157c182848f0922 0x1c2436443d78d86) (w 0x112c2e687170c16 0x146c2f383a9088a 0x15d42d3889d0a2a 0x234424885990f9a)))) (q (q (q (w 0x168c25d85190676 0x3b4182855f07ae 0x20e409f43a98d86 0x168c25d85190752) (w 0x3b4182855f07ae 0xd0449781450d86 0x157c2d184bb0a32 0xf5c07683050d86)) (q (w 0x1b2641487148753 0xadc4a787698536 0x4343cb87670456 0x15d41d480f70236) (w 0xcec44e88d10f9a 0x16642d184bb0a32 0x3b42f583d70b4e 0x1b0c2af83050922))) (q (q (w 0x1d5448f886c8753 0x1c242b58223071a 0x1c5c30a860b0dde 0x1fac2ba85e70e2a) (w 0x255c3cd822b0b32 0x2140a143d7891a 0x1dac083800d0ddf 0x255c3cd83d7129e)) (q (w 0x24bc2cc87eb0aea 0xcfc497813f091a 0x12ec28a851906aa 0x22a4490863f0b46) (w 0x1b0c2af83a9109e 0xc16076848d060a 0xdaa1d4c21f102d 0x3744978895067e))))) (q (q (q (q (w 0xf5e1ae83ed01c2 0x1b0e026804f0a31 0x1db415b87690ba1 0x8ac006810711fa) (w 0x17ac2f388d50f3a 0x242c3b4c0f70ff2 0x4fc2d184bb0d86 0x1fdc2ba80ed07ae)) (q (w 0x167c3fa87f90b32 0x248418285a70f16 0x1b0c3b48085109e 0x1fd42ba83d7027e) (w 0x167c3c587f70976 0x24842d385990b46 0xc143fc80ed109e 0xfbc012893487af))) (q (q (w 0x226c2cc87f70c1e 0x110419d83390f86 0x17442b5844b071a 0x183438387150de6) (w 0xa6c32e86610c2a 0x3b42f585e70456 0x183e1eb83050ff2 0x167c44d86ef0f85)) (q (w 0x183e182860f0fea 0x226c3e1833b1245 0xf5c18280ed0b4e 0x1f0c19d836a8cbb) (w 0x4e407080291136 0x45408c800d01da 0xd9a330c30507ae 0x226c3e187698676)))) (q (q (q (w 0x1de618283d701da 0x167c3fb85750fe9 0x2143bc477b8b32 0x183c3bd889b0f86) (w 0xadc32e878b0cc2 0x4643ce876d001a 0x1fe408d8115021a 0x183e07b83d7060a)) (q (w 0x183c32ec92f027d 0x12402585188cc3 0x167c25d86610edb 0x1122330c0ed0b46) (w 0xcec44c87798cfe 0x198444d87c3010a 0x183c1eb830501da 0xeb43be87c28cc3))) (q (q (w 0x5141f580b31136 0x111c1df8661060a 0x1dee1eb860f0892 0xcec497889b0f85) (w 0x19840a2877b0682 0x3b418283d70c1e 0x1f0c24787be81db 0x226c427833b060b)) (q (w 0x183e1c587c887af 0x1972330c4df124d 0x14523bdc3d70682 0x156c3f3477d8a5a) (w 0x7c426e84df040a 0x183438386430b72 0x183632786530c2a 0x1dec490833f0cb9)))))) (q (q (q (q (q (w 0x15cc2ed464387ae 0x2dc48e87548c9f 0x18fc3f5800d0502 0xcec19b808506c2) (w 0x190c02783d70b32 0x3d2329c7b1091a 0x343a8801b081a 0x227c19c81150502)) (q (w 0x50c3298921113a 0xf5c2cc85a7125e 0x1ec42488643009e 0xfc4306465384ee) (w 0x2dc11583ef04c2 0x235400681690f36 0x1fa43f587e3082a 0xcec04283610c7e))) (q (q (w 0x168c2cc85eb0bce 0x24bc0a180610ca6 0x13c3d8848d0922 0x12443d583d70c86) (w 0xab42ef43d78f62 0x14b42ed44158ae6 0x1e2c2cd87f68c1b 0x166c2cc87868c87)) (q (w 0x1f742d387928ca7 0x194e321848f0ca6 0x71432ec0830019 0x24bc09f811b022a) (w 0x144c29a89350092 0x167c2d184bb0a32 0x165c2ca84ba8ef7 0x16842d284ba8f93)))) (q (q (q (w 0x22446a81c4902f 0x1344978143010a 0x4fc03f892e9053 0x146449088290282) (w 0x167c25d85130a6a 0x3b41eb884f0b46 0x227e23988b29053 0x229c22448a98882)) (q (w 0xc1217fc3e905fe 0x17ac4a543059136 0x2336014800c9167 0xdac468c77b0609) (w 0x50c08c8115119a 0x20a41eb80ed0282 0xf5c46880ec9217 0x4543bc48d19052))) (q (q (w 0x2143bd88990ef3 0x20a41eb80ed11a2 0x164c42d43d79216 0x146c327477b82b6) (w 0xb0c11f48298ace 0x111244cc9470552 0x1bb436d48d1823a 0x176a331c6631217)) (q (w 0x7fa486c5e104ae 0x7fa48ec1dd03c2 0x9c0bf491f8316 0x249e0ff82030316) (w 0x1e444a5c04d0405 0x11dc17f82e4929f 0xd9c490844108e6 0x164a1f4c3e901da))))) (q (q (q (q (w 0x255e2f085db04ae 0x10f4171895986aa 0xf5c0768921068a 0x256e027859f0b32) (w 0xd1c171835312b1 0x167c2cc83d701da 0x256c181800c92b3 0xfa40278959022a)) (q (w 0xa6a181c3ed028a 0x6a428543e98456 0x142c331829c87db 0x13c49a89588cc7) (w 0x18fe246863e92b3 0x1b5a4acc9590281 0x2576328895b8e32 0x257e0a283eb0891))) (q (q (w 0x25641b589351241 0xd9c18243038606 0x23340a149358606 0x213c182833d0c6a) (w 0xc141b489350606 0x10f40a048cd8606 0xc0c4278935119a 0x167425c85708607)) (q (w 0x24d6067800c919b 0x12bc286495981a6 0xf4c257823a92c3 0x1bcc38686d892c7) (w 0x25962b385070de7 0x1784190838d0a36 0x6724b3c447088a 0x5a430d419d8636)))) (q (q (q (w 0x194c1e9823b12c6 0x228c1eb87d70fa6 0x21400681151136 0x213c181830500fe) (w 0x159c379850c8477 0x194e30982988c37 0x1e1c111822b1255 0x186c25787d50b4a)) (q (w 0x2e43ed83cf0352 0x1114190838d0756 0x228c2f585e7088e 0xf5c3eb87d31136) (w 0x1fc042800d022a 0x8ec4278303060a 0x1bce27985548c37 0x4fa495c38b0fb2))) (q (q (w 0x180418249698bfa 0x250a300c84f0606 0xa040b487070e3e 0x1f5430087870446) (w 0x186c44f85d91256 0x18407685e7055a 0xf5c3eb889b1146 0x3408a80790e6e)) (q (w 0xc0c182807f010a 0x18063e9823b109e 0x13cc30dc4bd09b5 0x5a43ea859d05f6) (w 0x18543ec894302be 0x88c14087070716 0x226c45180610bce 0x3408a83d70fae))))))) (q (q (q (q (q (q (w 0x1cdc3e9807f010a 0x8ec181830500f2 0x88e076884f113e 0x88c38fc9690f0d) (w 0x1fc042800d022a 0x88e1818305109e 0x14f425788ff0fa9 0x5640ad89670066)) (q (w 0x164c3ed82e5084a 0x177c1b083ab074e 0x88c22384450bc2 0x1f5c11d85ab0c02) (w 0x454447807907ae 0xc0c03f8085001a 0x39c182884f01da 0x13cc0af84da8447))) (q (q (w 0xf3c172853d128a 0x176c05c83a703ce 0x1841eb84450bbe 0x223c44d83031146) (w 0xc1442780ed022a 0xcc0c784da8477 0x109449488ff09e6 0x3b411d8473113e)) (q (w 0x1fc042800d0fae 0x1e439b80e7109e 0x165c2b98303060a 0x12f43e982231262) (w 0x1e1c14083d70b3a 0x63e1e987d50b4a 0xd8417d889f088d 0x45407687d5031e)))) (q (q (q (w 0xc1403f8085001a 0x213a0c7c84f0606 0x1fc042800d0ef2 0x1b5a11dc303060a) (w 0x24641e743d3901a 0x1f4c44d88a30352 0x3408a83d70fae 0xc0c182807f010a)) (q (w 0xea446643cf909e 0xeac14081691166 0x258c25787db0312 0x228c42780610bd6) (w 0x341eb87d71136 0xc0c182807f010a 0xf3c0c782230ae6 0x1904459871e8313))) (q (q (w 0x62428686d70c16 0x63c11d8321079e 0x228c1eb87d700c2 0x21400681151136) (w 0x213c181830500fe 0x63e08a88c28313 0xc1403f8085001a 0x6243a9884f0606)) (q (w 0x1e6a111c91b0313 0x1234111811511aa 0x235409f423b8012 0x374004823b0f3a) (w 0x1fc48b40dd8312 0x169c44c423b913a 0x12443ce43058b3e 0x11c03f83050f2e))))) (q (q (q (q (w 0xc0c1eb80ed001a 0xf3e08d82aa8753 0x21444a848d1121 0x1e5a212c92106ba) (w 0x1e741d48491010a 0x46c18243a98606 0xf5c07684250752 0x7ac48d83058606)) (q (w 0x37418243a98312 0x1e7206ec18903d6 0x454089879b091a 0x67c0d480dc8c03) (w 0x3408a822281bb 0x1f943e3807f010a 0x3743f8848d0922 0x1f8a06ec30307ae))) (q (q (w 0x1e2a36bc7ef091a 0x12343f4463f8c7e 0x182c32f893d0fea 0x1b5c31f88b30c82) (w 0x18411180f7022a 0x167c2d185a70606 0xea2111c0dd0312 0x1782111c2230c02)) (q (w 0x77c3bd83a98792 0x88c0e481dd10b6 0x16641eb80ed0016 0x3b60f581890b3e) (w 0x46c4a3815b047d 0x169c02481cd0392 0x12443e241cd8b3e 0x182c32088b30fde)))) (q (q (q (w 0x88e439893d0cbe 0x88c300c0f7027d 0x18400680e1010a 0x169c11d859f0b46) (w 0xc0c21281cd060a 0x4fa0e6c1eb07ae 0x11c025844907d6 0x3b421281cd0606)) (q (w 0x3760c4830301ba 0x3b633887110d21 0xa4c24684910579 0xc0c1eb818901ba) (w 0x62626e84c681bb 0x37606e83cd1141 0x12920e6c7110d05 0xcec224422388de))) (q (q (w 0xa4e04288488477 0x1eda15ec31b0141 0x2243bb43038ab6 0x111c05b88a4860b) (w 0xd8c3d543d78882 0x1eda1f5c7ad092e 0x109628d851d0aaa 0x512305c2810f75)) (q (w 0xdf43db463f887e 0x197e38686c68c83 0x1d92341c46d05c9 0xf141724691856e) (w 0x1eac04288968d8f 0x1cca386c3670daf 0x1de63db871f86fa 0x15542ac819709f9)))))) (q (q (q (q (q (w 0x102420782e48ef7 0x1f5e20e82e48f0f 0x23ca3edc31505c9 0x50c1b082df05c6) (w 0x20363c384aa8fd3 0x1ebc24987ad0fd2 0x213e3c383ee8fd3 0x4fa1ecc51b07b1)) (q (w 0x37425487e9087a 0x94453813e8fd3 0x1eac24a87af0286 0x10e442748738fd2) (w 0x1292447c4a906a6 0x21cc44743e387c6 0x125c3d887af0f5a 0x1fa43d58491092a))) (q (q (w 0x21ce3c384a48fd3 0x1e52447c5190f69 0xf8c22048918352 0x3743f483eb0fd2) (w 0x1eac3f4836287c7 0xf8c3d78495112b 0x213c21d813e87c7 0x12543d887af08da)) (q (w 0xfac1f188950922 0x11ac34143e38fd2 0x1ebc3d682ff07d7 0xf8c3f48495092e) (w 0x12461f284aa85ff 0xadc341c2a70f29 0xfec2db484f855a 0x4fa44bc575112b)))) (q (q (q (w 0xd9c01284910fa2 0xf8c3f482ff0f56 0xd9c01283d685ff 0x125c24987ab0f5e) (w 0xbfc25283e50f5a 0xbfe06e83e30fd2 0xf8e3d984af0f69 0x1ec21f2c8290a0d)) (q (w 0x7041014491894a 0xf9c25580dc8fa3 0x10f425443e785fe 0x1eb424987af1142) (w 0x242c28547e987ce 0x174c0d4871b1053 0x2c44a6884f0f2a 0x109404483051072))) (q (q (w 0x12ac18a831906d2 0x1ed419082ff0bce 0x123c42e844b0676 0x1eac19a846b05ca) (w 0x22842388765092e 0x124c3d787e9088a 0x24ca212c3e70f5a 0x109405980e50dae)) (q (w 0xbfc19e89590bfa 0x124c3d784970f56 0x1c32212c3e70f5a 0x125c3d582ff0166) (w 0x11ae21283e70f5a 0x229c09c802906c9 0x4e423584488273 0x1ebc24b87ab05fe))))) (q (q (q (q (w 0x10941f387ad0926 0xbfe044836a8273 0xf9e30a87150ba5 0xb7400289530ce1) (w 0x8841148954884b 0x179e036814088d7 0x178230ac0af0285 0xf1c2ed4671855a)) (q (w 0x1c6e18c84aa8e1b 0xd8a3f4c5f30f79 0x1c742db48398676 0x213e2ba871d8bda) (w 0x1c82413c8270945 0x17b421888998d46 0x12342f984511137 0x167c2d184ba913b))) (q (q (w 0xc8c19584249143 0xcae0f385da8647 0x1114220804f0689 0x22ce1ac853e9147) (w 0x1a82466c11b054d 0x16ca1f3c43107ce 0x156a350c4dd0ae6 0xe3c21248f389e2)) (q (w 0x106417243998732 0x105c3eb48ff883e 0x1b6c37686a68faf 0xca436dc50d0862) (w 0x27400d80369243 0x247c10140a18142 0x20ee027883a923f 0x21e621988790945)))) (q (q (q (w 0xcc4303866d0d0d 0x14cc2894687800a 0x1b409d4929866e 0x1846308869a9257) (w 0x1a5e34b881f0945 0x207e33d837305b9 0x1c9e2f687270d35 0x209a390c7210bd9)) (q (w 0x77c0e2493188c6 0x1c5c38c8720927b 0x209a38cc5cd0e2f 0x19ec16e494388a2) (w 0x251603f81448cf7 0x1a6a4a3c07106cd 0x184c394494d8d6e 0xa7e2f6829f12a7))) (q (q (w 0x19624b1c3f10955 0x98c39486598cde 0x31c14089678bda 0x25b615b829a92d7) (w 0x12924b7c0290285 0x248c183497187e2 0x137c263497386c6 0x25de190851892eb)) (q (w 0xd9a33ac67505b9 0x16242ed497980f2 0x25f640c851692f7 0xb724bfc33712e5) (w 0x1c942f646798cf2 0x13340c184ee8e4b 0x3b416e4981898e 0x260e26e855481db))))))))) (q (q (q (q (q (q (q (q (w 0x1122354c6b70d51 0x254c2f64985823e 0x1554365818892a7 0xd0a34dc69b0d6e) (w 0x1ade28a851300a2 0x25f24a9c9530535 0x2264219497d867e 0xf1425548998bda)) (q (w 0x13742ab49878952 0x262e27885549313 0x4d2410c5f51041 0x1f43e8405b80b6) (w 0x1f462fa8858826b 0x250a193c07f064d 0x123443c4859891a 0x1816302800490f3))) (q (q (w 0x12303c6070009 0x18ac0aa40058bfe 0x18ae31681548bff 0x552316c62f02a9) (w 0x18cc0aa462f8c62 0x76631e81d882ab 0xb72318c67305b9 0x1ca42f642dd8cee)) (q (w 0x76637681d88bdb 0x1aea311c66f0c45 0x1c4433e46338e22 0x188638886208c7b) (w 0x1bea31cc7110c71 0x1c4c002466f8e26 0x18ae389862a800b 0x1bf2318c7130c61)))) (q (q (q (w 0x1c1431646738e0a 0x19d638286748c5b 0x1b4233bc6e90d79 0x1ba4317467d8dd2) (w 0xb7637482dc8c5f 0x18a230ec6ad0c39 0x1ab430246298d5a 0x19e635686788c0b)) (q (w 0x181a326c66d0c99 0x64426846078cda 0x19b616a890489a3 0xeda356c5f310b1) (w 0x1a8c34443b78112 0x55c27e855a8d13 0x25b235dc53f03ca 0x120425446bd81fe))) (q (q (w 0x1ba635187208da3 0x1562376c3291135 0x139441646fb86b2 0x2dc4a446fd89c6) (w 0xcd44b947058016 0x1c4e458835e8e23 0xd1a394c5370ef5 0x21661b483630096)) (q (w 0x15542ad81e50a7d 0x174c43b84348a7f 0x226e15b845b01fe 0x722458c6070d81) (w 0x1a2421b49058092 0x25b600481209287 0x11124c6c6e90869 0x17424c7c0f7071a))))) (q (q (q (q (w 0xe741914991916a 0x1a2634484309327 0x10ca43bc8770865 0x17424cac6f70d52) (w 0x21de15b80ff10ee 0xda24c8c9910e41 0x12c0038997860e 0x25cc4cdc3471333)) (q (w 0x1af42b18432933b 0xf042ef499f8ba2 0x268606383dc8783 0x1b4a4d1c0230019) (w 0x181c36a49a58cf2 0x22c645884b0934f 0xf6c283890b0d31 0xe5c19482ed095e))) (q (q (w 0x26ae03981429353 0x249621f883b1249 0x21da4d6c0df0285 0x1494416487788b6) (w 0x16342ed45258a4e 0x116c07f899e8a4f 0x95e12b85e0933f 0x144a4d7c9070d49)) (q (w 0xbbc21249b186a6 0x10960c384ea85df 0x26ce242848705c9 0x7842f049b58bc2) (w 0x1b9a4dcc559136f 0xf1438646e78c12 0x17324ddc9570e1b 0x75c29449bd8a3a)))) (q (q (q (w 0x1dea294c5cd0ba2 0xc5c2aa49bf8b46 0x16e412385849383 0x14dc45149c38b66) (w 0x29c1cf49c58a5a 0x11121cfc3db07be 0x10942db49c7821a 0x1aac23444258b66)) (q (w 0x1b9429444698cea 0x15d44de45298cf2 0xaac16381c88d57 0xaa4126823e8dcb) (w 0x217a4e4c2ab137b 0x87c13149cb8632 0x44415449cd8cb2 0x34400641118386))) (q (q (w 0x2dc1d640d181b2 0xbb41ed40d9888e 0x1c1605c8704939f 0x137448449d1875a) (w 0xd142234909840a 0xeb400580b713a7 0x13cc25d49d59146 0x275e296885f0d6e)) (q (w 0xb924ecc2c702b9 0x6ba23ac47908ea 0x217a0d7c62d0c76 0x1840a0447989ee) (w 0x18ee29b85da8c5b 0x111c1c6832107c9 0x14bc28943e5888a 0x277627b82e493b7)))))) (q (q (q (q (q (w 0x102e209840b05c9 0x106e211841b05c9 0x178206cc0d90881 0x177a211c535058e) (w 0x8fa4efc58f0586 0x278615282a9016a 0x278e39189070acd 0x17824f2c1930ab5)) (q (w 0x217a4f3c535059a 0x76c10d49e989ba 0x264e1c9899293d7 0x1c9c4e7c397139d) (w 0x27b610b855c8e4f 0x25ea4f7c5390bb9 0xe9444f82e50a6e 0x267e15b899e874b))) (q (q (w 0x25ca4f8c0790281 0x131a4f9c363062a 0xcc24fac2e7095e 0x161a0e6c8bd039a) (w 0xcc62b3856d048a 0xb924d0c3f91341 0x572293c89f0a4e 0x11d422349f78586)) (q (w 0xf6c00b82f693f3 0x14cc4ab42f787ba 0xd44294453385ca 0x206428c45298b9a) (w 0x276e19b89da93f7 0x20dc22380b71249 0x1c2c25149258676 0x122617084888e17)))) (q (q (q (w 0x27f627281650991 0x217a4ffc56304c5 0xb9c26344cf899e 0x1c042c14a018a8e) (w 0xd4c3634a038cf2 0x9241dc8a02940b 0xcfe19f8366940f 0x281e2e98a070b99)) (q (w 0xb924bfc2df12fd 0x282629689cb0e1a 0x50235dc3550d75 0x1aec3bd4a0b9076) (w 0x283629685588d77 0x1c02419c8330b71 0x112c49247018cf2 0x28461d38444941f))) (q (q (w 0xda2509c1ad0a19 0x253437b4a1580f2 0x28661738a14942f 0x286e171853712ad) (w 0xda250ec2e30a79 0xe5c1ee42fd85fa 0x2886083813c943f 0x1982511c39707b5)) (q (w 0x23841f046619046 0x199414e4a258862 0x14ce44585328ccb 0x2162513c41d11d5) (w 0x28a616f83151396 0x914118864d0cf5 0x193651484aa848b 0xa72513ca270955))))) (q (q (q (q (w 0xef44514a2b8c26 0x17042aa48a385ca 0x1772516c5370bb6 0x3540a14a2f83ca) (w 0xe5412d82309463 0x192c25885670ad2 0x149430485ff0d82 0x16042bf85248463)) (q (w 0x13a4273823084b7 0x208415d82b9056e 0x1aac2e685b70b66 0x206c2f485750ba2) (w 0x207435888b50d5e 0x3fc21942318d66 0xaee083800c8573 0xaaa273c37b0f15))) (q (q (w 0x13400644e9837e 0x192e15b85d28a4b 0x1122358c1c30555 0x934155481b8236) (w 0x114c43c4a338552 0x28d610881fe90f3 0x80a51bc08106d5 0x177a51cc91f02fe)) (q (w 0xe5c4714a3b849a 0x2dc22048e39446 0x72c0fd4a3d888e 0x29060448368947f) (w 0x16a2273c4e70e5d 0x273a521c4b90ae2 0xf6a389c2ed0e26 0x2902470c43711c2)))) (q (q (q (w 0xd541a14a458056 0x28e2523c5190a2a 0x270a366c0890d9a 0xd4c3ed47018e02) (w 0x5fa3edc36706d2 0x2ac09b44d989b2 0x2d415241378266 0x7842ac49c38552)) (q (w 0x19b607f866c9493 0x111217dc2fb05c9 0x187c2b34a4b913e 0x2c4010800c949b) (w 0x29461088558949f 0xb42529c64703dd 0x2c40064a55849a 0x2966028887e94af))) (q (q (w 0x1cea52dc5230b9d 0x6f44e44a5d86fa 0xc040288a3894bf 0x26b2180c36906ce) (w 0x24f42894a61810a 0xf4c285493d8a32 0x299617384cc94c7 0x2552533c1190281)) (q (w 0x15aa0b1c16b02c6 0x146c28b4a698456 0x82c2b54a6b8642 0x29be32381ec94db) (w 0x1502538c22b04c1 0x6540794a7383ce 0x454059814494eb 0x43423d844694ef))))))) (q (q (q (q (q (q (w 0x1b9637282a694f3 0x26141d683bf088d 0x173a53dc33d130b 0xefc1d649399272) (w 0x14fc18b836894fb 0x11cc1e08a4a8a7f 0xac414c43c185c2 0x2402158c2d30442)) (q (w 0x12bc2844901810a 0x261c3ed4a7f8352 0xc1a3edc4a90956 0xc541834a81862e) (w 0x2a1627b85549507 0x2a1e28a83550a31 0x1ec4544c3790f55 0x191632281f29517))) (q (q (w 0x22ba46dc8db0f05 0x1ab43d748af82d2 0x139e2738784951b 0x1dc640589310ee1) (w 0x111a498ca8b0f6d 0x4fa547c33908da 0x118c2514a918216 0x2a5629885149527)) (q (w 0x2a1c28a8a730551 0x194e32985ec94e7 0x34c54bc0830285 0x7ec02389a29533) (w 0xdec39849a383fe 0x45c1544a9b8f2e 0xaa44e189a2953b 0xeba550c1b3153f)))) (q (q (q (w 0x164a1d7c43b077e 0x178421dc5dd0792 0x17a449c85b49547 0x2a960d9815c9273) (w 0x1ec2553c37d0f55 0x137c49c4aa98716 0x15643db49398a3a 0x16843dc85751272)) (q (w 0x7843dd82ad0f66 0x1ec249cc15d03ce 0xa1c49c4aab86f6 0x230249cc25104ee) (w 0x236c3c182d31532 0x20c48e49399272 0x2ab40bf81fa955b 0x236c0ae81dd03c2))) (q (q (w 0x94449c8289051a 0x8443bc88dc9273 0x2a940fd8203041e 0xb4c3ca88db02ba) (w 0x20c463420f8f06 0x236c0fd8201037a 0x64c3c182d30f2a 0x33c0898144918f)) (q (w 0x6f4424800c955b 0x1e0c16987950406 0x1f432e4aaf91b6 0x2abe46d8aaf1563) (w 0x92c5578113054d 0xb4c3ca88c7041e 0x4fa107c9390f06 0x24e610788c781aa))))) (q (q (q (q (w 0x1ee41cb857510ed 0x1ebc2d385a10f5a 0x41c08a87950eca 0x17ac2f489390226) (w 0x21de10782890f76 0xb543bb8ab1129d 0x26542b349398f2a 0x1ebc3b2839708b6)) (q (w 0x3dc49c811b0216 0x15d4257813f0bd6 0x169c2d087ad0f72 0x51249cc0d509fe) (w 0xdec3d549959562 0x1ccc559c7b1155f 0x1eec43b8938956b 0x83e3d9820f0512))) (q (q (w 0x236c43bca9902fd 0x16da49cc20f031a 0x9b449c470b8e16 0xfdc3d6420f841e) (w 0x2ade1bd87329273 0xb4c12582510d05 0xa9a341c783051e 0xb543ca82ab03ba)) (q (w 0x9a40bb815d0eee 0x2ae60c68683050a 0x6341258269051d 0x5e416988c084d3) (w 0x1e52460c8db0f06 0x5ec3bb88d505aa 0x23543ca417b82ee 0x236c3c1817905a6)))) (q (q (q (w 0x2304107417b82f6 0x23041448ab89183 0x1e52460c20f02f6 0x16941074ab9909a) (w 0x2af64628ab09577 0x1e5455d8abf91b6 0xb4c2d287829577 0x83e1078abb1583)) (q (w 0x80c16981bd0f29 0x33c46d8783001a 0x83c0a180d501a6 0x79c152420f9182) (w 0x6ec40b826b0a2a 0x2aa655487329183 0xa1c3ca88c102b9 0x1ddc46d82d5050a))) (q (q (w 0x1eba460c20f0f6a 0x2b0e22d8abb831e 0x2b163d982ed0f59 0x1e52563c59d0b3e) (w 0xb4c0db891d0552 0xa2c146878302ba 0x2adc3d54ac98512 0xb4c1428782956f)) (q (w 0x64c565c79502ba 0x80c10081bf036e 0x1ebc5618434959b 0x41c08a86a90eca) (w 0x13c264800d0d96 0x145c26f84ad0642 0x8440f287b70a2a 0x17ac142817502ba)))))) (q (q (q (q (q (w 0x57c07b820f0f6a 0x4fc0bd87b3031a 0x1e52561c8c103ea 0xa3c1698251054a) (w 0x23040fa8ac30f06 0x2b0e13487bb031a 0x2b2e0df81b71595 0x5ec561828910ed)) (q (w 0x63456581ff027e 0x230410787b5159a 0x21de1c587b682f7 0xa1c5658817148d) (w 0x45446482d30f06 0x224041807d1562 0x1ed4460813f02f6 0x2b24341417b841e))) (q (q (w 0x1e540c688d51183 0x1e0c55882d3159a 0x35406980cf11b6 0x5ee10787b502f6) (w 0x83e566818d1181 0xa942ee8589047d 0xa2c0ae82c703ca 0x2b0e12882a49183)) (q (w 0x44c4608269051e 0x1e0c1698795041e 0x2b2c0ff817b0f7a 0x2b341368acd031a) (w 0x2a9c52887b6841f 0xa14143815d0a6a 0x1ccc044817b0f7a 0x7ea134c20f00ee)))) (q (q (q (w 0x574460c193031a 0x6fc4e18251058e 0x9a43c182d30f2a 0x5ec3de820f1562) (w 0x14d421d8422841f 0xb1c1528239058e 0xa1c3ca815d0376 0x236c16a82850512)) (q (w 0x5ec3de820f0eee 0xf242d08592841f 0xb1c14485e10bba 0xa1c0ae817b0f7a) (w 0x9ac1524239850a 0x1ef4163823903be 0xa14143815d02f6 0x2ac44a789948473))) (q (q (w 0xd7c07b894284d3 0x17ac194839709c2 0x1ee43d982ed1576 0x169c2d085a50f5a) (w 0x1e4403080890f56 0x83c3da82690016 0x1e5416a877701aa 0x2a92107c26d0472)) (q (w 0x8e610182010326 0x2a94134c2c713c1 0x9ae11c818d02ba 0xa2c3418a9911a9) (w 0xb4c3ca88db02b2 0x9aa136c20f0f06 0x5ec3de826d157a 0x1e0c169879511b6))))) (q (q (q (q (w 0x2afc3ca426b841e 0x7fa136c78305a6 0x2a941638589145e 0x8e40c6815d051e) (w 0x1a0c42488d48473 0x9b411c81590516 0xb4c3ca88db04d6 0x5ec3de820f0f06)) (q (w 0x83e1d4859282f7 0x294211cc0770e3d 0x20c0a2426b8a72 0x6cc48e82a884db) (w 0x92e1258ac2850f 0x183a107c20f0b21 0x114c3ba428986f6 0x45c54d428f88a2))) (q (q (w 0x340898a9a8753 0xe2c39843a98752 0x10ee194889a8847 0x1d2229ac5e910f1) (w 0x1d522c8c773080a 0x1e0a307c7eb080a 0x1a0e3ca82d385a6 0x1cc63ce84530ec5)) (q (w 0x12ca3bac52d0aad 0x23aa424c6090d82 0x50243cc4ab081e 0x41c48d489b929e) (w 0x246e089891a9287 0x1d024caca890f6d 0x2ac449d4a2f86f2 0xdec36b493b9236)))) (q (q (q (w 0x2a9e08d82a8954b 0xd7a55dca570289 0x1cfa344c5eb0d12 0x118c3f6473f86f6) (w 0x1f02147c28f0ed6 0x15d43a1476b86f6 0x12415447438e8e 0xaaa55ec1170282)) (q (w 0x293c1534ac3847e 0x16242ee4a4f8282 0x1a5e34b8a1e8b13 0x1cba527cabd149d) (w 0x2a643a74abd80ca 0xd6429e4ac991b6 0xc6018809e8a7b 0x502565c8d50281))) (q (q (w 0x2ab40068acd822e 0x8d41514abf957e 0x2b4652b813e959f 0x2afe5648abf0e9d) (w 0x1cca564c1130281 0x2ac40a0487790ee 0x2b560858ad391b6 0x1ec256bc1bf148d)) (q (w 0x112c2298ad98952 0x2b764b187b095b7 0x287c56fcac70f71 0x2b72570c5eb07be) (w 0x1a9432b8ae107f2 0x3dc55f85eb086a 0xda43d58adb0652 0x2afc06381430052)))))))) (q (q (q (q (q (q (q (w 0x24ec3d6811b0f5e 0x20fa56dc8db0f06 0x3456d87b51002 0x2b5446d8ab10eca) (w 0x20fa400cad3022e 0x20c1014ad3804e 0x290e2ce8a4295ab 0x1fce3e18a5d0fe5)) (q (w 0xa261448a2f0e69 0x2b2440047358fe6 0x2c33f890e8fe7 0x222c18c819c945f) (w 0x289c25484ab0522 0x7e40ae837b0f62 0xaac16382c303ee 0x44c55f80e7054e))) (q (q (w 0x1dc39988dd1002 0x122a0cec8db0fe6 0x1ee2148c2df05c2 0x22cc254448b8ae2) (w 0x1ec41be87b70ab2 0x6fc0d981f706f6 0x237440081130556 0x236c3f980770e66)) (q (w 0x20040898919033a 0x1fce14788fc833b 0x177a148c2910951 0x2a5229ec5dd0a7a) (w 0x1240e54801836e 0x6340ab88c10402 0x137c2a8418d8326 0x14b412b860c8327)))) (q (q (q (w 0x22ce27b855c84af 0x17722abc4f10aad 0x1772460c58f0586 0xca421a48fd8a5a) (w 0x293652684c694bb 0x142255fc2cb0bbd 0x1fa43d84ac98352 0x12bc41887248fd3)) (q (w 0xb5407f898c9063 0xfdc1fd875685ab 0x1d7c1fc87f6931b 0x10143a9498d931a) (w 0x187c2b647538fa6 0xbfc3d5461f898e 0x19062ac864085ff 0x1d4e4c687530fb9))) (q (q (w 0x1f763a883f90f7d 0x1eea56dc04903f5 0x24e62cd85a71272 0x12ac14a86830f62) (w 0x204180468387e2 0x2b6e56d82008603 0x15b256ec8ff0955 0x285e1cb8a1f142e)) (q (w 0x6460cb81910401 0xd9a29fc2df0a7d 0x172570c2df068e 0x11c42544ae3808a) (w 0x2b9e069800c95cb 0x13621d7c0b7075d 0x17bc33344d98056 0x287e2498a1e8ccf))))) (q (q (q (q (w 0x273a574c0d31355 0x16644df49cf892a 0x1c9e24a8726937f 0x28ba180c0070601) (w 0x17d441a4a2f822a 0x213e2f7884e906b 0x1c42490c4951241 0x124c470471185be)) (q (w 0x28962498a2491c3 0x288a4d0c48f1341 0x17d43554a238926 0x297e0058a5e8d57) (w 0x275a376c4950dd9 0x124c47149d785be 0x1c4e24b871291c7 0x14d224bc4971351))) (q (q (w 0x112c2224535872e 0x2bae25784c89353 0x1d1a4b6c00712d9 0x1d9a576c7cf06f6) (w 0x72a577c72d06f6 0x14440288af183be 0x2bce044887f03fe 0x2bc257ac59b09f9)) (q (w 0x512578c1fb15b6 0x23ec27e4af784e6 0x10c04e4af98956 0x1dc0ff81df0396) (w 0x5c40bb8af48087 0x1c6c16982951572 0x10c399837b0f62 0x15645798af10f56)))) (q (q (q (w 0x10e14a8ab90ab6 0x1dc27e831d013d 0x29043d5837b0e66 0x77e0bb817109a2) (w 0x8040448077156d 0xadc23341df83be 0x273c2e785cd0722 0x1c2434988b507b6)) (q (w 0x15d417685b30e0e 0xddc3d987b90f5a 0x16942d085a706e2 0x17a410080770e66) (w 0x146c16986830bd6 0x14b43de8af30f56 0x10c14a8ab90ab2 0xc7617684ca8087))) (q (q (w 0x10c0bb817115f1 0x2ae416981df0f62 0x166c3dd84dd052a 0x1c4a021c2d30ab6) (w 0xbb440141df8652 0x16940be43918f9e 0x166c169417d82b2 0x134608384e088cf)) (q (w 0xc1a384c5a70f59 0x1441b3471395c2 0x7fc0ba85248e37 0x2bc605a8ab10402) (w 0xd9c173832111c1 0xa5455c87ab1482 0xb4c2d087b9072e 0x23bc4e74af38d06)))))) (q (q (q (q (q (w 0x7e457948ef85da 0x1ebc14a8ab90f5a 0x23bc3d5808903fe 0x57c0ba88a70f5e) (w 0x169c3d680f70d06 0x16843dc82951572 0xb4c2d287b309be 0x119c3dd80430f6e)) (q (w 0x1ebc45689ce91df 0x9dc08a87ab0b72 0x80413a8ab10112 0x1ecc3dc84df11de) (w 0x1a0c2f485a50b42 0x169c3d68af10f76 0x2ae423380430f6e 0x1d92477c2d3052a))) (q (q (w 0x1344d14af18292 0x37c06d800d1347 0xa5455c82d311de 0x17ae2f588f091df) (w 0x17ac17382ed05fd 0x5dc02887b309be 0x3410081ff02be 0x38c06d87ad1562)) (q (w 0xb4c34180c301be 0x1edc3dd82951572 0x5140bbc4670086 0x22dc3d5823911de) (w 0xa5455c88ef02ee 0x1f32021c0430f6e 0x1dc0a1417786f6 0x144c02881c48473)))) (q (q (q (w 0x21417e42ff8a2a 0xbcc175839888cf 0xe6618d84aa85d7 0x252a2f5c59b0f75) (w 0x1f40a1814104e6 0x2382477c84d05a6 0x26b400648f1872e 0x23c43d7494b9562)) (q (w 0xb9c19080f7022a 0x1eac520887f116e 0x36c11c873306fa 0x23bc3dc87ad1296) (w 0xb4c34185a10b4e 0x21c49948ef909a 0x24ce15b8666810f 0x150628a8a870a81))) (q (q (w 0x9ce0a182731135 0x3244dca2f1561 0x9cc06d80df0d86 0x9ce40b81430282) (w 0x10da4a5c0db0289 0xca42864af58652 0x2bee2d082d295f3 0x1ebc2d38af30f59)) (q (w 0x1eac41d800d022a 0x2bce0a080f705a6 0x116c3da82570f79 0x23c447183290896) (w 0x84c108815d0d06 0x10c42688ef0f6e 0x1a0e2d087b88087 0x1ebc3b282ed0086))))) (q (q (q (q (w 0x169c08a81070f5a 0x2b043d982d3001a 0x238e579814101ee 0x1c24021c2ed0085) (w 0x1ebc3b28afb0f72 0xb4c47181190212 0x50407b8ac10f66 0x10c3b248e395e6)) (q (w 0x3dc08a81070f5e 0x1eb42d087b909c2 0x2ac404485a70f56 0x2b043d982d311c6) (w 0x20c1394043909a 0x213416982950086 0x9ce29c85588087 0x1720dbc1b703f5))) (q (q (w 0x1ec04d42d386b6 0x213605782a686b7 0x27ba471c5390bc1 0x1e1a107c539041e) (w 0x7dc1b348ef8902 0x27be10a81fe91e3 0x287a118c2310945 0x28742c94ac187f6)) (q (w 0x2a8a2c9c53d1546 0x14522c9c59303ca 0x26a250ec54103ca 0x1c5c33349a9871a) (w 0x21a433347178bde 0x13d42ad48698946 0x2bee115826295e7 0x1e12195c32b0bbd)))) (q (q (q (w 0x214257ec7c502d2 0x7c2531c1a914c6 0xb5c0b4850707a6 0x1e943c0879f095e) (w 0x298e0218a6287a7 0x77c3cc43d387a6 0x1e843d2879f0f36 0x10c0d4866283bf)) (q (w 0x1f0c19487e08cc7 0x2b244ae826095ff 0x8ac16b84af02d2 0xd341da89a492bb) (w 0x15a4186818509de 0x1324266850d0ada 0x12bc0d4895d03da 0x1954485882f1126))) (q (q (w 0x8ac13086510416 0x209a328c2d702d2 0x1e743a685f7080a 0x52439540dd81ba) (w 0x10c53846558296 0x269653785ec92bb 0x1c92537c4830949 0x254a538c0430be2)) (q (w 0x8a413349538086 0x1fa42c788ec9603 0x29a61cb8a689607 0x1fea582c8130f6d) (w 0x7c4428878f02d2 0x2c1e28e8ac88f1f 0x10d2584c07713dd 0x117433c46658cca))))))) (q (q (q (q (q (q (w 0x293e527813e9617 0x117433d4b0d8216 0x11845854b0f88c2 0x2c2e11a82a688c3) (w 0x18220b7c01502dd 0x9ec3044b118342 0x41c4614b1384fe 0x251e19e89469187)) (q (w 0x7fa58ac0770281 0x242c2844b178382 0x2c6e19d8a3c9633 0x208a58ec1090bcd) (w 0x2c645384b1f8086 0x28ac2f64b218a3a 0x2b763688adc9457 0x10d2591c0f7116d))) (q (q (w 0x1dd2281c5d30a06 0x114c15c44f589ea 0x1dd61da85868573 0xfa2592c4f70ab5) (w 0x8ac4a943e98086 0x2ca615985fe964f 0x27ee19d89fb1279 0x1324266830d09dd)) (q (w 0x23ec1ac82e49657 0x5841304b2d8ab2 0x12d42644b2f84fe 0x10c0d486529663) (w 0x2cce3eb84aa8ca7 0x2cca236c4a908da 0x12c2240c4a90902 0x15b259ac5ff0c66)))) (q (q (q (w 0x15a23bac5690eea 0x1afc0aa84b10af2 0x154418884ec966f 0x2cb20ebc1d303ae) (w 0x79428b44ed878a 0x14ec4ee41e583b6 0xa6229dc5590ab6 0x9442ee49dd8352)) (q (w 0x12bc2b6425384a6 0x28fe56d8a3e965b 0x2ce622582ad0bc9 0x14aa59dc19710bd) (w 0x14e44c546e78dce 0x26d637989b4967b 0x12bc390895b0a19 0x2d0627d82e4967f))) (q (q (w 0x222a1f6c32907d9 0x28a44cd4b4393ae 0x2a3654687bc968b 0x7320bbc3f702ed) (w 0xe2c40541cd8082 0x5de0bb84a29017 0xa9c15581dd05a1 0x2d1e176895085a3)) (q (w 0x155a378c2190de1 0x1d125a4c1e703c2 0x5de0bb84a307ee 0x2bbe577846315d9) (w 0x11443b5417782ee 0x11444c8476b8946 0x182e305874e9323 0x238a5a5c4f90aa9))))) (q (q (q (q (w 0x112c3384b4d858e 0x2d3e1a085168ce3 0x2d463d580650e65 0x2d4e3a384510e71) (w 0x2d1a5aac2f50dc1 0xb344714b57895a 0x30606080ee91c7 0x2cc20e6c34b0399)) (q (w 0xdcc58746338c66 0x2bce10c8af2961f 0x264e21a89930865 0x5a417689030995) (w 0xc760b4831c9663 0x24aa09dc0730275 0xe5c2b64b598212 0x7841394b5b8456))) (q (q (w 0x15c10b809c96bb 0x40c302405780da 0x196c1414b5f8202 0x196e22987648507) (w 0x65c5b0c1db02b9 0x2d8e0b48aea832f 0x1f1a5b2c15f12b9 0x10143e6473f8e7e)) (q (w 0x101439547cd8ea2 0x128c3e6837b0e8a 0x1d240a6872c8f9b 0x101440846558caa) (w 0x1fcc413472d8ec2 0x118c3e747498932 0x114457647678ece 0x114439647cf8946)))) (q (q (q (w 0x1d623e7c7cf0f9a 0x42c1544b6787f2 0x1c642a385b296d3 0x1c022a3c723103a) (w 0xe141a7881d0776 0x209c39184df106a 0xbfe29682fe96d7 0x2d4c3f6860f0ed5)) (q (w 0xda2307c7cd0f9e 0xde43b3476b80e2 0x1d0c41047678946 0x1d063a2882b0e82) (w 0x1e6a3a1c1c30a31 0x11442a347318e62 0x1d6c3ae87550aea 0xf922a3c7610ebe))) (q (q (w 0x6a44b043e5895e 0x1d9c3b847458642 0x1c623adc8230d5e 0x118c2c8475d8a3a) (w 0x202c3a345918e5a 0x1d1e08488b88e5b 0x26aa3b3c06d14cd 0x15d441a477181be)) (q (w 0x37606e87a68f9f 0x2c120f4c1e905a5 0x10c14d42d383d6 0xa76021829c8537) (w 0x1af214cc0430531 0x10c42846bd8086 0xae624682b89017 0x64a415c0b11099)))))) (q (q (q (q (q (w 0x56c10741938bea 0x19960218664841f 0xa7a426c2d7115d 0x10c3c7429f8086) (w 0x5460a881d68f1f 0x28aa0ebc5f31321 0x123434b48518086 0x22be021899e8d2f)) (q (w 0x5da1d4c0430751 0x10c57d4177891e 0x22e616b8b2e891f 0x27724b0c49514b9) (w 0x124c50b49918086 0x14ee10b853a8927 0x264a0ebc48d03ad 0x12c4c2448d892a))) (q (q (w 0x1d061c58740892b 0xeb41df82e313a5 0x125400643bf921e 0x50409f84e10042) (w 0x1ba415c49938236 0x1dbe07f876e933f 0x3224ac00b0929 0x261c21349d3963a)) (q (w 0x116c3b149dd8956 0x5f413a4a178f36 0x1fcc38b417d849a 0x1fd63fb87f50ff2) (w 0xf7c50f82ed0fc5 0x1f4442b88488fc7 0x2823e8c51d160e 0x1502050c4ab057a)))) (q (q (q (w 0x8dc00641e783ce 0x11443a087e6846f 0x208c413872d0e0e 0x1e641fb879c857b) (w 0x1cb60df8a9e8a83 0x202440183911061 0xcfa3a0c80f0fbe 0xfdc3ef47998102)) (q (w 0x11942e647df8ff2 0x23c428b44658afe 0x1fe622d89328b9b 0x1faa2a0c5410f4d) (w 0x118c11847a788a6 0x200e45381408463 0x2c5a404c17115b5 0x1b4006484980de))) (q (q (w 0x1ee4118876490af 0x21dc58e87b70f7a 0x50403687328463 0x45c118814d1267) (w 0xaf2118c00d0e9e 0x1d4c144800d064e 0x29ec14742898932 0x45c58e88270eb6)) (q (w 0x1ef43e787b8851f 0xa24147800c857b 0xa2624c87530462 0x215c147c14d0e65) (w 0xa244c98acb0a8e 0x8c624c87530462 0x8c4144c11309c1 0x1ecc15e87b68463))))) (q (q (q (q (w 0x2b322a3cab9057b 0x10c3ca475b80fa 0x1d4c15e82310f9f 0xda2118c5a10932) (w 0x169c11847138e26 0x45c49588768463 0x28ac144800c9457 0x151c144c23101aa)) (q (w 0x28ae1fb87088a8f 0x8e421145478a8e 0xaf402187a301aa 0x28ac11882890a8e) (w 0x1c6038833e8463 0x196a118c5a10461 0x1eb40068697163a 0xa2606180e301b6))) (q (q (w 0x1ebc1bc888d1309 0x108e42b8732857b 0x151e0a280791511 0xc9c3d542898512) (w 0x151c06d8379001a 0xa2643b82890f5e 0x5340a084e10845 0x23543dc874f0512)) (q (w 0x53649c88d5118e 0x23140068117118d 0x5362d0814c8513 0x1e52211c4530d2d) (w 0x5363db8043029a 0x1eb43dc84230579 0x3458e87650b42 0x30c46a80db01c6)))) (q (w 0x1d3c202838b0e66 0xaf646a892a81c7 0x23542a3c0790289 0x1ccc07183790f56) (w 0xb2452740e38716 0x38c0a4876511aa 0x38e11882890e9e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242899462),(24,792726453418598542),(26,977373487780929670),(33,516155),(43,132502762168459),(45,9334975834338937225364),(56,129206508986507),(67,113811198763143),(80,8301827559072893902988),(96,6789217056979600720008),(104,118207768879242),(108,8929215044004330766538),(110,614085966194320428728758779936),(113,337599989490861756959732205823121787986014),(118,186372858675272),(136,1058449279075721355),(154,129204361674891),(155,990895282651816076),(156,95),(157,84672462856327),(166,8855261387788263366719),(168,911232676960712175905661231149),(170,222104838832168),(177,31131758528153741401669642),(183,10847144907794660253719),(187,58491143595836943550005854831098126368),(189,12416393279),(190,57128534202868602909147270),(196,1612416766616289350),(198,1053944579802652841),(199,14698094739),(200,128104850071694),(201,13577348635934797389872),(203,128105185681579),(206,12550848575),(215,32038452888361113923944458),(219,1058442681200779430),(230,3911088088881111302171),(235,4612208489316584243260),(236,128452353101016640017219596),(239,40213893525859272070707472436092682254),(242,129206173704365),(243,76171182140359338062487722),(244,130302598029450),(261,3416435),(263,9335169527061702738093),(273,139103322202328),(280,41875712499087294454457318150903701598),(283,842273747645841542),(284,11745280145),(285,1058466323049865370),(290,289703359439220281805547921426),(293,102816753819818),(297,139104060121269),(299,1139543212648267957),(301,37783396502006285545832488),(308,76473487157030168680571050),(309,139104395583661),(310,96217603424391),(313,139104395591853),(321,4427475311459307946008),(323,842269349196808334),(327,79171347030041),(328,1135030815786868892),(329,13892788359),(332,1414163272303001642),(333,1414163272303001626),(334,1414163272302936090),(335,4722789853673566847002),(344,11585118260682304167978),(348,12765583798204147130397),(349,86322065784966),(350,842255603422290054),(360,9298001285247925452954),(361,131951059410991),(362,316941063208429071974319644701),(366,220457719136328),(373,31133197554356918801719306),(375,215426957192795951850089234442),(378,213856219643910),(379,6937391252185562137352696987500616),(381,1040448076048335047),(382,113812943519879),(383,76473450479738993033724076),(384,968387731553378443),(385,15570698352),(386,13892706350),(398,108202698242195238399959087),(401,27506161805062804009533446),(403,14698537099),(405,139104597278893),(408,921139219441970303187357958226),(415,129206508961931),(429,7637744776267170939016),(456,9298194954321929101383),(460,15101141129),(463,6937420966373282454330931436748870),(466,76473745663681217957617864),(468,7600756695484408275007),(471,133055739748507),(475,8634008574435555172495),(479,599233709255209296722970951818),(480,1139531116543705242),(487,120409074057386),(489,40213812287271249763470245097743179790),(491,120960977551494),(492,16174129201),(497,128658296430691),(498,7505387898412236316570225952514151),(499,2596457946921700691196017059119164),(500,11585073225236054728730),(501,123709890977992),(502,109411771653779054783848495),(517,136903762043084),(518,119311441690777),(522,139102985822269),(525,136903761952921),(529,2596433184796258281169245700333590),(530,7627077366491404415415201427030088),(541,2596457946922180315549132560752669),(560,1824026575072108616),(562,114852675792889122365546525),(563,13893181575),(564,37480131907821365445066780),(565,17833685210871661313736710),(566,16711950555),(570,121510733349021),(572,1139547611097555145),(576,16711950493),(580,8265136760399987286172),(581,1099002567986659442),(582,856689267197407851383156326406),(583,11437499272096421175318),(584,14765719648),(585,34760233285634986286137366),(586,73148092724462484783751307),(587,284758853980834210783664201807),(615,1139543212648358115),(616,12282208403),(620,109413622153383),(624,12282183827),(627,1008919578443644982),(628,1058448728716075162),(630,132505983983792),(634,9335137998015349260457),(640,14698340499),(641,517286689427102108695301729244003095109658),(658,94018647244934),(659,9335174027361318961352),(660,7707632599820903830494030546501704),(665,76473708765686172778922184),(666,2332717292293872877564855278870554),(669,1121528812594897041),(670,9335151511563211866284),(671,9298244509316563935374),(672,9150593984536695742522),(675,113809789468817),(683,1121528814205984944),(708,1139547611231781052),(712,76171476923427309207920729),(713,626472622208523650349258932401),(742,8707921662516351344815),(755,10335953035),(757,1499256),(758,237503102304318),(765,100615448510598),(766,12282159242),(767,213308745809960),(768,1228827),(769,14698127502),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,136349642858551),(774,1139544862318485724),(775,479159448337125967234458777065634606596128),(776,2810167),(777,3547451),(778,10403078286),(781,8929278101547080269990),(782,3318039),(783,34760454700612563551961138),(784,3186971),(785,3547421),(788,3318049),(789,216057524879400),(790,1261583),(791,220455571390504),(792,216059672625224),(793,117581244339748101895807014),(794,120960977100942),(796,3186987),(797,1139544862318362829),(798,3187015),(799,986404330495197326),(800,129754183884817),(801,123153356161078),(802,38689094494803009225408526),(803,3547439),(805,114852675792881974466011165),(806,9335137992516918960329),(807,139104060407925),(808,2434173912501107104681488659439663),(809,38689574254271261716135983),(810,702645114417979425),(811,3449175),(812,3547447),(813,85768417288283),(814,96217066496138),(815,3449191),(816,316949224232528776009641082936),(817,32644945066126123295170586),(818,232760536037143348928926007322),(819,14020088512500852293692),(820,120406926246022),(822,94905289007702009469853725),(823,3219829),(824,139104059367485),(825,3252597),(826,218258695880776),(827,3285347),(828,222656742391880),(829,224306009833544),(830,3285353),(831,14161232019),(832,10335936647),(833,1499250),(835,32039412254177976394006534),(836,227808473316528056540720521230),(838,3481935),(839,3514703),(840,85770296074299),(841,3383639),(843,2596433184796295188168745448374294),(845,12655551931824233791558),(848,13873055053439984148568),(849,3416411),(852,3514715),(853,114852565094406983399596124),(854,4612122917624927993888),(856,1058448728715903115),(858,3514721),(859,8707921672962785788108),(861,76171477306278366437531848),(862,11585118278274758623261),(865,129207784136843),(867,121510599164104),(868,3121467),(870,1035941725963935914),(872,15101173917),(875,9799065678),(877,264948790558054204299589271594),(882,76473192009122789901680778),(883,37480832969660159670714408),(884,190773858123838),(886,38689574245281106435366974),(887,13892763783),(888,136905372278929),(889,132506990731465),(893,132505983885488),(894,36573880323514957748928556),(896,62476312257366017395436919340032163912),(898,1053958323832209555),(900,1499222),(901,2596448045819348736855267885908000),(902,139104060383445),(904,1035948325181448397),(905,579425459663930110096941596806),(907,37783396492988639789695036),(908,38690238436163497690366014),(909,113810930253963),(910,38690090862203211029659704),(911,9664602191),(912,228707009282110),(913,230906032537662),(914,233105055793214),(915,316947410474810426097557692478),(916,9335169526511208865992),(918,1058449279075877039),(920,8265123232005697019962),(922,131956429406352),(927,1053955572166901857),(928,343044839749831829233931083054863750774822),(929,1058470170803527819),(930,109415276571190654321254447),(931,13892821131),(932,5111707009130179140988817608523808),(937,1117015867252736089),(941,12550791307),(942,316950433269073898224575283262),(947,14698029195),(948,129207314800782),(949,113812742217867),(950,129207784038539),(951,8633778846318163615771),(952,12282110087),(954,921139219441970303187357696050),(956,16107307087),(957,1117025214578606280),(958,1139543212648317098),(959,13651153631026661179442),(963,123709622509772),(967,747786514375139103323181146126),(968,8633913992245169733770),(972,129206509232267),(979,9150566911255912357917),(996,2040035),(998,58491062362195244701993486051009331232),(999,1523775),(1000,4237642543515028428393852329292736487647207468),(1003,136904298930380),(1005,15101190286),(1006,7896134288640320413774),(1007,9298167937122211668057),(1009,6937153602757642903437406078885910),(1012,16913268865),(1017,1135030266030686301),(1018,41875712504037242514240564064210632764),(1020,114852565094406981922807837),(1024,1085496717980590253),(1025,14698004614),(1027,91819019976842),(1028,824255500577480843),(1029,11142315338119512449038),(1030,15101255884),(1033,95667176218673),(1034,3383655),(1035,1859767),(1036,113813010866315),(1037,120410617757883),(1038,3449209),(1039,1837521979918901324),(1040,13872496542763753201752),(1041,227057741840446),(1042,3088695),(1043,38689205319407381657403424),(1044,1914089222441615402),(1045,103366643605651),(1046,3099395317540793450536),(1047,3481959),(1048,316947410622438425180156444710),(1049,38690090808160015501213752),(1050,36574286196931022201487422),(1051,1058466873409683663),(1052,129207314800838),(1053,13892804747),(1054,120960977592459),(1055,1058448728514674830),(1056,91277699689437103546294314),(1057,235304079048766),(1058,113808983547975),(1059,13892698183),(1060,1058442681200550027),(1061,9664602209),(1062,38689426680315922522431502),(1063,37783396492988639521259576),(1064,4722789854223926640666),(1065,1094477525801844870),(1066,118209782169742),(1068,1053962173465329862),(1069,139104596893867),(1070,121504357154906),(1071,139104396075240),(1072,16980386011),(1073,1139543212648317130),(1074,15101141145),(1075,103914385932346),(1076,21270183533375360128731592733323919392),(1077,16711950489),(1078,14429659278),(1079,14429667481),(1080,13892968602),(1081,123709823836364),(1082,3449143),(1083,16107307105),(1084,16980386007),(1085,3416379),(1086,8264992611671437213754),(1087,13893189807),(1088,86322065850502),(1089,10537361542),(1090,986406530055225478),(1091,16980385997),(1092,16980385945),(1093,139103322218696),(1095,124258371321962),(1096,102261762416683),(1097,3481903),(1098,113643749955257344492765209),(1099,930969599781064652067789275161),(1100,38689094629935189986885658),(1101,1053962723153797263),(1102,4612122917624525439038),(1103,139103053766856),(1104,1859799),(1105,70730278001255868154872008),(1106,120406926311558),(1107,14698111110),(1108,1139531116342493384),(1109,3383607),(1110,3088727),(1111,63145348290971402350547985950191345693),(1112,3911169165215450349574),(1113,1121528814205739184),(1114,3416445),(1115,113811198787734),(1116,11437526291494759424041),(1117,113811266068650),(1118,213310893555784),(1119,11745312907),(1120,1139547610761617589),(1121,10537345171),(1122,12550611091),(1123,12282183833),(1124,84121901645882),(1125,120409073827982),(1126,120409141239986),(1127,842269349062525062),(1128,990912328639144083),(1129,102814740201606),(1130,12550627462),(1131,1058448728581857446),(1132,96217603424395),(1133,12215238719),(1134,100065155334207),(1135,120960977617083),(1136,27506309415048039130251290),(1137,1139543211641249949),(1138,16644055165),(1139,1896072624640409638),(1140,16644055153),(1141,16980385992),(1142,16644833409),(1143,1013431426757615773),(1144,932356185419800747),(1145,136905372786864),(1146,8929260079443331440723),(1147,133055537406035),(1148,13208413754460270542886),(1149,132505715417264),(1150,1139544862318485692),(1151,123709622419609),(1152,15503843463),(1153,16174678121),(1154,1053937981860438159),(1155,3449203),(1156,132498466873393),(1157,3481963),(1158,139104060407989),(1159,8634062630277010899082),(1160,93695551328666912121282582),(1161,11476877451),(1162,833263249520951440),(1163,113809252540554),(1164,12013748371),(1165,14429937811),(1166,103915594293390),(1167,96218677321870),(1168,32342381650910976496230442),(1169,13893189767),(1170,129207382008015),(1171,8486322025257252348046),(1172,1139539913509298381),(1174,14430101639),(1175,14429642890),(1176,16107962574),(1177,10335903760),(1178,84122774093958),(1179,102816753819802),(1180,12281716825),(1181,14429937839),(1182,8670987639222433071242),(1183,968387731888758926),(1184,1163287),(1185,14429692051),(1186,113809789468811),(1187,120410415964299),(1188,8633918497494601515146),(1189,100615649910926),(1190,3514711),(1191,8633913992245169840270),(1192,13208332681418425950255),(1193,4722789854223926706202),(1194,1918659564040838266886),(1195,9335169527061367455956),(1196,10268893322),(1197,3416427),(1198,11437499272096421175334),(1199,986406529451376782),(1200,12765628834750780792858),(1201,1843289),(1202,35063092006408789468790858),(1203,38689094494807957900247062),(1204,12282183818),(1205,316949223531480426020239458329),(1206,981886983818403975),(1207,13355827335),(1208,15101296729),(1209,1035945575932575944),(1210,13208413754460270772294),(1211,129207784259659),(1212,13893189777),(1213,1139547611231781084),(1214,129758144356491),(1215,1058472370632253645),(1216,891425031574052344718489616454),(1217,16175169641),(1218,599229175598864247485581377675),(1219,1843413),(1220,132506990280809),(1221,136905372827879),(1222,1117015863091470423),(1223,120960976576539),(1224,11585037196439035723823),(1225,1089991520709730487),(1226,16107815009),(1227,8486466158039527440518),(1228,8486466158039729242251),(1229,579425459663930110101102878920),(1230,70730646931632093518201032),(1231,316941969976580763639286816797),(1232,12618009843415447429145),(1233,792729752087707787),(1234,38689094494803559316799526),(1235,198463056855046),(1236,120406858768467),(1237,10067517575),(1238,12282085511),(1239,3039579),(1240,1062978719844114637),(1241,139103053611165),(1242,9335137998565105172637),(1243,1139540462862213293),(1244,1139543212715376813),(1245,9335169527061367455961),(1246,73146911988722182323912850),(1247,132506990600392),(1248,132506990485703),(1249,103366643761299),(1250,76473450488742895968469198),(1251,120960977617053),(1252,8929066404872709161106),(1253,1139543212648243401),(1254,15975686546254390026262),(1255,103367400792108542938767439),(1256,73148646126798443791212718),(1257,86321461862534),(1258,599233709292125307270466224332),(1259,76473487400253688167121097),(1260,1139514622124392616),(1261,1085496717980852429),(1262,1117016417008943256),(1263,1139547609687875765),(1264,8929070911221921120426),(1265,38689906390261073732845630),(1266,132506721919145),(1267,1139539913106366621),(1268,139104396075113),(1269,797232803033186448),(1270,1085497268139040913),(1271,1085463728873414798),(1272,13892796561),(1273,1035947225669820618),(1274,13208765036330985783399),(1275,1139514622124327080),(1276,986399382491603098),(1277,8670987648569691291822),(1278,13208413748962376736809),(1279,767558189680284468151704805398),(1280,13208765035231608365154),(1281,36272091640008665385730100),(1282,121510599155912),(1283,63140926257734053179022696360545189960),(1284,1139543212648243404),(1285,13892698251),(1286,139104396075184),(1287,129207314800733),(1288,990912328840200339),(1289,13355924648406880313355),(1290,13893157009),(1291,8043618171438351753274),(1292,13892722759),(1293,9335169527061703000269),(1294,9298240006267967250602),(1295,12618090910408166268950),(1296,86321730314382),(1297,12618090910408166268998),(1298,27808651550416138681237526),(1299,16980582625),(1300,9335137988668561154249),(1301,100613434908761),(1302,9335174030110165246157),(1303,128657558978707),(1304,12282175630),(1305,102816485294234),(1306,1085463729074946190),(1307,932356186829086859),(1308,8486322025257252274310),(1309,1139544860908757171),(1310,120960977551507),(1311,8633913992795529773222),(1312,13893157039),(1313,614092012926716688527107997874),(1314,113811198894215),(1315,8670987648019868237962),(1316,132506990387373),(1317,1139531116342476954),(1318,35063091988392191936053318),(1319,12617998490),(1320,132506990272685),(1321,15975159617400802197518),(1322,1135011021960085660),(1323,98416425255046),(1324,113811198926987),(1325,114852675792886373519163437),(1327,8929066404873044705419),(1328,13893034119),(1329,32644945066125572801159182),(1330,1612398074918617126),(1332,111829918476942290041921591),(1333,129204025663563),(1334,1878064824006098994),(1335,139103322177693),(1336,1909594969065898043),(1337,76171182131347188388020378),(1338,65288783458239153595138196),(1339,120410684416142),(1340,139102919409821),(1342,1089992620221554834),(1343,109412029912708484048576559),(1344,1049465171377447046),(1345,1035947225669755014),(1346,136905372827849),(1347,129207784546474),(1348,13825351777),(1349,15034073201),(1350,9298140851200600817696),(1351,1058469622188712090),(1352,12550643862),(1353,871548477895258300936769241117),(1354,1085496717980573866),(1355,11745280135),(1356,11745304711),(1357,927843787484176442),(1358,103366643761291),(1360,846779546095444141),(1361,9335169527061367193780),(1362,80273946189841),(1363,120409141239978),(1364,15033565297),(1365,15033032721),(1366,102814606057614),(1367,13825220625),(1368,11745247375),(1369,15034073105),(1370,15034073232),(1371,13825605729),(1372,12483674175),(1373,806229005225246854),(1374,6715263404610951700495),(1375,1139544860908757149),(1376,103367622207080622914215958),(1377,73146911988722732079726738),(1378,126458199138375),(1379,16308101191),(1380,13355929156955920621615),(1381,12550520966),(1383,6936818044362321772691),(1384,98416626581638),(1385,8670811983991209574535),(1386,96218677297287),(1387,71032730812578761746538634),(1388,1802336),(1390,15100780697),(1391,7651057735),(1392,8634058125027780444298),(1393,918845935957803149),(1394,15101288605),(1395,84122774159498),(1396,10268844167),(1397,13208386729564038815782),(1398,1135020365459718241),(1399,9298086840444423774301),(1400,85768416796697),(1401,132506654679185),(1402,104576031423285595711594522),(1403,100616522383502),(1404,13355924648408021327914),(1406,8486430115490425069607),(1407,8265123242997524987979),(1408,93694038682141518159069203),(1409,134705208270977),(1412,132502896590993),(1413,846779546430816403),(1414,12617998493),(1415,1837537373954220111),(1416,15089702393262884872232),(1417,1842038771873669164),(1418,11745312913),(1420,1914089222441812010),(1421,1058466873409659027),(1422,10537279627),(1423,227057741840443),(1424,37783101309056862575353898),(1425,113811198754843),(1426,136905372541104),(1427,38689869402176441069002778),(1428,14314948153214964662301),(1429,891425031574052344718489354278),(1430,13651108587333000773682),(1432,886437912402681890776988180527),(1433,16711950540),(1434,3911169165217732329512),(1435,8195009592078595304595239553302568),(1436,1139544861981777981),(1437,1139543212647915689),(1438,1139547611097522349),(1439,316947410622438425180424880170),(1440,1085495617529675945),(1441,626470808782878217314353496270),(1442,42041724006837904197098694317402849483),(1443,108202661326189092844003375),(1444,1121528813870096557),(1445,136905372827817),(1446,1139543211641364653),(1447,1062978719373934731),(1448,113259361722383),(1450,200662080110598),(1451,108207236141237370949656623),(1452,86321730297995),(1453,111829881506892948957519927),(1454,139104395698349),(1455,1824007880823758854),(1456,98967926169768),(1457,108203104088588605979025455),(1458,11437733490063571353655),(1459,8486186877131357364311),(1460,103366643761309),(1461,174245177351909006016041866308099236151328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c32144c51b0bc5 0x8dc15345e38592 0x38e07187b690af 0x1d3a446c38b1265) (w 0x231c2f3892b851e 0x212e03c884a9267 0x3406d81451512 0x27d43da488d911a)) (q (w 0xde43d5807106ca 0x1c8c32f84df16d6 0x171c1c587331272 0x1c602780470f66) (w 0x114e22981070ec9 0x20dc51e87450f69 0x112c3d584530f5e 0x171c4138b6b06f2))) (q (q (w 0x24e4390895b016e 0x1e543bb8071001a 0x5243a740718f66 0x4240a1876501aa) (w 0x1c603880b7808e 0x1ee43d683970571 0x41c2d085a70eca 0x210c35487af0f2a)) (q (w 0x2234038800d022a 0x1edc118814d01c6 0x1d944cf87ae80e3 0xf6c38440e38f2a) (w 0xda417389750ac2 0xe2c3d5873300f6 0x253441a8b6b06f2 0x24e4391865f1086)))) (q (q (q (w 0xae632d87ae8293 0x5243d94453904e 0x8c42e3814d00e2 0x8c623d84448293) (w 0x1c427088bf0019 0x1ebc57a87aa8ac3 0xd4077465b8f6a 0x5c403b865501e2)) (q (w 0x2ac26882750286 0x9dc00680b5015e 0x158405b83f70cc2 0x1ecc0a680710292) (w 0x215201ac7b70e12 0x36c45b407180fa 0xd601a87ba8157 0xaf40a28aa50e65))) (q (q (w 0x1ee400584230186 0x219c15141498f5e 0x124c34b821f08a2 0xd9c0a280510186) (w 0x12bc557829500fe 0x2c7439987ad0f66 0xc8422883e6829b 0x146428d82ad10ce)) (q (w 0xa540e185150222 0x4440a687b48223 0xe5c1fb81490eca 0x12ec3dc87af0f5a) (w 0x2062088c5a70b42 0x1bc4f7414980a2 0x53649b817c80df 0x4fa0b8c3971659))))) (q (q (q (q (w 0x1ed2088c1110bf6 0x5f63d987b91062 0xb9c19086d706d5 0x288c0d48b3f0f56) (w 0x1e543dc87b5139e 0xfdc4a6800b0f66 0x1f3c3bb88430f5a 0x1ab43de42a38222)) (q (w 0xa8e2d382a2857b 0xbae1ef82eb07b9 0xdae25d876d0289 0xbae50f82eb0ffd) (w 0x113c17580c306d5 0xe44218827129a 0xa8c2d387ad07ee 0x2362151c1110f9e))) (q (q (w 0x253422782eb0186 0xfdc01c8843104e 0x4443e780710f5a 0xb92038c5a10546) (w 0x1a8442f42a38e52 0x209c40e844b0c1a 0x84c40442eb8e46 0x278c185824486d7)) (q (w 0x25341cb8a230ada 0x1c2439189071086 0x964251844d089e 0x28c55c88230d5e) (w 0x9163cf87a1095e 0x126412285a70a81 0x2cfa122c7a5001a 0x1ed417a81a9065e)))) (q (q (q (w 0x288c00b830b117a 0x28c00643e7943e 0x1c412287b907ce 0x1abc251844f089a) (w 0x210c4a687ad1046 0xf9e0888ab90eee 0xbdc081832d086d 0xc2c45e863d05ea)) (q (w 0x28c50f8a23002e 0x343ff88f50ff6 0x1aa44a687ad07ce 0x113403882451086) (w 0x208c35784a3089e 0x28ac2d381111572 0xfdc15e42458b42 0x1df40ee820e857b))) (q (q (w 0xaf438443e785fe 0x44455c84bb07ce 0x9162d08035048a 0x5143cb806103bd) (w 0x10c00680ab01b6 0xaf605587aa83bf 0xd8c16f83550ef5 0x1c9c15e442390b2)) (q (w 0x77c00687b90f66 0x1c412287ad07ee 0x2ac1c841df8222 0x2534407800d1446) (w 0x1f3c1fb88430d5a 0x44403882450f5a 0xaf610985588223 0xe46296825702ba)))))) (q (q (q (q (q (w 0xe441a980ab0685 0x9ac2968513001a 0x91403881df0222 0x16842d384bb006a) (w 0x77417f40718f5e 0x169c4c940ab8efa 0xf943da411180e2 0xbac225890712b6)) (q (w 0x1ee441387230e42 0x22143d641df8f66 0x13043da83db0682 0x111c1c689e3095e) (w 0x209c2d9844b088a 0x1e5458f87070aea 0x10c3d98843129a 0x1ee449c87bd0f2a))) (q (q (w 0x28ea122c0710222 0x77c0384391849e 0x44455c8035048a 0x22dc1a241df9456) (w 0x4443e743e591b2 0xf7406183e48223 0x11142238a1b071a 0xbac413894d0896)) (q (w 0x1eb41fb81111086 0xd40ef82450b4e 0x2b143d5407180e2 0x77e4e083628223) (w 0x234c038c5a100e1 0x2a32122c071022e 0xbae1228ab91456 0xd9c3e786ad0e81)))) (q (q (q (w 0x57c02782450f5e 0x13417580470406 0xbae51585a700e2 0x343e781070e91) (w 0x1c412282eb07cb 0x118c3b242eb9456 0x229c17544938f7a 0x1b0c46942eb80e2)) (q (w 0x130603884bb05d6 0xbac25d86c300e1 0x28ac03884c107ca 0x12ec361866887cb) (w 0xbae03882eb07ca 0x1abc51b881514c9 0x12bc25183a902be 0x1e84398806f0406))) (q (q (w 0x10c55c879f0f4a 0x134023804f0932 0xd4038812108a6 0x28ac0388881048a) (w 0x1e6c29a876280df 0x1eb422980430f4a 0x28ac07b81070b4e 0x1be122807100de)) (q (w 0x7d40ae825304e9 0x2d405782bd0ab2 0xf9c3618a51001a 0x1c4037852d0efa) (w 0x91401a82eb0976 0xd44528070806b 0xd601a8071022a 0x1ecc3ca8a7f0f71))))) (q (q (q (q (w 0x944167406f8f6a 0xd62d0803480e3 0x2d627089330019 0x2dc0064121806a) (w 0x1ebc1cb80e283eb 0x23540fa81070f72 0x235455c8709006a 0x2d2071c5a10242)) (q (w 0xd4071850103ea 0x1eac2578af8816b 0x1d940a5873281c7 0x41c0a180770297) (w 0x48405b800d015e 0x1eec01ac0b5006a 0x2c08f8984816b 0x48608a8a10816f))) (q (q (w 0xa8a0fac07f1415 0x9162088409081e 0xcfa129c2710555 0x2094247427180fe) (w 0xaf608d8a4e8547 0x8e2175c0e11355 0xfac254433f81ae 0xc7c0ca80328753)) (q (w 0x15bc22440338ab6 0xf962cb8972832b 0x28e21d1c3a307dd 0x1db40a04409837a) (w 0x130629686b688a7 0x1e0a29ac1391045 0x17c421d45418c16 0x1ed43d587bd0a3a)))) (q (q (q (w 0x4e43db87650f5e 0x158610a87328877 0x19922b7c1390dd1 0xca409c80ff056e) (w 0x19561bc879c8bf7 0x191609c81690c89 0x7961a981e50df5 0x1eda334caa90f6d)) (q (w 0x4e458f46978be2 0xfb628e83ec8d43 0x1e0a35bc8e90f6d 0x1ba609c854112ce) (w 0x122237dc5d50aa9 0x14b43bd448985be 0x17e62fc87b68e63 0x222a3a0c92b0f61))) (q (q (w 0x23943de440f881e 0x1d263bc87aa8e8b 0x1cbe39e81690e5d 0x21ba3b1c8531291) (w 0x19543d147798216 0x1a5c3de46558f2e 0x1c8e09c87228d2f 0x1af23cec1391131)) (q (w 0x1c2a35ec7f90d92 0x4e41ed46c98272 0x128e09c84a287b7 0x10ca21ac1390869) (w 0x4e421844338272 0xf7e09c83de8863 0xf721f0c13907c1 0x4e421b43dd8272))))))) (q (q (q (q (q (q (w 0xd7e09c835e886f 0x213a385c139104d 0x4e44b347a58272 0x1fee09c896a8f9f) (w 0x17b238ec1390e39 0x4e439045ed8272 0x1ffe09c88428e43 0xa7a392c1390e49)) (q (w 0x4e41cf429f8272 0x202609c88ae873f 0xbda36dc1390db5 0x4e416a42f78272) (w 0x203e09c883085ab 0x1c6240ac13913c5 0x4e438b47198272 0x206609c89528e2f))) (q (q (w 0x29c2332c1390cc9 0x4e459048238272 0x140e09c8502904b 0x2cfa329c1390ca5) (w 0x4e44d248278272 0x20d609c884c9063 0x1f3241bc13910a1 0x4e459347cd8272)) (q (w 0x213609c8b6a9087 0x1d72330c1390cc1 0x4e43fa475d8272 0x1f8e09c87e28feb) (w 0x183a427c1391525 0x4e4419460f8272 0x214609c88689067 0x5f201ac1390069)))) (q (q (q (w 0x4e432d417d8272 0x2d609c80b48cb7 0x25ca09cc0f7086d 0x16fc2aa48679316) (w 0x12a43eb835910d3 0x25341ef43598956 0x220643f821a90df 0x1d943ca82b71321)) (q (w 0x1992442c7bd0f6a 0x6c18f466581fe 0x100c33d4025804a 0x1f451a43ff87fe) (w 0x1ac608b86b08807 0x268a446c5350e29 0xc6c01b48998016 0x22960d4829e806f))) (q (q (w 0xb3e2f08a49059d 0x1a64346862d06bd 0x1a8c32d80f70652 0x10a417683e10d2a) (w 0xf6a316c4ff06ba 0xd7c345865712e2 0x2aac225894100c2 0x1a2e31682ed0652)) (q (w 0x1ccc09f89ab11a9 0x30c02187950d16 0x2504316468b8c5a 0xca4345868900c2) (w 0x46c223462d85da 0x146440b819c8d13 0x6c46a468b837e 0x3540a1813f01ea))))) (q (q (q (q (w 0xfec2f5417b82f6 0x1a2c46d817b0e9e 0x236c2d387ad07e2 0xca43da83210d16) (w 0x17ae50f87ae82f7 0x1a2e2b689af086d 0x1ed2456c8ad1129 0x10a41cb862d15ae)) (q (w 0x18b63d580430f2a 0x22b2457c5750f79 0x672456cac10aea 0x234e021879501b6) (w 0x1e5246cc28702b9 0x1eca46dc043033a 0x12412948e58b4a 0x10c3ca88d50282))) (q (q (w 0x236c46980df001a 0x46c46dc13f11a7 0x23a63d780430f2a 0x235247ac37b15b1) (w 0x10c3ca813f0ee2 0x1e540ce88d31257 0x234c0a149338086 0x24cc47a87329273)) (q (w 0x236c37788d491eb 0x1eac46980430f2a 0x1f431648f591ea 0x23a43d984bb1272) (w 0x1cc38f462d8abe 0x24e62ce87b29267 0x10c3ca85a10339 0x1e542d2819c92a7)))) (q (q (q (w 0x5ec1af49678086 0x2b144e7877716a2 0x1e544b387b30c5a 0x1a9c34683cd0086) (w 0xe5c21986a50cae 0x236c07b89530f72 0xd7447488f50896 0x1e54469819d1256)) (q (w 0x1bbc3d5417b8086 0x234c46d88d502f6 0x6720bdc0430f2a 0x1e540bd87ad0b4e) (w 0xe5c3ce417b8086 0x18b65a0885e833b 0x1dda377c397086d 0xd643a245618ac2))) (q (q (w 0x237a34bc7e90d2e 0x2d54295474593a2 0x1fa653b83ac8f3b 0xd0a469c1f713d5) (w 0x136418f48db86a6 0x1dda18fc17f003a 0x1140f448e983e2 0xd6a022c3670136)) (q (w 0x17e43d8409b842a 0x23d65ae815c86b7 0x1ed43dc86510f05 0x94447a46518f66) (w 0x254e32887769257 0x17724b3cb5d0435 0x25ae34b88c113b2 0x18b450688d30a29)))))) (q (q (q (q (q (w 0xbe41b484230a5a 0x11bc23e847f1116 0x23b435b8245094a 0x1a5c45085a30b32) (w 0xe341cb848a848b 0x122e25588ec8847 0x5241a388f10391 0x1a5c23f862d83b6)) (q (w 0x14dc1a9886691a7 0x234c1ad862d05be 0x16ec31d48678d2e 0xd6c29b85550c77) (w 0x219c34b84a50c5a 0x72a469c48b048a 0x1c6a0e3c1c714b2 0x25ca38dc1c9120a))) (q (q (w 0x52429b84f7068e 0x23c647985590ab6 0x1a5c42d887f0e35 0x1eb41cb885c92e3) (w 0x17e62fc86970b8e 0x26041f08015134d 0xcbc417894d099a 0x159c36d86f50dee)) (q (w 0x1f9c40287fd095e 0x151458c432f8fb2 0x12bc2b38a4d0dea 0x17e419787b50f66) (w 0x16543dc89710ae6 0x25cc00683090146 0x21641a382e71246 0x112c0cf85ab0292)))) (q (q (q (w 0x23c41ad84a508fe 0x1a5c122848b11a6 0x572197c48b0b2e 0xd6a146c28d0516) (w 0x19943ca45458956 0xa342e284f912d6 0x1a9432b89a10e9e 0x1ee419083970862)) (q (w 0x1f242ca87830a26 0xab43b287b10b36 0x177422589b31116 0x14b40cf885b0c1a) (w 0x262c4bf428d8d2e 0xa342c685f985ca 0x14b454287ad0f5e 0x2a142fc428d8d2e))) (q (q (w 0x914146848a8bf3 0x2782146c32f0a8a 0x165432887950496 0x92e13b85ab0b36) (w 0x2672197c4f913c9 0x23cc2ad853709ee 0x1a5a306ca0d0ab2 0x170c2ee46659256)) (q (w 0x80a2e1c60d0aa6 0x21642cd84d90112 0x155429c85370436 0xa3433285c310be) (w 0xcbc34b82450c1a 0x5a43c144d98916 0x1bc36f864703da 0x1ecc10987770352))))) (q (q (q (q (w 0x27843ca815d0f6a 0x166c2cb858f0bae 0x14e429685530b8a 0x165410285e90a36) (w 0x243447a45c38d2e 0xd4c36dc6970bc2 0x13e44cc877d068e 0x262c2aa89730976)) (q (w 0x13642ca85c3150a 0x122c12286970c1a 0xd6a146c545051a 0x136614686970446) (w 0x9dc3ca818d12a5 0x13e419785c4831b 0x1bde04281408b87 0xf2c1d3843f001a))) (q (q (w 0x25cc2e1815d04aa 0x16342ef832b107a 0x122c122859705c2 0xcae34b828d09b2) (w 0x1f66581828b0b89 0x1f640ae832f14e9 0xd843f447d98ab6 0x2405987d90066)) (q (w 0x13dc22283ad015a 0xcd41728a850a72 0xcac122859501b2 0x1a5c245828d0446) (w 0x9417e47d989b2 0x1f6408a800d004b 0xcd419e82e509ee 0x122c2ca832b01b2)))) (q (q (q (w 0xcae122828d09b2 0x20ec0a4808100a5 0x22042ad4053867a 0x2a1429c85d50b86) (w 0xcac44f848b09ee 0x1f6626c8697051a 0x10f41b089370f21 0xa2c01980530fb2)) (q (w 0x17140ae831f0436 0x156c012805f0b86 0x13dc29c85d50a5a 0x227c23b847b150a) (w 0x166c2cb84d90656 0x9634b848b051a 0xce35b841d06b5 0x177a029c8610d2d))) (q (q (w 0x14c47686970b7a 0xf4c3bb405f804a 0x8142cb8089149e 0x1ed419080610a36) (w 0x10f418a83691072 0x14c476805f0b36 0xc6401988fb0aaa 0x14c4768595004a)) (q (w 0x23b4197866480bf 0x1ddc3a283d28517 0x166c2ca85970112 0x23b43da805f0bb2) (w 0x814122832100a6 0xc642aa851b11f6 0xb84019836900c2 0x9418a88390d2e)))))))) (q (q (q (q (q (q (q (w 0xc5401983631452 0x245a029c0250d2e 0x227c19e83690242 0xcd402982e50d2e) (w 0xa3625488ec80bf 0x198c195c2030eed 0x1ed446f87950396 0xa342cb8a830056)) (q (w 0xab407b805f06c2 0x177c28d85391496 0xb941e3870d077a 0x14c0128245113e) (w 0xcf419a83210d2e 0x1f5c1ad405f8676 0x9419a805f0d6e 0x105c2ca80d880bf))) (q (q (w 0x91435b835b08de 0xa3602f8697004a 0x28f41de83a50759 0x94122889f1152) (w 0xa3402f869700a6 0x20f451e800c851b 0xa34476846f1246 0x1a5a02fc69700be)) (q (w 0xa36476805311d6 0xcbe122805307ca 0x1bd4485854b0a0d 0x193c2b343bd895e) (w 0x1ee41cb84af077a 0x1edc3eb835512f6 0x1eb4190869706b6 0x281402f87af048a)))) (q (q (q (w 0xd560298025065e 0x170427c89670bc9 0x1a5c29b860d0aaa 0x266c02f8025048a) (w 0x1ecc02f824506aa 0x14c012832f140a 0x266a1aac4ff03d6 0xd541dec6b70e52)) (q (w 0x14c122869709fe 0xd6a1aac32f00be 0x282417286b7082e 0x14c0128697066e) (w 0xa459143c7865e 0x29041738a8311c2 0x16543dc839707e2 0x1ebc12287ad0642))) (q (q (w 0x1ddc012832f00be 0xef41e387b506aa 0x14c1228697078e 0x23b2012c32f00be) (w 0x26443b740538b2e 0x165c146405f8fca 0x26c3bb4025804a 0x11040f483210cc6)) (q (w 0x7f204dc51b128e 0xdc00e807b042a 0x3dc331809b0eee 0xf6a00ec51b088a) (w 0xde1f8838d1432 0x195c01b801d1689 0x71c19085070db2 0x106c20587ad13e6))))) (q (q (q (q (w 0x277c3ca85370a36 0x1ee425782cb055a 0x1ecc29687b50b2a 0x57458185df0b2e) (w 0x1bc434b86db0a72 0x12a4476802506b6 0x11400f8368803b 0x26641d3800d00ea)) (q (w 0xb944b9860d0796 0x171427b85530b32 0xb2c12a8597003a 0x57458185df0516) (w 0x1bc436d85390a6e 0x9425488ed06b6 0x1c6c125401d8d2e 0x175410a85c50eee))) (q (q (w 0x165c2ad885f0bb2 0x11cc27b8a850a76 0x23b40128697113e 0x171201bc35b0a86) (w 0x17642a988670496 0x8543bb85430a5a 0x85c0ae8b030b2e 0x1bc434b80370c1a)) (q (w 0x116476835b004a 0x12ec1a381c50ef9 0x25cc2ca899906a6 0x165c0228a851182) (w 0x183410b821502ba 0x1bc400e8697006e 0x1664476802506b6 0x2b3c3ca403791da)))) (q (q (q (w 0x1d4482800d14c6 0x1dac190843d00c2 0xc54514836306d2 0x14b42ec82e50f6a) (w 0x81434b851b0a6e 0x1bc41e2853b02ba 0x13b410a877711da 0xd6c012801d006e)) (q (w 0x23b41ad803710d2 0x11bc326888a804b 0xde34b801d004a 0xdc17280330955) (w 0x74012847d08fe 0x963d5801d8d2e 0x125c4e7851b0d35 0x1cea01bc4af05da))) (q (q (w 0xecc24e867506ee 0x1dd414b8961086e 0x844339815d0482 0x14ac3bb86e3042a) (w 0x82c57c81a50352 0x1b2c36286a912b6 0x16ac34b85c7098e 0xca41ad854311da)) (q (w 0x1a2a022c4af004a 0x1e7203ac39d045e 0x258203dc1ad034a 0x1aa404dc29d1672) (w 0x2be436f86dd0c26 0xca42e3807500f6 0x241c1dd8566838b 0x2be41c986d91242)))))) (q (q (q (q (q (w 0x40417a807b117a 0xba417881c50206 0x150c34b85c7008a 0x116257802506b6) (w 0x10ac19883bb12c9 0x1ee28386d9120e 0x26e08181ad0135 0x10c203ac10100e9)) (q (w 0x19ec1c9843700f6 0x26c03a86070e06 0x1324263801905d2 0x1b74309865f0d52) (w 0x11428386df0db2 0x155426e85c109f2 0x102c1a485370ab2 0x171c25780370f5a))) (q (q (w 0x16ac1ad83f10d2e 0x66012832911da 0x6401bc5950f71 0x228a00cc8ed0f5e) (w 0x2af2022c89f145a 0x191c32f880b168e 0x1ddc03786df0db2 0x941ad82190426)) (q (w 0x1ecc3dc84af052a 0x269a03ac2050f6a 0x260403380110736 0x197c40581ed07b6) (w 0x1b7c36c86470cae 0x16ac2f481a900de 0xa541ad854311da 0xbb43da87b9095e)))) (q (q (q (w 0x50a008c0250f66 0x18aa037c0c31136 0x14240c186cf034a 0x242c26384cd1302) (w 0x1bc1ef8699105e 0x166c03a815d0482 0x12bc1ad85430b56 0x1ecc17687b50f72)) (q (w 0x443bb801d004a 0x81447684130f5a 0x146c29c83f10612 0x165402288fb150a) (w 0x7434b87b50032 0x463d9835b11da 0x1a5c00885bf10bd 0x25aa008c35b11da))) (q (q (w 0x217c00ccb4b0b82 0xd6c47686970a5a 0x23b400c855480eb 0x125c01b401986b6) (w 0x9447683f10f5e 0x68c315409b8f5a 0x260428481830d9e 0x20bc48584c7099a)) (q (w 0x2a9c48288ca8347 0x68c34c83df0186 0x87c3ba41a38eee 0x1b3c0cf866f054a) (w 0x242c10589810a12 0xf7c34c8695105e 0x171c12081a300de 0x150c2d583f1003a))))) (q (q (q (q (w 0x943d682ed06b6 0x1ee425786970612 0x1be3da88ed0b2a 0x84c0e48051016d) (w 0x1764037815d13c2 0x742cd859513aa 0x14dc20585390a36 0xb84476869706b6)) (q (w 0x102c04d804511f6 0x1ed400c851b0a6e 0x1ecc008879500ea 0xd6c476801d0d2e) (w 0x290a008c8ed0b2e 0x1e0a00cc571102e 0x42022c74f018e 0x11bc4ea406f930e))) (q (q (w 0x26ec225843080eb 0xe5c34a851b0d46 0x1ebc19489cf092e 0x1e1c3d987ad00ea) (w 0x1eac00883f10d2e 0x286a04dc7b5003a 0x9943c140b788fe 0x11450f869d0cb2)) (q (w 0x1ebc2d2815f0a82 0xc543d6807509b6 0x1e1c47f84bd0632 0x2dc504809b05ca) (w 0xfc400e86970bd2 0x1be00887b900de 0x1b9a03ac0110fae 0x11fc516409b83a2)))) (q (q (q (w 0x44037869700ea 0x1d6254801080df 0x108a0d1c59d00dd 0xf7c512869d139a) (w 0x16843c18541008a 0x1bec3d687af0bd2 0x68c25c87b305da 0x1ebc3da87ad0652)) (q (w 0x103c20f89cb0632 0x1d4225888b08de 0x1a5c03783590f56 0x1be00883f1003a) (w 0xcc17288870d2d 0x4403786b7082e 0x122a019c5450023 0x1eb42cc806f8022))) (q (q (w 0xdc0374075872e 0x88c3d7406f80ea 0x1d6008869711da 0x271434b890d059d) (w 0x7422288df021a 0x2a1444f41a38d2e 0x1a5c3d781c58346 0xcc1c6806f00ea)) (q (w 0x2c0288ac2838f 0x514493877683d3 0xd14028804b0496 0x1a5c23b801d087a) (w 0xc7c10141fd8b36 0x72c32887771562 0x46c08c8795031a 0x9dc0fe8449022a))))))) (q (q (q (q (q (q (w 0x17542cb85c50b36 0x71c29c852d0bb2 0x68c44f84f70b2a 0x1bc03a85ab0f5e) (w 0x150c0088697071a 0x2ac43c8406f8066 0x166c0c68777063e 0x72c2cb85c50496)) (q (w 0x150c29c85d90baa 0x4427b85950b56 0x227c542869711da 0x1a5c47680330346) (w 0x1d608d8119022a 0x1d429687c90a25 0x1a5c47680330892 0x68c23c889e80eb))) (q (q (w 0x71e34b88ed0066 0x1a5c01981c511d9 0x165c0fe85c4838b 0x71c0e285d90baa) (w 0x68c44f84f700ea 0xcc2a180110d2e 0x16641d6407591da 0x2c476859505c2)) (q (w 0x1a5c2968537068a 0x7a40c641a3803a 0x1714128859b02ba 0xb942c685970782) (w 0x7421f83450346 0x14dc29c85ab0a86 0x23b400885950a5a 0x1c42e2418d8d2e)))) (q (q (q (w 0x227c2c686890bbe 0x29e4476801105ca 0xebc33f40718d2e 0x742cc89d5075a) (w 0xb8447685950a5a 0x1a5c29c853700e2 0x8ac30f4071831a 0x1e0c3d6879505da)) (q (w 0xe843dc89df095e 0xe940ae87b30b36 0x13e427882e5113e 0x1ed403884dd09ee) (w 0xcc29c85370a5a 0x1d434b88ed00de 0x149c44f863a80e3 0x155434b88ed09ee))) (q (q (w 0xca038c03300e2 0x16ec2ed40758aaa 0x1d647680750d2e 0xbb433e830f1301) (w 0x1ec3d686ff092e 0x1aa421b84310b32 0x141c36c86dd0cbe 0xcc2a185c7095e)) (q (w 0x16543dc83290b56 0x1b6a03dc69711da 0x144c26083531696 0x76476801d0d2e) (w 0x15b4250825f0c85 0x195c4838a23099a 0x1a941768a25105e 0x166421887ad0d4e))))) (q (q (q (q (w 0xca425780750896 0x16ac037801d0f6a 0x14c25d87b30f5e 0x1c447680370abe) (w 0x1ec3da401d8066 0x1ecc00e851b0a5a 0x1a5c03887af00a6 0xbd200ec06f0066)) (q (w 0x12ac00e40338076 0x116445e40118022 0x14e2378b42803b 0x1e02008c0110049) (w 0x963c7879f106a 0x177a037c3970865 0x25b445b4071913e 0x7dc1b48a810052))) (q (q (w 0x1df40ae88c10156 0xd4c4d98b5d068e 0x25cc2ed85dd1332 0x13dc27c85bb0aa6) (w 0x1d62cc860d0f92 0x175c4e188930049 0x24542e2800d0e4a 0x1fc04280790eee)) (q (w 0x4403088dd0112 0xe5c1f0407b840a 0xd9c5058346831b 0x14e429b862d00f6) (w 0x183403a885f0aaa 0x1d62cb85990b36 0x57431a85d50b85 0xb942c685c28347)))) (q (q (q (w 0x68c00682fd02ba 0x16643888367067a 0x13e403d855a8347 0x68c044871b02ba) (w 0x14b403a85970b36 0xb9444f81208347 0x72c03d81408243 0x13dc2ad85c5126e)) (q (w 0x166c00681150242 0x165c2cc80750e22 0x1ee0d1858f0a5a 0x954014863f0795) (w 0xb9444f807106d2 0x1ec2338923010a 0x166438881a30b1e 0x1ee2cb8075064e))) (q (q (w 0x1ea090ca850a4d 0x1d438881210a72 0x2a8203ac5970b32 0x7742f0407b8422) (w 0x48629c877d03ca 0x68e2b489070e45 0x57203ac0750f55 0x25341f041c59696)) (q (w 0x79644685ce838f 0x1c920f4ca6d0e41 0x114425141fd9052 0x5640ad821c8447) (w 0x8be4858724843b 0x79628e85f103c9 0x600180010199 0x1da2001c0111069)))))) (q (q (q (q (q (w 0xcd417d424580f2 0x8fa125c36706d2 0x4429a42518172 0xa2e140871c84bf) (w 0x196a0fec32903f9 0x25d43d9428d91ee 0x1dec2878972854b 0xb3e45087c90972)) (q (w 0xbee1f983f50cf5 0x186a17ec0110e15 0x21c45b430f8b3a 0xc665228790810f) (w 0xbb418fc86f0ffd 0xcc600887fe865f 0x443914335929a 0xd16441813e867b))) (q (q (w 0x22f21a3c5750e31 0x14321a4c381070e 0x70c4de422f845e 0x4411743558d62) (w 0xd6e008872086b3 0xa7a1c3c0110ca5 0x17c43ff429f8456 0xe865048074873b)) (q (w 0x28321d2c52f0bf1 0x76e3be82ff03b6 0x2c08e8705121d 0xbfe59d8a0c823b) (w 0x6fc0ff818b107d 0x7fe1648b688317 0x3bc078831b0d8d 0x106420f853281df)))) (q (q (q (w 0xc6e0e18a9c81e3 0x1efa0d1c4af0345 0x1f2c3e387c502e2 0xfe439543af8f82) (w 0x1c2c4d483dc8767 0x6321dec7230cae 0xd5c571418d85da 0xf062f587ac86af)) (q (w 0xf16008817b0ffd 0x1f8c3e043c790de 0xf4e0df85148797 0x8321f2c5f70d91) (w 0xf7a106c62b0c92 0x102e1fc83f3818e 0x103e044861510e1 0xcdc1b184d3059d))) (q (q (w 0x17f2167c2df13b6 0x28a444543638f32 0x104e25588610952 0x1eb43dc81710f5d) (w 0x1ee220bc7b50f66 0x443da87b30346 0x9a60ad82688347 0x208220cc46f10e5)) (q (w 0x1634038441d87ee 0xfdc251407185c2 0x107e042814485c3 0x514211caad15cd) (w 0x10fe41581448867 0x2a52220c59f0f59 0x17cc42744598376 0x11de23b8a1a88e7))))) (q (q (q (q (w 0x21020dac1b50805 0x17cc111440385ae 0x11962f784648447 0x17ea01ac5f70069) (w 0x17bc44b447988b6 0x5f60bd817c88fb 0x22b205ac0110169 0x1084078448b8bde)) (q (w 0x10862f8875c81e3 0xd5224bc5ef10a1 0x5ec0d143558016 0x127600886e88347) (w 0x198201ac5ab0069 0x440be44a18bea 0xb5e16b864482fb 0x12521a3c5ef068d))) (q (q (w 0x5ec24e411f823e 0x9b6069826c892b 0xf9224ec10d027d 0xb1c4fb43e587ee) (w 0x134e15a8a5a8973 0x1c2a26cc4fb0ab9 0x1db40c544ed95de 0xe461c8815c89e3)) (q (w 0x1552278c4f115ad 0x2a1c2978559032e 0x13e629c89b8832f 0x2afa27dc1970981) (w 0xbb41ed450d8b16 0x111c53e84488a27 0xd9417384ca8a4f 0x100c0b480610a9e)))) (q (q (q (w 0x30c488436585ae 0x21540a287830a82 0x22418c453382f6 0x2243b480870236) (w 0x21c4538870810f 0x135c28c4087864e 0x13c02681351472 0xd8c5208029001a)) (q (w 0x2240a18141081e 0x44c015800c809f 0x52c3d8402b907e 0xc6658784a28297) (w 0x20321edc2e707b5 0x8ac35e44d78da2 0x14ee2cc87ac8a6f 0x1516392868d06bd))) (q (q (w 0xa322a5c04b11b5 0x20da146c0110ade 0x1054534454f8352 0xfa6105887b07d2) (w 0x141a20ac21309e9 0x1ed419487251216 0x1c9227ac0110f5e 0x19c16b45558d1a)) (q (w 0x3245804567834e 0x22ac4ff83dc8adf 0xd4428345718d26 0x604264434b8696) (w 0xb8c1d24181830e 0x1e84257879e874b 0x16360d484028b17 0x17b22cac6cd0f55))))))))) (q (q (q (q (q (q (q (q (w 0x16f60bd85bb8022 0xb7e16f852f137d 0x13f40cd819901e5 0xb5c3bb81f70ab6) (w 0x169c05f87830b32 0x124068892d001a 0x1ecc0308011033e 0x146205fc2df05ca)) (q (w 0x2fe3d580bf1142 0x12c1b083a30019 0xb7c172892d017e 0x1492025c0d70f56) (w 0x2c545848a99019e 0x67c16b40bf8472 0x4455889c90eee 0x209a068c0610f06))) (q (q (w 0x2b5c3d587b50652 0x4416b8777116e 0x3ce21487b302f6 0x27f41a8837d0135) (w 0x15d44ad865f0a0e 0x1c8c19484af0af2 0x1ccc3da81a30e42 0x22dc03b8ad70b2a)) (q (w 0x10a42af817b0022 0x184079819f0f66 0x5c407409b8f06 0x18e406680010362) (w 0xa040aa85ff0c3a 0x22e4133826104f6 0x20d42f681cf0cb2 0x87c04d877702d2)))) (q (q (q (w 0x28c079819f0556 0x1eec3d980d10016 0x442cc85a31142 0xa542af83cd02f6) (w 0x63c1814500c2 0x86a00bc68f06bd 0x2cc204dca0d05fe 0x20d439182050cbe)) (q (w 0x5ec008837d0f6e 0x141432f8b46819b 0x15541af82d70e46 0x45411d40d185da) (w 0x3ce3d586d70756 0x5ec0088ac50a89 0x167c0cdc59d0333 0x229c1d584490642))) (q (q (w 0x184039806d001a 0x3cc030819a8363 0xb5c3c1419b8642 0x1ecc28c85a1033e) (w 0xeac55887770b3a 0x184008819b0892 0x66419081948337 0x1b5c030819b096e)) (q (w 0x16843c141958012 0x24f42568b47039f 0x66439183210cbe 0x1ddc3d68011097e) (w 0x11c041893902f6 0x3cc03088a70236 0x66e25b819a85bf 0x1d9433a8465140d))))) (q (q (q (q (w 0x145c23886850a36 0x1243d8885d0666 0xdec1b883770072 0xeac2258513001a) (w 0x111c38a894d071a 0xc8429a87ff0892 0x6540cd87b30332 0x157c03087ad05be)) (q (w 0x10a40bd801109fe 0x167c07981b10e66 0x73c06687328073 0x1b5c3bb859f0f5a) (w 0x24030808300e6 0x13a2066c59d0f66 0xca40cc40f390a6 0x13020cac7af0f6a))) (q (q (w 0x223a0cdc52d1362 0x13340688321095a 0x167c56387ad0332 0x5ec392882f0f56) (w 0xb5c0cf8169097e 0x25dc0be40d18022 0x12ec1e682ed0332 0x137c181417d897e)) (q (w 0x20343d841b189ba 0x126c24841cf932a 0x15d422585b307e2 0x73c3be87bd068e) (w 0x1ed428a8a870a36 0x16643dd81b116c6 0x1ee425d817d0f5a 0x20d4068819f040a)))) (q (q (q (w 0x1c9441787ab05ae 0x440bd85350e0e 0x992068c169097e 0x1b04589883307aa) (w 0x1c9441784c9096a 0x52a0bec5ed0cb2 0xaec09f41b18c06 0x21b408d8532839f)) (q (w 0xaee2d187b30b32 0xb7e115894104cd 0x1d9417a84570039 0x3dc085822d091a) (w 0x182c29987af04c2 0xb7c3ca886d0576 0x344030806700d2 0x167c3dc85990f56))) (q (q (w 0x1aa42d3878302d2 0x1ecc2f686590ffe 0x760bd80110b46 0x16640a280d70a65) (w 0x196449f85a30f66 0x246c36b40d18b7a 0x2d8a068c35d01a2 0x138c265422d89be)) (q (w 0x1c9400e882f05d2 0x16643dd817b0022 0x1e0c2d187b302d2 0xb7a00ec7ab0b4e) (w 0x16bc5b142bb80f2 0x1ee43d987b50346 0xbe4025814285bf 0x10343bf838d07de)))))) (q (q (q (q (q (w 0x22841f389db0f7a 0x1c84105835d03d6 0xb7c13380c30a82 0x5a42f6865912ba) (w 0x5ec0088725105e 0x3443ca822b0f66 0x169c3c187b9003a 0x168c2cf85990f76)) (q (w 0x20d4030886c8097 0x150415d804b05a6 0x1e542f6865912ba 0x440b4801d01a2) (w 0x168c3d9859902f6 0x167c3dc85a70f06 0x4343408602803b 0x34606f841e8097))) (q (q (w 0xf7215dc6bb06cd 0xa1406042df929a 0x2cc057823a8183 0x1c0408408815f) (w 0x8ee2b983e48103 0x1fba0f3c1e70a29 0x20c4d6428596ce 0x11541c786ec85f3)) (q (w 0x2874396430382f6 0x2b52199c1bf03ce 0xfdc239434782f2 0xd8643283a886a3) (w 0xdc617683f707bd 0x14b450689b70135 0x26c5ae820e86ef 0xe3e08488be8137)))) (q (q (q (w 0x9921d1c08315a5 0x135440043a98502 0xfbe1fd83f2879b 0xc1c1b3805115c1) (w 0xfce2a984da860f 0x1d921e3c3fb078d 0xe542b6440981fe 0x1b8c17a8675044e)) (q (w 0x152429586e70dc2 0xf400981d5030a 0x2bac0f98831061a 0x1c9441785ed0c8e) (w 0x8bc1a687210416 0xadc38b4013895e 0x7962ba81e48417 0x2062113c59f0f71))) (q (q (w 0x109a117c5f1056e 0xc3629689cb0e1a 0x1c5c421842b03d1 0x22f21a6c5750456) (w 0x1ee21cac44d089e 0x263c0f4440d8b3a 0x1faa213c22b053e 0xf841cb875507f6)) (q (w 0x11bc22243e187be 0x110622087b8888f 0x1eb2224c55f0b51 0x113e1cb844d8b46) (w 0x24f222ac565006d 0x112c1f4445783d6 0x119608c88be87d3 0x6fc519818b11b1))))) (q (q (q (q (w 0x11ce46285408317 0x1eda246c11f077d 0x7963de87b503ca 0x6da152c2a50f6d) (w 0x19457e41b78422 0x157c25e44918e5e 0x8fe2af823e8937 0x16da251c0110945)) (q (w 0x442dc44b58022 0x12f600885b2896f 0xeb2266c0110b69 0xeac3dc43ad8abe) (w 0x138e00885d28757 0x173a27ec0110aa1 0x442e845058022 0x8f62af823c8a33))) (q (q (w 0x1f3a25dc55f0975 0x443fd45258022 0x14ce2af89568a57 0x109229ac0110e39) (w 0x4439244258022 0x154600886ec8a8b 0x3622a9c0111011 0x157c4eb40d98abe)) (q (w 0x159600887268aab 0x297a2cac0110d41 0x44380459d8abe 0xb5600882d48b3f) (w 0x20522d0c011101d 0x157c10745a98022 0x16262c487b8841f 0x164a2d9c55f1545)))) (q (q (q (w 0x4444a45938abe 0x16de00888188b6b 0x542281c0110a05 0x4441341518022) (w 0x16fe00888308b73 0x20da294c0110a51 0x440bb45c18022 0x170e00887cc82ef)) (q (w 0x21322e2c0111085 0x157c3fa45cf8022 0x174e008860e8ba3 0x192a2eac0111065) (w 0x157c08f45d78022 0xf9e2af83e6823f 0xb5a23bc55f08ed 0x1d8c3dc42d78022))) (q (q (w 0x2de2af80b68bb7 0xefa0cec0110339 0x157c4f043bf8abe 0x9600880248bbf) (w 0x14a00cc0190f71 0x4414f40538abe 0xcbe008832e853f 0xd520fec01103f9)) (q (w 0x4417043558abe 0xef600883bc85c3 0x105a18fc011063d 0x157c1d744178abe) (w 0x68e2af81a2875f 0x3c22f4c55f1391 0x4427640f18abe 0x7a600881e889db))))))) (q (q (q (q (q (q (w 0x9a2269c01109a5 0x157c29342698abe 0xa362af828c8a4f 0x1ee21b2c01106c9) (w 0x44452450d8a1a 0xa2e008828a8bd7 0x159a18cc0110631 0x442a745678022)) (q (w 0xe601c87b88a9f 0x1ee204dc55f0135 0x3cc3dc40cd819a 0x9462af825081e7) (w 0x5f2181c0110605 0x44009417d8022 0xd36008834c8027 0x1232008c011084d))) (q (q (w 0x204c47444278abe 0x50c023800c891b 0x41c0a5455f827e 0x17b60a1813f00f2) (w 0x1fda2f7c8750679 0x38c3d745f18f4e 0xae44b040e38f66 0x17460bd85d08be7)) (q (w 0xa72000c0010f5d 0x3fc22d82b70a06 0x1f40e08a38853b 0x12bc58c4503800e) (w 0x11e43b245f58a8a 0x68a23cc7b50f56 0x274a2fbc7830456 0x2d8c3c145f985d6)))) (q (q (q (w 0x17aa2fdc7b30f6a 0x25641a2460d8456 0x642b985348c1f 0x185607f819c8033) (w 0x3230dc4630415 0xcd450f461d8ece 0xbf41fb87ba8c3f 0xbf2316c4990296)) (q (w 0x1eec0bd87b107ee 0x11ec22582170296 0x14e43d6855908de 0x10343bd4635844e) (w 0x14e431a89b88c73 0x14e45424635806e 0x1ddc03280028c77 0x227a032c2050422))) (q (q (w 0x83a31fc4f90c76 0x18d431f864396ba 0x52c10b85588c6b 0x1916166820e8c7f) (w 0x19260ad82c70b65 0x2074325c9830999 0x15cc0bd864d867a 0x193e3dd85390bba)) (q (w 0x193a328c21704e5 0x89a327c5391492 0x3bc098420f841e 0x52c05e810700b6) (w 0x193c30582770ca2 0x26cc2338aae80b7 0x1ec4399814b11c6 0x182c02d855f15d2))))) (q (q (q (q (w 0x25f4012405b8c9e 0x1eac3238093012e 0x1bcc3d9832f0b76 0x16409983f71366) (w 0x52c3dd85e30212 0x6d43bb80570e66 0x30c06980cf001a 0x182c0bd853900b6)) (q (w 0x193c3d8820f0f5a 0x193c305888904b2 0xe1c02f402596ba 0x12ec11585c50156) (w 0x16ec3098795006e 0x18d40a58b090eee 0xb345a482ad02f6 0x289c01282c703ba))) (q (q (w 0x14e431f4057804a 0x16e27b89ec80b3 0x14e402d89b311c5 0x17e54c877680b7) (w 0x3dc08485eb001a 0x7a2055c1370266 0x22cc03287b3089e 0x106c03a85dd0ae6)) (q (w 0x1ccc3d784871366 0x1e54115828f0e9e 0x5ec02c805b0bc6 0x14e402b85890c6a) (w 0x78c2ab4075804a 0x15cc3da85f70156 0x8ac03a85e513ce 0x96414787950e9e)))) (q (q (q (w 0x16c2f185390b12 0x1ec4012805700b2 0x26ca012c025144e 0x7a202bc8e30c76) (w 0x16343d94059872e 0x1d602b864480b7 0x1abc3d882e10881 0x1784225848304be)) (q (w 0x94166853900ea 0x15e02b87bb02f6 0xe8203ac5f10ee5 0x2ae09084c106ba) (w 0x1ec3bb89830bf5 0x9640558795058e 0xcf432f84bb0a72 0x1e5203dc63502f6))) (q (q (w 0x1ee03d85390c92 0x1df42ee85730bed 0xa7c2e2819f055a 0x14e412c87af01fe) (w 0x1d9403d84bb0c6a 0x10243d7407b80ae 0x1ec59e86428157 0x12242c4863880f7)) (q (w 0x7842f0863500f6 0x3be02b853904e6 0x3fe113862d0f59 0x15411480630d0d) (w 0x10d40018065034e 0x16c201812f0536 0x1d9405587b30e66 0x188c30986a30f5e)))))) (q (q (q (q (q (w 0x18d42dd835b0c8e 0x112c0bd8057004a 0x8443bb8217040a 0x26e403d840d04e6) (w 0x2d343ca40258a72 0x17742b9864c80ab 0x5ec0128795058e 0x2194305405b8a72)) (q (w 0x154445805b00c7 0x3bc03d8037004a 0x9603d80370f76 0x1563d58b510329) (w 0xcf440e864b0f75 0x16242ee857302f6 0x1ec29c8025055a 0x1ec2c4888b00c6))) (q (q (w 0x14e401282ad0bc2 0x5ec07f87b080b7 0x16c2ac82170896 0xab42c480570bc2) (w 0x9603d8539004a 0x15e131816f04c1 0x123c3d780eb0c3d 0x96402285ef0086)) (q (w 0x1ec202dc0430f5a 0x120c3d6874f07f2 0x18c19a83c080c7 0x1ed2031c47b0086) (w 0xde42a887b70aaa 0x32032c7af0f56 0x19453085ed16b2 0xa3c3d7839705ca)))) (q (q (q (w 0x1e0c03180c30f62 0x1d3c3ca804300b6 0x121423d84870f5a 0x10e2f184830896) (w 0xa3c02dc9430bf1 0x120c031c74f0f62 0x2bc43d840438086 0x159447240658e9e)) (q (w 0x28543d5407b82f6 0x11430f407b80f6 0xc543c387ad00f6 0x51c39984ab07e2) (w 0x1d943a7888b10ba 0x11fc24c85c702f6 0x32021c04300ca 0x24cc36b407b95d2))) (q (q (w 0x34036871e81d7 0x2342075c6d701d6 0xeec17740ef8bb2 0x3f41af837506de) (w 0x1ed414683290aa2 0x7a42b684ad148e 0x295c00087ad072e 0x7fc1558765043e)) (q (w 0x28c005800900c2 0x1a3c1ae80eb0226 0x5ec19e89070662 0xc0c17740fd8f5e) (w 0x246c3bb87ad0356 0xdbc285873300ee 0x14741af837d06ea 0x3ac05180610652))))) (q (q (q (q (w 0x151448583310d1e 0x12b453940ff82f6 0x43d683970ada 0x1ed4155821f14ae) (w 0xcf43de890701fe 0x5ec2a187af01fa 0x3ac089800b0012 0x18f41cb82f68003)) (q (w 0x40c14f40fd872a 0x41e0c8815c81ff 0x1e92090c24d0479 0x187c3f687eb0502) (w 0x9740f4412f818e 0xe5c30f85750f4a 0x1d2c3aa87610ebe 0x4de08b859c8267))) (q (q (w 0x1cea0b7c7dd0f85 0x26843d841918766 0x10fa0d5c7af072e 0x78e08989c303f2) (w 0x5e409b800d13ee 0xf4a0b9c5a502e6 0x1eda077c4f101de 0x640d87ab0002)) (q (w 0xd0c2a582e30a65 0x7e4223873483f3 0x84c07780010a1e 0x270c27480b90972) (w 0x2240df81370226 0x20fc1a3800d00ee 0x165c09b88d7037e 0xaaa000c1730b4a)))) (q (q (q (w 0x7dc32e811315a2 0x190205cc083026e 0x1ccc3da81fd0a36 0x32077c7af0f56) (w 0x7e616182a7046a 0x2e40fd819f01dd 0x16940bd808900ee 0x2e451784268173)) (q (w 0x2e6041808911aa 0xfec2da856307b5 0x15043a78495061e 0x207432b8433020e) (w 0xa840a2833d0186 0x5ec2cb81370586 0x5cc10180010b4a 0x164c109815c81df))) (q (q (w 0x177401483f2820f 0x514153824f03f2 0x46c14641f98936 0x7e60bd81f901ee) (w 0xa9c46680f70519 0x41c0fc853d049e 0x8040bd813701de 0x5cc2cb80010172)) (q (w 0x165c3dd85a50f5a 0x240420788ce81df 0x405c820301de 0xcc2000c77702e6) (w 0x103c00640b9838e 0x20c46a8a4e81df 0xaac48c85e8820f 0x4de04185a511aa)))))))) (q (q (q (q (q (q (q (w 0x207426e84730999 0x79419e85750ab6 0x5ec55882ad0f7a 0x7dc2d285970f76) (w 0x40838137037e 0x1d9422d87168003 0x32083c7bd0f5e 0x45c1508137868e)) (q (w 0x1eea0b9c1410226 0xc4425e41c783ca 0x78c09b41e5884a 0x4de0df883f0636) (w 0x1d6c0bc81e30019 0x1fac10f88cc82f3 0x13743c185d50a4a 0x187c18f82e709b6))) (q (q (w 0x108c2a08753037f 0x4dc24d817b0f5a 0x6fa0f1c203037a 0x6fe3d6854112c6) (w 0x78c0df80d31595 0x30c09b849b02f6 0x40b981790286 0x1ddc2d285970003)) (q (w 0x5ce34887bc826f 0x7a2037c45b00dd 0xe5c2e2819d0b96 0x5ec05c41798456) (w 0x6fe3ef88108173 0x1eea0b9c1730f29 0x294a0f1c74f078e 0x7e62df85bb0922)))) (q (q (q (w 0x5ec099812f0f05 0xb8c19c80d8825f 0xbd41578b2881b3 0x8ac07d80f9070e) (w 0x3e60b081670c1a 0x170207dc0c70751 0x27043bd4133833e 0x11bc4e584a482c3)) (q (w 0x80e1608b0a83ff 0x13fc0bd83e306b1 0x8463b889d2841f 0x2ac16a86710a9d) (w 0x1a0a10bc4290eca 0x8d619481a9041e 0x2552108c4d10421 0x1eb418e856f030a))) (q (q (w 0x13fc23c82b100b6 0x1a41ae8b510ace 0x16ec309865905ae 0x7f40ea833d0cbe) (w 0x1e0c0d481690b7e 0x6160bd87b3046a 0x16c3d689890639 0x7542a687b683ab)) (q (w 0x197c16b835d16a2 0x8140fe851b067a 0x8d43c181690b7e 0x85c0d4817b0f66) (w 0x7f428d81850f7a 0x6160d4832902f6 0x24320eac28d0f59 0x38420f41fd887a))))) (q (q (q (q (w 0x1a403382f4842f 0x90c124805880cf 0x66e0cd8256846b 0x1a7a11ec1c30ef9) (w 0x101c1af84370066 0xa143ea40338646 0x13b41bd81908487 0xadc24b419182f6)) (q (w 0x66c27d424988c6 0x9360bd889c8337 0x1492127c17b04bd 0x5ec1ad425f82f6) (w 0x3641d382e484c7 0xbf206cc475088a 0x5ec0ce427382f6 0x5ec0b480fa833b))) (q (q (w 0x7c60bd81f081f7 0x7b20f7c17b03dd 0x5ec0f941ed82f6 0x9960bd826483e7) (w 0x99a130c17b04c1 0x5ec3d2426782f6 0xa3e0bd86ac851b 0x14d2153c17b0a55)) (q (w 0x5ec19e42af82f6 0xb0e0bd85448583 0x1682163c17b0ac9 0x5ec2d442cd82f6) (w 0xb8e0bd871685ab 0x16fa177c17b0b71 0x5ec0eb42f782f6 0xbf60bd85ce83af)))) (q (q (q (w 0x1082181c17b0941 0x5ec2ea430f82f6 0xc560bd8a8c8623 0xd6218dc17b065d) (w 0x5ec1ce431f82f6 0xca60bd83bc8647 0x7a2197c17b09d9 0x5ec2b841e982f6)) (q (w 0xcd60bd84f48663 0x15ba145c17b0515 0x5ec06e433982f6 0x5f60bd817c81bb) (w 0x4a19ec17b0699 0x5ec008401382f6 0xd360bd848c8023 0x7e2083c17b020d))) (q (q (w 0x5ec30d41f982f6 0x82e0bd820a86b3 0x18521adc17b0c3d 0x5ec2fa435f82f6) (w 0x660bd801886df 0x15a0e3c17b038d 0x5ec0bc405782f6 0x7560bd81d482f3)) (q (w 0x8d202cc17b00b1 0xac0c5417b82f6 0x6de1e681b68057 0x5fa000c93b0001) (w 0x17143c1415782ae 0x2c6c006417f8f2a 0x1e443bb4235864e 0xf142b182de86eb)))))) (q (q (q (q (q (w 0xa04063828b04be 0x1bac26184fc84bf 0x7ea140c24f05ee 0xcb4509428b943a) (w 0xa6401f829a85bf 0xe5644887b4865b 0x3be3a3829301dd 0x8e20e7ca99039d)) (q (w 0x55c3c8439d819e 0x146c1b741578396 0xbb400b83c4874f 0x7060e08b4e802f) (w 0x99a1d4c4c30ad1 0x179c00643b38cb2 0x6840d3846a877b 0x16f4309829b0b82))) (q (q (w 0xf3629b8764878f 0x99a1d9c3b30b79 0x2cd42b443d382be 0x743bb43db9172) (w 0x100e481831087e7 0x1d92203c08307e5 0x50a0a3c733028e 0x34203c0e1080e)) (q (w 0x35c11c83f28813 0x17121f9c0650296 0x16c1f9441b82e6 0x35c20383448843) (w 0xd161f984210e82 0x101e102855905a5 0x1dda0a3c1470e9d 0x82c3de44219612)))) (q (q (q (w 0x108e3ca87650f76 0x21e4254844b11de 0xd1425582270822 0x85610a8776868b) (w 0x1022208c0eb0f6d 0x51a204c3451236 0x179c09f80d709ae 0x35e1a28409022e)) (q (w 0x1de403143f387e6 0x18e1a280d707e6 0x35e0be88e70581 0x55424f81d309c5) (w 0xdfc12d867909fa 0x9ec25e83850afe 0x22d4375870704fe 0xfdc131824f0622))) (q (q (w 0x74e2ba83e482fb 0xfe01f8041063d 0x90a020c1b30eed 0xa1c3bb41b385da) (w 0x626256818884b7 0x5a45a3845504cd 0x1e24163878c850f 0x62c3bb431f8f0a)) (q (w 0xd160af82648317 0x2534511830b01f9 0xe7a07ec3c504e6 0xd3c22e837301da) (w 0x3b616082730cae 0x195c1cfc35b0795 0xc7e18f82c1018e 0xf021e5c6050c6d))))) (q (q (q (q (w 0x43c10143f38cae 0x80e1fb828e821f 0x5f2204c3f705f9 0x14b44da417d89be) (w 0x10ce1fb844c884f 0x249221bc3ef0e9d 0x5cc333443f913e 0x112c238846f10ba)) (q (w 0xc62214c4990852 0xff418c42fb85f6 0xc661b683730cf6 0x113e3f08aff0ddd) (w 0xa3c1fe84010a51 0x1006127871508a2 0x11560d285230a11 0x29ba20cc4770831))) (q (q (w 0x7fc398445d81e2 0x8d6238823483ff 0x16c43d685a70bed 0x1abc3ca827305c2) (w 0xc5c3bd4467849e 0x217a18bc52d10be 0xb820c4c19b0312 0x14fc15d446b941e)) (q (w 0x14b40ef843e8577 0xe43b441df8676 0x10d453584e28073 0x10fe1f182a4886b) (w 0x22f200cc38d0031 0x5f43d6447386fe 0x6343cb417d80c6 0x185a23ac79f0f36)))) (q (q (q (w 0x3c002c06b000a 0x32c4588b5a80d7 0x163404a82d688ef 0x1ad4170844c812b) (w 0x2bc09f4479878a 0x103c403894e815f 0xd22044c8710112 0x4c4a843498c66)) (q (w 0x142c2b982888027 0x112c215842d03d2 0x2520f4c26312b6 0x15d420040958352) (w 0x21c441d80888513 0x1b3402680888857 0x23c0ec404d90e2 0x23e3e8880b056a))) (q (q (w 0x76620785030019 0x103e09f80c30651 0x114a23fc37b0e5d 0xd0429344538d86) (w 0x92208cc00b0232 0x164226424987ee 0x2b221a0c22b0aea 0xff423940138026)) (q (w 0x7e217ec38505fa 0xa3c07641f9840a 0xcec43f89fa81db 0x11363a9828c87fb) (w 0x118e28e84630bad 0x11ce19785910b85 0x646197819102dd 0x16345b1890906dd))))))) (q (q (q (q (q (w 0x1314188432f8352 0x25741d484cc8907 0xc0a1d4c22b0aea 0xfec12f448592c6) (w 0xfa61f4819c84bf 0x121e3a680c708e9 0x1ddc2328a990019 0x5d43bb418f831e)) (q (w 0x20e041877682eb 0x1dda045c1eb0115 0x8043bb41fb83f6 0x84e10987768403) (w 0x86a0e4c1eb0391 0x6f43bb421b83d6 0x1f603e8776837b 0x1dda03bc0770eed))) (q (q (w 0x253c3bb41f783ee 0x124648e8776891b 0x1dda09ac1350eed 0xc043bb4497923e) (w 0x126e52087768603 0x1b9224fc59d0eed 0x9ac3bb44a183d6 0x1296558877684d7)) (q (w 0x1dda25ccad70eed 0x8e43bb44c1916e 0x130e2e687768473 0x27ea1f3c1eb07cd) (w 0x7ac0ed44cd83d6 0x5360f5814c83b7 0x1dda1b5c36b0eed 0x7ac4a444db9092)))) (q (q (q (w 0x138e0f585da89bb 0x1c6a276cb150eed 0x22643bb44f183d6 0x13a6274877689eb) (w 0x1dda0dac1b50eed 0x21c43bb44f79176 0x4760f5811c89f7 0x1dda10ec1eb0439)) (q (w 0x9b43bb433f867e 0xd8e1b1877684db 0x1dda043c0870eed 0xac3bb404f809e) (w 0xdde0f583768057 0x26a0dbc1b70eed 0x1b343bb409b83d6 0x2fe05f87768a13))) (q (q (w 0x1dda079c0f30eed 0xe3c3bb40818102 0xcce1998776871f 0xd321d1c3a30eed) (w 0x233c3bb41eb83d6 0x140e2818776869b 0x1dda1a3c3470eed 0x43bb450f9276)) (q (w 0x148e51f87768003 0x1dda0e7c1cf0eed 0x55c3bb41c18382 0x149654b877682af) (w 0x1dda17cc2f90eed 0xe743bb40ef81de 0xa2e1458776873b 0x1dda20ac4150eed))))) (q (q (q (q (w 0x2243bb442b8856 0x7660ec87768113 0x1dda026c04d0eed 0x18c3d6446588ca) (w 0x25c04981f08a53 0x2a0204bc14f0127 0x16da00fc09f003e 0xa62093c12b024e)) (q (w 0x9ec1ed81a1056a 0xa3432c8613120e 0x4ae11585bd0582 0x4962f58125070d) (w 0x23e20f8c4bb07f9 0x13dc50a816905ce 0x13f41c582050e66 0xb9e26f85150a36))) (q (q (w 0xe2c16b806b04cd 0x40c080804f02d2 0x197c173819f053e 0x16f416086eb0cb2) (w 0x1edc3d7822b0b2a 0x12ec3ca87b30f62 0x24c43dd81f106ba 0x28340fb814480d7)) (q (w 0x1e54497829f01ee 0x11243be819f0a06 0x7c625d825907ce 0x197c319406b80d6) (w 0x13fc26f82c105fa 0x81c0f642e78b8e 0x16f406b86470342 0xb9c294816909be)))) (q (q (q (w 0x1ec43db804f02d2 0x1ac27f87b30f76 0x126a035c9310f2a 0x7b603580d7862e) (w 0x1eac1bd85611419 0x7b603581ed0f62 0x197c173c9e90991 0x5a40ed84ad0582)) (q (w 0x1ae03581ed0f66 0x7b61fb89e90621 0xbf603c831706d1 0x1ccc3d6833f0e9d) (w 0xc541c583f7080a 0x28643994317810e 0x5a41c5833f8996 0x208c26f882f062e))) (w 0x1ecc3d887b70f7a 0xf6e498806b0f2a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961924054142260064706606),(1,463901001410535438),(2,2877773149089082458118),(8,66499000275189672045895722),(9,4036922185888840249218562394648995687376961574),(11,463918595677175822),(12,5030617002328098758378705537097784),(14,1761327),(15,70428415458705789296976014),(18,139104395567159),(21,8670866033783203774510),(24,792726453418598542),(25,258938448241298791826545500775206501218662569782427654),(26,1035928528602734689),(27,2039922),(28,129207314800754),(31,58830448975883),(32,102815948431406),(33,1139532211961094177),(34,100065759387671),(37,14698127495),(38,8634112168222302584878),(39,15772278830),(41,76473450479738445626982515),(42,70730646931632093450600495),(43,767611684168065468537604784168),(44,522480784801194034),(45,14429692049),(47,10268762158),(49,1761313),(50,123155772538913),(51,1751943688910684175),(53,76473708734158226540937271),(55,104576695600647841765367834),(56,1139547609620979900),(58,9150593986733705986141),(59,9731956782),(61,84122438606986),(62,9597706286),(64,8486434621845811585070),(65,9597673518),(67,14698537006),(68,1053956124741550126),(69,7600707155339020124207),(71,174853943860758061789782760731833536081971892958446160900102897681),(73,1360112928539549713),(74,91277847448039477437915153),(75,91284524917181034814210072),(77,76473708761182567714938927),(80,8301827559072893902988),(85,119857236893723),(87,1058466322848104595),(90,1117019163707097185),(91,9335169526510873321587),(92,47834259308566),(95,132501419991086),(96,6752323568832181616776),(102,9597673586),(104,113811735658631),(107,76473708761182573487054894),(108,581898015048859899945064489075),(110,74961665795205130460020768),(113,109416273159295822887477290),(117,9799065713),(118,309519467786268800557179781152),(119,113809990819886),(120,9335110970919087186035),(121,71031291678273249297186862),(124,34760565182894980355907613),(125,93696215596118192817561625),(126,284757040223115862520848039968),(127,4243160996958571937803),(131,9298140883638408863804),(135,102816485187731),(136,126458200178759),(140,1058466323317743731),(142,8634062628076712517679),(143,8080637777418975797363),(144,851282596369686643),(146,3947868971642803986461),(147,418867204294189085),(149,20771641892938202008934586470543843375),(151,623996741244247920398138277975),(153,94012271190042),(154,129203757473838),(155,8523359635189950996526),(156,1558330689328922698),(157,84672462856327),(163,85772108693537),(164,13892935819),(165,123155772473377),(166,467997858884264295008499187759),(168,111234457600773039487164461),(170,222104838832168),(171,4746653355894328151246808166744110),(176,1117025214578606279),(177,31131758528153741401669642),(183,8265105228602035347534),(184,111829881547431942942285874),(185,138550948626493),(186,100616522227758),(187,7140032177226189398194071995605024),(188,37783175023969513712836634),(189,517963990765641781),(190,37783396483986388672765985),(191,837769593967050778),(192,1612345298024603689),(194,8485984209099603533871),(196,886441541578812011424101752902),(197,1058448727105191982),(198,103367400792108542871592982),(199,14698094638),(200,41875225656876670220566574954529349664),(201,13577348635934797389872),(202,8634112174271494742030),(203,1085496717980836020),(204,1035945567341592590),(205,9335137998015014060238),(206,517964540790104090),(209,1053968764427460658),(213,103371422700243762840789017),(215,32038452888361113923944458),(216,1008926722719072289),(217,569520125813064405312535650375),(218,132502762119214),(219,1085496718316118062),(222,102815813951534),(223,9298276029016866521177),(224,1062978719373680686),(226,1121528814205567148),(227,9298276037814301646908),(228,1053936882281431087),(230,3911088088881111302171),(231,707149264204152878),(233,309521584070576447957741535264),(234,8634058128876406464538),(235,563013731606028348),(236,8671005656369452859438),(237,9335137998015013797935),(239,1139543212648259791),(241,1116976276310638614),(242,113652309244507547402813528),(243,9298240006267967348906),(244,5131915129939209256279175743225883),(245,11142482000992471924750),(246,76473450479681262699864120),(247,1360113478899417102),(248,626472622171607642004544970807),(249,1360112928808026126),(250,1695883),(251,97318255845422),(252,69520835506151994505420842),(253,96768433111086),(254,9335115471219240378523),(255,76473708761182573487202523),(256,96768164479022),(257,4612231007314721300512),(261,4612231017210392829981),(262,4132304886632685076520),(263,1035891143395065898),(264,12282208401),(265,132503030800430),(266,132503030603822),(267,118211392782471),(269,797231703320035375),(270,131953543487535),(273,12987070831177367224352),(275,1761394),(278,886401642377635721902182293551),(279,4612194957624229470234),(280,1139531116342124698),(282,8670983144970063683718),(283,842273747645841542),(284,10067517486),(285,74051171000361621890990112),(286,9335137998015013806219),(287,819754100241612915),(289,8486511197880870289497),(290,129207314800785),(292,309521584070576445207083221021),(293,1040451924674601102),(294,563003285842837578),(295,413),(296,950359589014364275),(297,842273747041992855),(299,1139543212648267957),(301,842268248410013742),(303,544998782669348889),(304,1396146674501828646),(305,416),(306,1396146674501730326),(307,1396146124410372118),(308,9334894774494520754291),(309,139104395567150),(310,84672664100910),(312,15772278923),(313,53332488683552),(320,34156139364758386114945066),(321,4427475311459307946008),(322,8486511163792654278743),(323,59489240974877389944358554225391034390),(324,309521584070644009649404862496),(325,76171182131347187247136814),(326,563016481593032760),(327,563003285842886688),(328,1135030815786868892),(329,13892788359),(332,1414163272303001642),(333,1414163272303001626),(334,940939013525403961419945697309),(335,517946396431958042),(337,13909362977973501091862),(338,13208949747138566045766),(339,544983387359035417),(343,66528238829624),(344,11585118260682304167978),(348,119857237205085),(349,76171477306278366437564558),(350,14698381499),(352,420),(353,424),(355,4243215057748501389391),(358,517972787932479526),(359,132506923425997),(360,9298001285247925452954),(361,131951059410991),(362,63779392733266),(363,463901001343385614),(366,220457719136328),(367,13355924648407215857675),(368,12987052816778924843040),(369,563016481593065532),(371,108208195993507317894889510),(373,14429593735),(375,517972787932512298),(378,213856219643910),(379,26391433527334),(380,12282028078),(381,1010265462141119307110360383520),(382,76473708761182573487054993),(383,139104396075177),(384,968387731553083438),(385,544997684231733304),(386,13892706350),(387,4746653365566915461945483857084550),(390,76473708761182572614697112),(391,563013732679901276),(392,66527433523256),(394,1135026959375073312),(395,76169964132765837589594144),(396,123323420671536547729367072),(397,463919145969901590),(398,108202698242195238399959087),(399,569518312129322200471960215577),(401,28723617905),(403,14698537099),(404,66194370657973198062354454),(405,93469629595694),(406,1414163272303001611),(407,7261850426733050246319304941690927),(408,1022573837773095336522956595222),(409,9298240006267967332398),(410,1053962166820683855),(412,11437373171306787553299),(414,37783396492986988374745143),(415,13208801059080421818384),(416,69820078313762045165002807),(418,1396207697464320022),(419,127005002620974),(420,7261384920476626684954891247730705),(421,199018786078797),(422,842267148361449518),(424,106390084357094681826557981),(426,8670811987839701573747),(427,111611974221965),(428,4612231017210728374301),(429,517963990832963606),(431,4243165518152532975645),(432,15101288601),(433,1058459724167700526),(434,7261850416460390540085379914391594),(437,1085468126852767790),(439,517973337956999210),(440,103367622153040725921095702),(442,8633913987295756763182),(443,9335137998014610800687),(451,481918149437308975),(455,10537230382),(456,1139531664017686696),(458,128655343083563),(460,15101141129),(462,84122505715758),(463,846820508149536170096974290966),(464,9335174030111171772494),(465,1058448726903808046),(466,9187564045424532250829),(467,1067416340786896938),(468,62481221061005004897964556338986418231),(469,120410684416114),(470,963886882650996851),(471,7505070978810781986970028349177906),(473,30239925518358),(475,8634008574435555172495),(478,84672194420870),(479,579422134970316159343226077299),(480,12618554848791562485782),(482,428),(483,18136064257743956060880902),(485,162179173138438),(486,47152719195987748139262007),(487,120409074057386),(489,1396207697397170198),(491,120960977551494),(492,16174129201),(493,5030631863957349661212819539288096),(494,1540279456911474710),(495,1540279456911376406),(496,846825948315481241548315213846),(497,128658296430691),(498,36574286124867380379582496),(500,1032518461565258786913173037082),(501,123709890977992),(502,896306371543924372040243961903),(503,12618117929805699014681),(505,15533140412437671641110),(511,1837521980254421017),(512,309521584107537497796823965728),(513,1085464275340427320),(515,129752036155439),(516,307045703955184262902547406880),(517,12618009843414642122777),(518,1892466),(519,8080367511959618904096),(520,16107323535),(521,139104395993295),(522,9335137998015349202990),(523,111834272426527470155358258),(524,76473708761177075190784115),(525,76169189527141825707958298),(526,113643491678320666228826199),(527,113809789468807),(528,132502560841774),(529,9298276008122253205596),(530,931039717331005828323848421448),(531,9335137998015349358749),(532,114856254893638867550675059),(533,128656753508398),(536,1558296054712647754),(537,127001713975385),(538,7708172374925484602595248007774234),(539,12618257560086986145847),(541,76171182126839191989092411),(543,108207716346633456483983430),(544,933974),(547,1139534415481421978),(548,1117019165787865203),(550,614085967227338115002395418680),(551,7018268385895135562577349572223002),(553,15772434571),(554,13356005718149585920045),(555,8670987639222432776239),(556,1085496717980688557),(558,9335110970915060654195),(560,1824026575072108616),(561,114852565058373787259985949),(562,14697979950),(563,4746653355892077396243494369435680),(564,37480131907821365445066780),(565,871580820129416288927610495008),(566,16711950555),(569,7140032177226189398198473196314656),(570,6937153602761000625204830342168598),(571,503637012845616319352831089184251855388682),(572,1040398040886378528),(574,113643639274792352479641625),(575,69519949891255685779677223),(576,16711950493),(577,4464575984982607462439),(578,1013376444195987512),(579,56829162313818117121844618744367104055),(580,1008927827197239452),(581,309521584070549423609117614102),(582,8633913987296629211182),(583,11437499272096421175318),(584,103915459821614),(585,138548934877277),(586,1116992773346967574),(587,93469830922286),(589,13893156910),(590,14698127510),(591,6899902023371278147630),(592,76473192009122788559372335),(593,1585320401323098144),(594,9799065646),(602,1693419988130136120),(603,1693419987324829752),(604,71032730812578761746235438),(605,15436898419),(606,1693419988130267224),(608,113809789468718),(609,8707921662516351344686),(614,8670987648569691291695),(615,1139543212648358115),(616,12282208403),(617,14020088509751536082989),(619,15101255837),(620,1085497266058690729),(621,1058442679187234862),(622,8633918497493259206703),(624,12282183827),(625,70729060223369592003510319),(627,1008919578443644982),(628,1058448728715903022),(630,10335952942),(632,1053956123802296367),(634,96767426256942),(636,139104395952301),(637,13892796462),(640,14698340499),(641,1058472368484212782),(642,1711436585663037500),(644,1035941725963894830),(646,1139531664151781490),(647,14429937710),(649,12618036865563303231567),(652,1711436585662906428),(657,8633913992795328397358),(658,10067435566),(659,8080637785666051260531),(660,704545),(667,37783396492986988307603485),(669,2039894),(671,9298244509316563935374),(672,136351656902713),(675,113809789468817),(679,481918149437284378),(681,940939013525403965817992208413),(691,3800385095994014294027),(709,8634112156672665083962),(710,91277847448039477437923375),(714,3383355),(719,7626493056676983223126425174900808),(729,9335169523759611019379),(734,432),(736,32989308600346),(737,871584748658467005220858331168),(738,517946946456313882),(744,623996741465770981068261556284),(745,7140032177226632345236223594078240),(751,6936818044912748806259),(753,16980074653),(755,10335953035),(756,6899902032168378056819),(757,481917599077490714),(761,856720399398518237010145697818),(763,8634112154473709068347),(765,108207494967663784778072111),(766,12282159242),(767,213308745809960),(768,1228827),(769,14698127502),(770,222652312666118),(771,224851335921670),(772,224853617901608),(774,4243233054552609906714),(775,86321931567238),(776,2810167),(777,3547451),(782,120406322323590),(784,3186971),(788,3318049),(789,216057524879400),(791,220455571390504),(792,216059672625224),(803,3547439),(810,1080987069697179706),(812,3547447),(815,3449191),(820,16107962512),(822,94905289007702009469853725),(827,3285347),(829,224306009833544),(831,14161232019),(833,1499250),(839,3514703),(852,3514715),(853,114852565094406983399596124),(858,3514721),(865,129207784136843),(875,9799065678),(889,132506990731465),(891,13892796551),(894,36573880323514957748928556),(900,1499222),(905,579425459663930110096941596806),(911,9664602191),(922,131956429406352),(927,1053955572166901857),(928,123155504037921),(929,1058470170803527819),(932,16107815056),(937,1117015867252736089),(947,14698029195),(952,12282110087),(954,921139219441970303187357696050),(957,1117025214578606280),(958,1139543212648317098),(959,13651153631026661179442),(996,2040035),(1005,15101190286),(1006,7896134288640320413774),(1017,1135030266030686301),(1020,114852565094406981922807837),(1025,14698004614),(1029,11142315338119512449038),(1035,1859767),(1037,120410617757883),(1038,3449209),(1039,1837521979918901324),(1042,4612194984015730008106),(1046,3099395317540793450536),(1047,3481959),(1058,113808983547975),(1059,13892698183),(1061,113809050968161),(1067,6936818045460759527558),(1072,16980386011),(1073,1139543212648317130),(1077,16711950489),(1083,16107307105),(1084,16980386007),(1085,3416379),(1086,8264992611671437213754),(1089,10537361542),(1090,94909975052706117683920943),(1092,16980385945),(1097,3481903),(1107,14698111110),(1111,138546586230899),(1114,3416445),(1116,11437526291494759424041),(1118,213310893555784),(1121,10537345171),(1122,12550611091),(1123,12282183833),(1124,84121901645882),(1130,12550627462),(1133,995415378242396298),(1135,120960977617083),(1148,13208413754460270542886),(1150,1139544862318485692),(1152,15503843463),(1155,3449203),(1157,3481963),(1158,139104060407989),(1159,8634062630277010899082),(1161,11476877451),(1165,14429937811),(1172,1139539913509298381),(1174,14430101639),(1175,14429642890),(1176,16107962574),(1178,84122774093958),(1186,113809789468811),(1189,100615649910926),(1190,3514711),(1194,1918659564040838266886),(1196,10268893322),(1197,3416427),(1198,11437499272096421175334),(1199,986406529451376782),(1200,12765628834750780792858),(1201,1843289),(1204,12282183818),(1206,981886983818403975),(1207,13355827335),(1209,1035945575932575944),(1210,13208413754460270772294),(1212,13893189777),(1222,1117015863091470423),(1223,120960976576539),(1226,16107815009),(1227,8486466158039527440518),(1232,12618009843415447429145),(1248,132506990485703),(1251,120960977617053),(1262,1117016417008943256),(1268,139104396075113),(1272,13892796561),(1276,986399382491603098),(1278,13208413748962376736809),(1280,13208765035231608365154),(1281,36272091640008665385730100),(1284,1139543212648243404),(1286,139104396075184),(1290,13893157009),(1291,8043618171438351753274),(1295,12618090910408166268950),(1296,86321730314382),(1297,12618090910408166268998),(1299,16980582625),(1303,128657558978707),(1304,12282175630),(1305,102816485294234),(1315,8670987648019868237962),(1322,1135011021960085660),(1323,98416425255046),(1328,13893034119),(1332,111829918476942290041921591),(1335,139103322177693),(1340,139102919409821),(1348,13825351777),(1349,15034073201),(1351,1058469622188712090),(1352,12550643862),(1357,927843787484176442),(1367,13825220625),(1369,15034073105),(1370,15034073232),(1371,13825605729),(1373,806229005225246854),(1376,103367622207080622914215958),(1380,13355929156955920621615),(1384,98416626581638),(1390,15100780697),(1391,7651057735),(1394,15101288605),(1396,10268844167),(1398,1135020365459718241),(1401,132506654679185),(1403,100616522383502),(1406,8486430115490425069607),(1416,15089702393262884872232),(1417,1842038771873669164),(1421,1058466873409659027),(1426,136905372541104),(1429,891425031574052344718489354278),(1433,16711950540),(1435,8195009592078595304595239553302568),(1448,113259361722383),(1451,108207236141237370949656623),(1452,86321730297995),(1455,1824007880823758854),(1456,98967926169768),(1458,11437733490063571353655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec43db817d0f79 0xf6c035817d8f66 0xfdc22043db8f76 0x21c3d783150512) (w 0x1eba1f3c7bd09fe 0x11ac18a43fd899a 0xf9c00e87ad07ee 0xf6c2a1824f0d5e)) (q (w 0x12721f3c06b0f62 0x1d943d7854112b2 0x13fc1ac82890752 0x1ec43d983db0a86) (w 0x16f432c824f0e0e 0x1ac3de82c1120e 0xd6612c85030f2a 0x1eb408883f701d9))) (q (q (w 0x1ec41ac822701db 0xf9c3d5806b0f7a 0xb5c2728b1086b3 0x181c178800f0996) (w 0x98413280a50442 0xb0432f85bd0cb2 0x181a007c56702d2 0xb5c14c80690452)) (q (w 0x3c58981a1056a 0x184c18c83590ace 0x1eac12785bd0d5e 0x1ecc3d887bd07ce) (w 0x1cca007c06b0f2a 0xc6c061837b0472 0x1ecc294804f0f56 0x4f403082d680d3)))) (q (q (q (w 0x53a052c0f7052e 0x1bf431586270702 0x2941e382b5056e 0x15fc2c080c30196) (w 0xabc132826109ca 0x3ec0b483f70622 0x29629485bd0cb2 0x1e5425d833d07f9)) (q (w 0x24c2d7833e827b 0x4f401c87af03ae 0x197c2de864702d2 0x25a049c7b30582) (w 0xad415b862b0c4e 0xa6204bc5bd0c8e 0x32c12e89550342 0x24c3d5831b0ace))) (q (q (w 0x29413f827b012e 0x196430980fb0672 0x1ef403481690b7a 0xfdc03587950f66) (w 0x52a007c00f0a52 0x3c3d840699186 0x22242a0400f8f76 0x1ecc3db848500d7)) (q (w 0xc32049c00f04b2 0x4f653784d715ba 0x1eac0f88adf0311 0x24c3d981ff01ae) (w 0x24e00782c10cbe 0xf5406bc01d0f59 0x16f432c831104ca 0x197c26f816911f2))))) (q (q (q (q (w 0x1edc03581898582 0xb9a035c2590f66 0x76c25687b302d2 0x3c160865f00d6) (w 0x24d40e7406b8126 0xfec220409380be 0x75e049874f039f 0x2ac22d81330869)) (q (w 0x1aa412787150f5e 0x5cc099c765078a 0x1eb4088843683e3 0x7fe26b8add009e) (w 0x1eb41f783610e9d 0x2534099822715be 0x7440d74221878a 0xa64282827f04f6))) (q (q (w 0x8ac2ba83a9065a 0x5cc02787ab0442 0x1e543d987bd03fe 0x93c38a870709fe) (w 0x25342de86130cb2 0x3c1608907078a 0x1143d641af80d6 0x11020e8c4d715ba)) (q (w 0x5cc0998361008a 0x9641d4826503a2 0x16f432c824f0e0e 0x1ecc3ca82c1120e) (w 0xd840f841338f7a 0x5a4099854115ba 0x9643ca87b30f7a 0x3e03581af001e)))) (q (q (q (w 0x1eea035c4c507dd 0x4ce2cc800f801e 0x2ac4d080ef0e9d 0x21c3d783e9072e) (w 0x1e543d887b71512 0xdc1e2894d04c6 0x3be00785990f5a 0x32c17a86f90b0d)) (q (w 0x40c21883bb048e 0x29a413082670672 0x8ac0b483e9072e 0x171c3ca87b30f5e) (w 0x1aa42de865904c6 0xc841608907078a 0x16643d6827108ae 0x3c2d584bb099a))) (q (q (w 0x24c400780ef006e 0x6be01b800e81df 0x3be0778a27001d 0x320f8c04f1261) (w 0x28843a780f5005e 0x30c074807916b2 0x99c3b2873304ee 0x154c1f8838b12ba)) (q (w 0x1ef418a87af02d2 0x133411587b30f6e 0x1c543ca84bb01de 0x16f43098659049e) (w 0x1ec44ca83c50d52 0x18040bc40e983e2 0x30c25d84cd0f5e 0x8ac3d9816904ce)))))) (q (q (q (q (q (w 0x3d62de86590f2a 0x14a407787bd1262 0x5ca074c1f101d2 0xa2c0cf829915ca) (w 0x63c022826702be 0x1eb432c87950456 0x12ec2de86130b32 0x96400780ef01d2)) (q (w 0x7c60498044831f 0x1ebc2a9818d0eca 0x1eac2cc87ad031e 0x1e5412c8503009e) (w 0x1edc19186a9129a 0x1c5407787bd0f66 0x3c2de8613049e 0x1eb4435804481df))) (q (q (w 0x1ecc0b482670b32 0x9643ca822b031f 0x3bc2de865901d2 0x3a60078037001e) (w 0x732077c32106c9 0x9342bd817907ea 0xe5c53487bd062a 0x166416787ad0742)) (q (w 0x21c3d7835d09fe 0x166407a87ac839b 0x1ec40e681db0f7a 0xb0448380e90f2a) (w 0xe820e6c4bb001e 0x3fa0ffc35d1252 0x7340d740ff834e 0xcdc2618558835f)))) (q (q (q (w 0x3d429441cd8a5e 0x13c25d81ff0f7a 0xdc00780e9035e 0x73459940f5801e) (w 0x6be07480f5001e 0x5cc3ca80ab0b89 0x12ec0ff84cd0902 0x3c07480f5035e)) (q (w 0x23f207ac00f006e 0x84c5b082ad0b1e 0x1df40cf8a0d0532 0x256411c8ab6835f) (w 0x1ec4088840b0e9e 0x140c1e2894d0f5a 0x3d400782590b32 0x32c30382fa839b))) (q (q (w 0x99c29d836d0672 0x1ef411581690ace 0x1e543d987b10f56 0x16f432c824f0d5e) (w 0x12ec0ed800f01ea 0x207a0ffc1cd01d2 0x1b5427782d905b6 0xce40c380cb0c0e)) (q (w 0x159c18e895d04ce 0x1ec43d5822b02d2 0x16f432c87950f66 0x7fc29482c10cbe) (w 0x73407485430b56 0x1cca0c3c00f01ea 0x61c01b405b80b6 0x3c2368187801e))))) (q (q (q (q (w 0x6340e88764839b 0x1ef40e687af0aa6 0x1aa409987ad035e 0xf1438a8613129a) (w 0x1eac115824f0b7a 0x3c12c87950f66 0x12ec0c380f501d2 0xcc2bd85188267)) (q (w 0x2b741898173142e 0xb1c06380cb0192 0x1e6c23a8487072e 0x1eb418e82ed08da) (w 0x1e7c3cb85990f52 0x76c0c384990b56 0x93c38a84bb01d2 0xf14354894d0d1e))) (q (q (w 0x3d409982c10cbe 0x9640c74033801e 0x3c2de8659030e 0xdc09980330456) (w 0xfdc07e400f801e 0xce3dd87b10f5e 0x1d3c049c38f0125 0x3a07ac76501d3)) (q (w 0x8e438f41338b46 0xe7438f41878186 0x99c0af8135001a 0x17c02787ab030e) (w 0x16f415386590e9e 0x1edc3dd822b0f5a 0x220a027c1330f2a 0x8ec47e413580be)))) (q (q (q (w 0x1eb412b82cb0896 0x9420a85a302ba 0x4640f8848e830f 0x114438787af0cb2) (w 0x15d41fb83e5096a 0x61c2d187bd0f5a 0x24c2a0418784b2 0x61e3dd8259030e)) (q (w 0x60c19683cb00ad 0x3244ae84b7055a 0x184c40e88fd0196 0x1acc2b983310cb2) (w 0x128c1f286b90d5e 0x1eb412b83f70896 0x9420a85a302ba 0x1eb202bc22b097e))) (q (q (w 0x168c3de849303a6 0x33c05d405780ae 0x46428b800d0872 0x3dc055819f04da) (w 0x48412a829b0532 0x27a425e40bb855a 0x207405d88fd0ae6 0x128c35c86b30c26)) (q (w 0x1eb412b83f70896 0x14b420a85a302ba 0x8ac0078259004a 0x1ef412487ac8177) (w 0x15c2a080bb0b46 0x1eec3d881870eca 0x1e54027800f04b2 0x2ee022849480af))))))) (q (q (q (q (q (q (w 0x48629482590126 0x4840a580bf00c9 0x13c02b87950456 0x2dc50484aa80af) (w 0x1d3c24587ae8243 0x15043dd81d10f7a 0x2b7426b8ae50f5a 0x11f209ec259027a)) (q (w 0x15043a780450546 0x14dc3d687af06c2 0x9643b287bd0b46 0x4f40078121030f) (w 0x1eec02780570f2a 0xde42358032809f 0x1edc3d887bb1262 0x15c09987ac80af))) (q (q (w 0x3c25f85950d5e 0x11c44e340578f2a 0xd043bf87af071a 0xa9c3a7845d0f7a) (w 0x15c11581330f5a 0x1e5416089070f76 0x263c3d7413d801e 0x63e3bf822f0896)) (q (w 0x129c3d7844b06bd 0x82a0d7c0f110c2 0x6bc3de83cd031e 0x4cc3d682a70e9e) (w 0xb04483813d0eca 0x1e5411587bb0f6e 0xcec544405780ae 0x3fc23b413d94f2)))) (q (q (q (w 0x18c3d783c10192 0x9144ca40c98a52 0x4aa07fc7b10296 0x7363de818f8aea) (w 0xfdc06480ff027a 0x1edc29484ff0f62 0xb0448383c5129a 0x69c0b386048193)) (q (w 0x10a400882670d7e 0x1ebc1cd83d10962 0xd043bf812b0ad2 0x32444487bd0aea) (w 0x1c5432c89070e9e 0x16542de82c1054e 0x13fc3ca87bb0456 0x14a4007804f097e))) (q (q (w 0x95c0ae401180ae 0x112c0e6802505fe 0x4cc3d683f705c2 0x12fc27f85950d5e) (w 0x1eec3ca8011009e 0x1ef202bc7b1001e 0x1ebc3b28341035e 0xa9c3a7836115ba)) (q (w 0x3c3dd81330f5a 0x15c064c7950456 0x3fe08689f880af 0x32e065816704cd) (w 0x18143dd88b9166d 0xa6419681a10196 0xe6c2b988fd055a 0x184c483856d0ad2))))) (q (q (q (q (w 0x13fc2de82c10cb2 0x12b41158529097e 0x15c3ca804f03b6 0x63a008c00f0022) (w 0x13fc3d887bd07ee 0x1e5400887bb0a52 0x15c027800f097e 0x103400740118192)) (q (w 0x268407440118022 0x1ebc0bc83970156 0x42027c7b10f7a 0xdba007c00f0b2e) (w 0x14240cf83691402 0x197c12c8655060a 0x1e842c5879f0582 0x55a008c00f0f46))) (q (q (w 0x130401483070602 0x67c1b4829f01ee 0x96418280870a12 0x460088931001e) (w 0xa607b810d0835 0x13041ba80c307a5 0x15e0078305064e 0x6c4301807b00c9)) (q (w 0x1ee2328a2f094a 0x15a008c8610021 0x8ac2de86590052 0x1d2202bc0110f2a) (w 0x4402b802909da 0x96402640118f2a 0xba44164057801e 0x1eec4ba89fd0af2)))) (q (q (q (w 0x148428f83b50b32 0x17dc19a84170ada 0x1edc3d587b507c6 0x8ac32f82590f66) (w 0x4400782c1120e 0x2552008c0570f2a 0x131c1cd818302da 0xb7c2b6857d059a)) (q (w 0xf8c2fb811108aa 0x1ecc3de87ab0f6a 0x98c4ad865f04b2 0x15e16089070456) (w 0x17ec2c685491591 0x1ecc3db87b507c6 0x16f4323879504b2 0x98c4ad82c10cbe))) (q (q (w 0x1eb2008c011001e 0xd7404385a30066 0x1eb2064c931097e 0x2ee2d188890176) (w 0x8ac00882590192 0x32600885970f2a 0x1ebc043886100f5 0x24c3b2812706be)) (q (w 0x3c3dd82a70e9e 0x165c29487950456 0x1d0203dc0110192 0x1a603b84a500d2) (w 0x71c15380e902e5 0x165c03d800f0f76 0x8ac00885a30f5a 0xa4027407b8f2a)))))) (q (q (q (q (q (w 0x14a43ca80690282 0x92a014c3c5129a 0xcc03c84690762 0x19a407e834f0252) (w 0x168c21984790f5a 0x1eec1c284bf06ba 0x4449887b70f62 0x3c3da83870c1a)) (q (w 0x165c03d87950456 0x2ea027c5c70022 0x165c05dc22b04b2 0x13e3ca8011009e) (w 0x1c603883ad0461 0x1ec443b89791511 0x1ef428e850b0642 0x256c0d487b7009e))) (q (q (w 0x3c3ca87b504c6 0x110c3d740c980f6 0x1dfc225842d071a 0x3a619080f70d56) (w 0x32407484810f75 0x6a4306851d0a16 0x1edc3da87bd110a 0x16f4309824f0e2a)) (q (w 0x98c4ad82c1120e 0x1e54115800f00f6 0x2f41d6404f809e 0x11ec11881310786) (w 0x15dc18588bc817b 0x29a4511837f05ea 0x2f43d781030202 0x25341fb82a70e9e)))) (q (q (q (w 0x8ac1608907078a 0x54415f40c981ee 0x2d7c0bd866b0da6 0x1c4056813081fb) (w 0x3f43d7847b0462 0xab407b85c70f76 0x2ec3d840718eca 0x1d9403885ab0192)) (q (w 0xe1c09280cb055a 0x1edc3da822b0c1a 0x1bac00884bf0f2a 0x1ec2de8659049e) (w 0x13c2948063001e 0x102c314814e8023 0x21dc4f88994809f 0x1c424087b080e3))) (q (q (w 0x3dc28580e90f76 0x6a4306851d110a 0x1edc3da87bd0456 0x184c12787150f2a) (w 0x256c16089070b7a 0x44007807b04c6 0x160a038c0370023 0x1ee18782730772)) (q (w 0x2b606183450919 0x1ec43dd84090881 0x1edc00885c70f66 0x1eac06183708177) (w 0x1eec034804d0286 0x3c12c87b30f62 0xf144a680c98a52 0xed41ee40e98176))))) (q (q (q (q (w 0x1c0c2f5858504ba 0xbcc4aa8b130076 0xce413f827b040e 0x163416b83f711f2) (w 0x1eec0b48189083a 0x1c1c2e387b30f62 0x16f432c8647049e 0xb0432f83c5129a)) (q (w 0x3a429480110352 0x3c05d87b50f2a 0x1c4008840d0f6e 0x1ec418b87ba8177) (w 0x2ec3db87b11512 0x2a2c077850a81d3 0x191c3d987bd0a3a 0x256c160865f0b7a))) (q (q (w 0x1ed40d487b704c6 0x3a43ca800f0176 0x502074c011081a 0x2b60348143015a) (w 0x1d941c780891329 0x1edc3de87b108c6 0x3be12787150f6a 0x1e52056c00f0159)) (q (w 0x3be00780bb01de 0x3a405d817d0f75 0x1ea074c011081a 0x55431784610dfe) (w 0xe141588209040e 0x16f441286130502 0x3a42d580110f66 0x2ec3de851d0f62)))) (q (q (q (w 0x1e5407781a90f6e 0x3fa07ec00f0f6a 0x114423087af0612 0x1d9419086ff00f6) (w 0xac428586bf0cee 0x184c4ad84b308c6 0x16f413188250e2a 0x12fc0d4851d049e)) (q (w 0x16ac3ca801101fa 0x3c3da87b701d2 0x3bc3d880bb0f7a 0x554179804e80f7) (w 0xf4104820712aa 0x5a416b82810672 0x25342de86590a52 0xed4501403d878a))) (q (q (w 0xc2c230830f06fe 0x18a40a789a10816 0x23401e84b30d7e 0x21dc23182b10a16) (w 0x1c54309894d12b6 0x16f41e28263104a 0x6a403d8529049e 0x1ef43d8851d01de)) (q (w 0x1e5400887b70f6a 0x3a42d5800f0176 0x15040e78302807b 0x1ecc444804f8e9e) (w 0x1edc12c87bb081a 0x1c403dc03d0022 0x1194517800c811b 0x17c026843b0177)))))))) (q (q (q (q (q (q (q (w 0x1e5400782590126 0x1edc00887b3009e 0x2ea026c2590f76 0x1d9414e87af010e) (w 0x13e3da809300be 0x234008840d0099 0x1ebc14e8764809b 0x132046c0870902)) (q (w 0xe3c044404d80e2 0x1ccc0c9808e8113 0x23e28e81a905a6 0xd840228adf03c5) (w 0xfb43d782270f5a 0xc8404789790f56 0x1eec3de851d0a16 0x1bac161803d0022))) (q (q (w 0x256c2de86470e2a 0x1ed40d487b704c6 0x964007807b049e 0x46038804d0f2a) (w 0x2fc291854116c9 0x1e540078259042a 0xacc14c403d8022 0x8343b2804d834a)) (q (w 0x150413f827b0126 0x814291815f12ba 0x3c3da854304b2 0x1e5411580110f76) (w 0x1302038c6130cb2 0x2abc03dc305091a 0x123c047c15f0186 0x16f432c879512ba)))) (q (q (q (w 0x11e423340bb801e 0x2ec55780870572 0x196401e87330f76 0x44012800f0b7a) (w 0x1254047895c8177 0x1ccc05d80930a82 0x9642de8659007a 0x8ac008800f004a)) (q (w 0x18441e0408f8f2a 0x57c013880304ce 0x5041fb80c3091a 0x18c29480690286) (w 0x1e54007822b011e 0x1eaa013c7b10f76 0x1ccc15c837b010e 0x992034c0bf0126))) (q (q (w 0x1d3c022831100d6 0x32413980690a82 0x16f41e28659129a 0x10343d687b307ee) (w 0x9643d88027044e 0x262013c0110f76 0xbd403085ff005a 0x4b40cf81ad0656)) (q (w 0x171414f89610566 0x90420c87af0156 0x1ec10987ab02ba 0x14a43d687650a46) (w 0x74400a80c502be 0x12544ae82a70186 0x1c4354803d0e66 0x16f41e286190cb2))))) (q (q (q (q (w 0x1eec3da80250b2a 0x1d3c12c85410456 0x443ca80271112 0x120c1f74015801e) (w 0x1d3c022826507f6 0x19644a688890a82 0x1eb43d985bd078a 0x9c00a8227081a)) (q (w 0x2f200ac7bb04b2 0x4a43d787650b46 0xcbc3d9847903d2 0x16f432381a90f76) (w 0x183407b82c10cbe 0x441158387055a 0x3c3da80150f2a 0xc2c192867a804f))) (q (q (w 0x288c21885770c0e 0x29a40f481010206 0x1d9405e87af072e 0x14a409283f70196) (w 0x6a43dd802700c6 0x19641e286a9129a 0x3dc16089070b7a 0x8ac1c382ad0c1a)) (q (w 0x3c3da80150f2a 0x1d3c15380d6804f 0x1eec3ca822b004e 0x1ec41138027802a) (w 0x1ccc0308030805b 0x163404a82d7040a 0x10343d940318352 0x112c286815d0062)))) (q (q (q (w 0x9401687ad05c2 0xf1435a87bb0f2a 0x1ed400a85bd0c8e 0x1ec4013800f0022) (w 0xbc1ab83d68063 0x1ccc030809f013a 0x163404a82d7040a 0xeac222402f8352)) (q (w 0x240419388a7001a 0x10940a98584807b 0x167c37f86cf09d6 0x1eac1b982dd0c62) (w 0x117c01787b3007a 0xb841a7844b0572 0x1d9401687ad07ee 0x942e385430062))) (q (q (w 0xf1435a87bb0f2a 0x16f4323824f0e0e 0x3c00887b5002a 0x2852016c7b1004e) (w 0x1eac00fc55b003e 0x1ccc0a7862500ce 0xce410280610122 0x1ecc0b4858d05ae)) (q (w 0x103429480630352 0x16f432c86470246 0x144c12e8018805f 0x18400f87ab0636) (w 0x1ecc2c682d7040a 0x87c3da81a90f76 0x52c3b28125081a 0x18c29483f7005e)))))) (q (q (q (q (q (w 0x1e543dd80e7005a 0x16f432383c5129a 0x3c00887b5002a 0x35a00cc7b1004e) (w 0x16f432c87b301f6 0x643a7840d003f 0x543dd87b1004e 0x74407c87648033)) (q (w 0x196412c848f12ba 0x3ec22040278b7a 0x16f432c87bb0f66 0x22242a080270e9e) (w 0x1ed400a801904b2 0x9c2068795001e 0x5400c88890a82 0x3c12c87950f6a))) (q (q (w 0x6605f814a802b 0x96424780450a75 0x2a4082402d8126 0x83c14f842f007e) (w 0x1bfc310862f034a 0x9e413e87750df2 0x48c049874f005a 0x16f432c85ab0b8e)) (q (w 0x3c1f1856d0f6a 0x5416089070456 0xbd437c8774805b 0x1eac0ae82df0482) (w 0x29c291807b0426 0x123c0af816d0186 0x16ac01285c712ba 0x98c4ad85bd0cb2)))) (q (q (q (w 0x8ac2b6800f0f6a 0x5400882c1120e 0x1bfc026862e804b 0x9412381810eea) (w 0x1ecc1f1802d0eca 0x171c00787b50346 0x197c2de86130b56 0x5416089070456)) (q (w 0x165c00a80370f2a 0x5a40094025802a 0x1ed43d983e30352 0xb04131895b0cbe) (w 0x1e542e3800f0027 0x165c00a8037004a 0x30c03d4015802a 0x3c4ae848f02be))) (q (q (w 0x1eec45781a2804b 0x543ca822b005b 0xb7c4aa402f801e 0x1eac0b68165014e) (w 0x1154012895d091e 0x3c00a87b50f7a 0xcb40548604804b 0xc6115825902fe)) (q (w 0x172c139834b07fd 0x1b3c595816d0062 0xa0c0aa862b0c12 0x11542b680250302) (w 0x1ecc1f187bd0afa 0x150c3da87b10346 0x197c2de86130cb2 0x8ac2d5826312b6))))) (q (q (q (q (w 0xbc3ca82c1120e 0x960078011002a 0x4c1c385c91591 0x256c3da81a307c6) (w 0x1e54009c22b04c6 0xa40078025005f 0x3c3ca8013002a 0x166402b87ac8027)) (q (w 0x1ef4115802d011a 0x1c5400987950f6a 0x1aa42de8613049e 0x4e0078015078a) (w 0x4e009800f005d 0xa7407a4025806e 0x1ef418a87af080a 0x89c07687aa8053))) (q (q (w 0x1c540098029010e 0x1aa42de8613049e 0x3c3da8795078a 0x1eea016c0150f7a) (w 0x1ec4016802f806e 0xfec18d402d8026 0x89c3d587ad018e 0xc63d98013010e)) (q (w 0x1eac3d681d70635 0x74404484d7071e 0xc43d7829d0eca 0x1d3c3d987b504b2) (w 0x1c542de8613009e 0xf1435487bd049e 0xbc0078013002a 0x1e54016802f8026)))) (q (q (q (w 0xd443018764805b 0x1abc00982270f5a 0xb5c03087bd049e 0x1ecc3ca87b50352) (w 0x1ec4016800f002a 0x16c3d640318f76 0x19b41fb80950eca 0x1eec01887af062a)) (q (w 0x1e542de86130c8e 0x1ecc00787b5005a 0x943d880150f7a 0xfac1cc809e8063) (w 0x2d440c284a90f5e 0x153a01ec0610f56 0xaea01fc1730156 0x184018803d004a))) (q (q (w 0x6a42c682d7040a 0x191c00887b50f66 0x1e5400780150b7a 0xbcc0024025805a) (w 0xec12e837107be 0x25c048854f070e 0xac416b833904fe 0x5a405280fb07ee)) (q (w 0x3243dd81a90b1a 0x16f430986590c8e 0x1ed429483c5129a 0x1ecc3ca8025001e) (w 0xdc3d880150f7a 0xbc3ca40058026 0xaec01e4013800a 0x163416b820500c2))))))) (q (q (q (q (q (q (w 0x1e543da87b30352 0x542de86470022 0x960098005001e 0x1ed4240846d007d) (w 0x9400780150f2a 0x1cca002c0050026 0x1eac086837b09da 0xa417080870926)) (q (w 0x93c38a86af0f62 0xf1435485bd0c26 0x24c24a40138f76 0x9640c3822b03a2) (w 0x1eb4009840d0f76 0x1ed400287950b46 0x792012c00f002a 0x134c30486d50866))) (q (q (w 0x150c11585751172 0x1c1c00284bf0022 0xac432c824f0e2a 0x1e542de86130352) (w 0x1420680150f7a 0x150456e88848053 0x5412c80270456 0x1ec42068795001e)) (q (w 0x184c00287bb0052 0x3e00787b50b7a 0x24c00c4025804a 0x4412c80ad0a82) (w 0x1d3c1b087ae8023 0x8ac2ba82a700b2 0x1ef43dd8011081a 0x16f432c80050f2a)))) (q (q (q (w 0x3c0128529002a 0x50a002c0050b2e 0x143c18363060a 0x460028782801f) (w 0x3c21540158b36 0x141c28d8160801f 0x661b383690642 0x3419081391295)) (q (w 0x1eb41388367072e 0x12ec26687af0b4e 0xe4c2b54025801e 0x181c2bc82250cf6) (w 0xe240d381a102c6 0x28c0b581ef0706 0x1b5c0f582d30e66 0x2984012806100f2))) (q (q (w 0x1edc3d987bb0f5e 0x12ec266835d0f2a 0x16f432383c50d52 0x3c00882c1120e) (w 0xa92013c0110d06 0xf8c0d482ef108a 0x1e543da87b30f76 0x3c160865f004e)) (q (w 0xb4c1ca81ee8053 0x9c014806100f2 0x1a0c00785bd0c8e 0x13443b240278022) (w 0x1ef426687af0aa6 0x9420984bb0dae 0x9c3ca835d0d06 0xf1435480b50f62))))) (q (q (q (q (w 0x16f4309824f0e2a 0x1a0a012c011001e 0x98c4ad801907c6 0xe9c34140198f6a) (w 0x18403c880b080e 0x943da83950032 0x1e543d985bd0c8e 0x29840088027001e)) (q (w 0x3e00885a50022 0x661ae83a50741 0xf02007c015001d 0xae40ce402587f2) (w 0x1ec40078994804f 0xb617c800c8053 0x32017c07d0285 0xc628087670ee2))) (q (q (w 0x3c3db87ab0e3e 0xfc4163403b8022 0x1ef443c84ab0f5a 0x3c3d587950aa6) (w 0x1ccc10887650d06 0xdf4354887b116a 0x1ecc3d783c504c6 0xa400787b70f56)) (q (w 0x42014c03b0022 0xa6014803b8b4a 0x9e3d880270f5d 0x15043a584050805) (w 0xa4002878b0f26 0x5cc2e080dc807b 0x3dc08a819b0fe6 0x17f40068a21028a)))) (q (q (q (w 0x67c25d800f09b6 0x2fc01e81750842 0xa410a80770402 0x72c27a8af6807f) (w 0x136014820104d6 0x200a027c88309d9 0x1dc10a820102ea 0x2d42e840578052)) (q (w 0x134027817300ae 0x80401e8175007e 0x108403b80bf042a 0x14273403d8052) (w 0x7f40a2403f801e 0x7dc2fe821302ba 0x218c3be81c1141a 0x3c135852d0336))) (q (q (w 0x5dc3d8404d8052 0x13e007824f0d5e 0x3542d3849d0f5a 0x16609a88c680af) (w 0xfc02c804f0e11 0x644086840e809f 0x169c3d687530f62 0x166027803f001e)) (q (w 0x3c35785d30f61 0x13c02c824f00b7 0xf401f84bb009a 0x20c0e5832a809b) (w 0x1ec2027c00702ea 0x9ac0278059816a 0x13401e803f0052 0x1cfc0098a9a809f)))))) (q (q (q (q (q (w 0xfc2d387ad001e 0xf4026804f0f62 0x1eec3b880348027 0x76c3d88057007b) (w 0x4c00884bb0052 0x169c13b844c807f 0x87c0a2802304ea 0x1eec01a877f01be)) (q (w 0x112c222838d15da 0xfc23985c3021a 0x1ad448387b1007a 0xa40ed83c50582) (w 0x4c008800f0976 0x202c1ec836e8047 0x1ecc5a883950f6a 0x191c00780290f2a))) (q (q (w 0x443d8803d0b7a 0x1362d383be807f 0x8e0098023007d 0xd0a01ec03d0021) (w 0x6c0608457032e 0x231c0848a310116 0x76c02d817701aa 0x169c3d684bb0052)) (q (w 0xf1435a824f0022 0x6e3d8803d001e 0x6c01fc00f00a9 0x8c2d387b1007a) (w 0x4e01d80130022 0x2ac43c812103a9 0x3c3ca82110846 0xa43c184a90896)))) (q (q (q (w 0x143c18031000a 0x10a4254401b8026 0x1eec3ca85950e2a 0x32018c0130047) (w 0xf626882f9071e 0x1ef40cd85a703a9 0x1ebc3b280ab0ff2 0x12ec014800f0f2a)) (q (w 0x15e1fd82c6809f 0x1c54008803d009d 0x442d28031049e 0x15c3a7405b8f76) (w 0x3c3d587af0f66 0x169c3d68add00af 0x4e01880130022 0xfc3fc819b0f79))) (q (q (w 0x3c3ca87af0eca 0x169c00984bb0052 0x1c54008805b0036 0x1d3a009c031049e) (w 0x4a00dc7af1582 0x4e3dd80110b4a 0xa6002803d0f05 0x1ec438a8023009d)) (q (w 0x1eec01d8035049e 0xa4002878305f2 0x2b9446387408047 0x1e0c108804b114e) (w 0x3c5594029800a 0x143c182110e66 0x2b742d280568063 0x14a43dd80290062))))) (q (q (q (q (w 0xa600280130f06 0x113c19084570f69 0x1ecc01a8017114e 0x3c3d585290976) (w 0x18407b814b0ee2 0x1944638a31008e 0x2d43fb80050f06 0x1dc41e286a90076)) (q (w 0x4c00287830296 0x1fb2007c0290046 0x112c0b9819d05c6 0x231c07b84a91112) (w 0x4c3c1852906c2 0x5e0078029000a 0x277414885010c39 0x1e0c03184a90086))) (q (q (w 0x4c00b8147000a 0x51a00bc00f0052 0x1dc409f896d06c2 0x16002878301be) (w 0x3c00280170f75 0x1d62002c0130052 0x3e3a88755031a 0x4e1e2894d073d)) (q (w 0x4434180150009 0x6d41b5815c800b 0x5614a80048023 0xaac24f8251121d) (w 0x1200bc0051466 0x6ec00240238466 0xc60e180048053 0x1201ac11b0009)))) (q (q (q (w 0x42c002403b822e 0xfe0898004807b 0x12021c2a90009 0xaac00240478592) (w 0x10602080048097 0x12027c1bd0009 0xb1400240578372 0x19e150800480b7)) (q (w 0x21f2034c8c50009 0x54464406b802a 0x1c646a8004802b 0x1203bc3b70009) (w 0x12e4002407b8942 0x22612d8004810f 0x12046c91b0009 0x534002408f823e))) (q (q (w 0x24e42b80048123 0x1204ac2d10009 0x138c002409789ba 0x2763a180048133) (w 0x1204fc5df0009 0x237c00240a389d2 0x29e1298004814b 0x12054c2bd0009)) (q (w 0xd5400240ab823a 0x2ee40d8004815b 0x1205ec5e90009 0x9a400240bf88b2) (w 0xae01580048183 0x12062c0f30009 0xccc00240818102 0x3261d18004818f))))))))) (q (q (q (q (q (q (q (w 0x12065ca330009 0xf3c00240d58bc6 0x39e1a6800481bb 0x12074c50f0009) (w 0x4dc00240018002 0x3be548800481db 0x12079c2370009 0x62c00240f5821e)) (q (w 0x1611e800481f3 0x226044849702b9 0x1122043c6c3010d 0xac24d40fb81d2) (w 0x25bc389402b860a 0x3a418280810936 0x31404180f88103 0x28bc25240c58a06))) (q (q (w 0x31407ec4fb0282 0xb82062c0fb006a 0x3ee12786af0572 0x76202fc05f00e1) (w 0xc140a180810192 0x37c04181448193 0xec01f802c81ff 0x20c03e80f2805b)) (q (w 0xb52080c0f90146 0xe5c16384c70b5a 0xb0c34184af105e 0x1fbc17687e10fe2) (w 0x1c40a041038fa6 0xca40d987dc820b 0xc7a05cc7ad0172 0x6543d5410987f2)))) (q (q (q (w 0x34c084800e8217 0x32c044400f8186 0x38e07187b48113 0x10fa009c9630025) (w 0x6c3dd41098222 0x31606280c88037 0x32603484a50281 0x1d3c3dd811107dd)) (q (w 0x4361e2894d0f5a 0x1e0c06280e90192 0x1e0c074810c8193 0x17e06280c900be) (w 0x3e4051808315a1 0xac04340a38a06 0x140c3e480a3006a 0x21e07e802b80be))) (q (q (w 0x242c044819f01c5 0x18408540898586 0x21c27d80e90112 0x21e02f802b006e) (w 0x21c01580350101 0x20407b81d48103 0x3a40158087006a 0x1eb2015c05f006e)) (q (w 0x32009c0c30026 0x4243dd405f82ea 0x13c2fe84c10d06 0xac08082c3105e) (w 0x21e025808181d2 0xbc03e826f0655 0x3fc040808701e6 0x1494073402f8056))))) (q (q (q (q (w 0xbc01d803f0bfa 0x20c195407d8056 0xfc02f807d00e2 0xbe015802f0076) (w 0x12c015804f12d1 0x8c00880f2809f 0xbc01580ff009e 0xac2cd802b005a)) (q (w 0x8e1f584448023 0xae02182ad038d 0xb63de806f0f5d 0x1032017c5970021) (w 0x4402080018002 0xc142488042809f 0x78426a81fa80bf 0x3b406080c7013e))) (q (q (w 0xac008804f01d2 0x13c07480ed0182 0xae008840d0022 0x44015815b0001) (w 0x1041a3800c8057 0x13e01f803b0022 0x6008802b0002 0xae3c1804504cd)) (q (w 0x600885970001 0x1be07481b701d9 0x10c156805b020d 0x17c03780170182) (w 0x3a407680410f76 0x44076804f005e 0x44206800101d2 0x1ed2000c0110b4a)))) (q (q (q (w 0x1ecc3dd8783045a 0x87c0cf804a8023 0x2fc29681c4802f 0x1060b482f6805f) (w 0x10e161889303dd 0x10a027c1e7013d 0xb944e0836900c2 0xd4c46d83c9040a)) (q (w 0x17842ee8a0d087a 0x14431819f00ce 0x12ec000877d0a5a 0x11e0238426800b) (w 0x1ebc3d882030f75 0x1fb40df8a1e80b7 0xc9c079809680bf 0x88c408406f8002))) (q (q (w 0x1ef203ec7f70fd6 0x8642ae405b80b6 0x4fc010808a8103 0x22c55d40838282) (w 0x56c0e440878002 0x22604b80bd047e 0x22e0008087012d 0x1cd2051c0730281)) (q (w 0x15c27840c18276 0x400680bd015a 0xca40d540579262 0x2534022874f07f2) (w 0x1a43c187b1078a 0x31e2cc80c58f5a 0x15e49886f700ae 0x1664064c0270f59)))))) (q (q (q (q (q (w 0x15c07b8035007a 0x179c00a40578b36 0x8406a814b00ca 0x50200ac13f0282) (w 0x1ec2071c7b701d6 0x1d3c2948063004a 0xf144a680e300d2 0x1eaa012c13f0186)) (q (w 0x2ec19080e38332 0x23c00685970166 0x840308063004a 0x9602b813f0282) (w 0x7d403c89350e81 0x504010802501cf 0x1c2012c057027e 0xf40a5806515d2))) (q (q (w 0x9602b802501d3 0x4202bc01d0001 0x212c0a240118b46 0x197c00880ad125e) (w 0x24c401280010582 0x1d3a008c7b10f6e 0xc9c006825f00d2 0x443d687831262)) (q (w 0x19a2075c0250f76 0x1ebc1ad80c30a8e 0x443d683f701d6 0x24c401287b10f76) (w 0x1ec419483c08023 0x1eb44c683c5129a 0x107c10b80c301a6 0x4601289310022)))) (q (q (q (w 0xd401e802701ad 0x46000801101ee 0x4401285a500b1 0x37c20f80c0804f) (w 0x24c2013c011004e 0xec01f800d14c2 0x1aa008c011004e 0x1eac1bc87f705c6)) (q (w 0x2cc03280a50896 0x23c156800d00d2 0x8403180250152 0x44074813f0282) (w 0x1d4c0678410804f 0x18c01382c107e6 0x50409f80c3004a 0x39c3db801101d2))) (q (q (w 0x3a409f81410042 0x257c29340118022 0x2f400680510092 0x179c2cb8054804b) (w 0x942cc800d015a 0x32012c0c70002 0x244c0064027815a 0x114194403f817a)) (q (w 0x9404687530f5a 0x1d2028c03f00d2 0x4bc13981ed008e 0x1d4c3d6854100a2) (w 0x1a40128011011a 0x2bcc1c84047807e 0x25c045844b09f2 0x11c0558273025e))))) (q (q (q (q (w 0x2343a987ad0016 0xfc03480250022 0x9404684490002 0x97c3ab4047807e) (w 0x1eb402387f70f16 0x9401f8069011a 0xfe4143874a804b 0x2e4194816f0486)) (q (w 0x197c2de86590f5a 0x7e42ac403f8582 0x401f80c30276 0x149c2888597033e) (w 0x2405e80110b32 0x8fc04a403f804a 0x156410d8159005e 0xfc57480d3093a))) (q (q (w 0xa400085270a22 0x16640128009017a 0x2bf2017c0110f92 0x4ec03081f308fe) (w 0x2534323800f028a 0x1eb401783c50b7a 0x67c00085970b32 0x3e0128009017a)) (q (w 0x1e0c017c2d70f65 0x3840a280610b46 0x2405e819f0002 0x30c3a98328807f) (w 0x20c3d6813b15d2 0x94000803f000e 0x133c0cd403f801e 0x1d4c09740478022)))) (q (q (q (w 0x2ba404140518f5a 0x12ea035c00700a2 0x74035819b008e 0x44000800f007e) (w 0x1c0008089004a 0x3e3d880250012 0xbfc04a40258b4e 0x37404881dd02ba)) (q (w 0x3cc04980db09a2 0x38a01fc001001a 0x51419080610b4a 0xfc00480df0a4e) (w 0x3c00880250232 0x11e46385d2804b 0x3c2cd85a50169 0x1d640b819a80d7))) (q (q (w 0x4ec1e286b5008e 0x166c012806b01be 0x462012c00f0022 0xfe008803f0b4e) (w 0x162012c0250f61 0x132023c5a50b36 0x2ac0078047000e 0x1fda026c001004a)) (q (w 0x2d43e180598206 0x1ae2d285a70b36 0x1cf439c81710e6d 0x241c1d7873f06f6) (w 0xebc2cd80590582 0x87c2d382c1120e 0x1c06f813b012e 0x13400085a500d6))))))) (q (q (q (q (q (q (w 0x26a007c00f004a 0xca012c5a305fa 0x943d68449097e 0xd7400082cf0742) (w 0x440078027015e 0x1ebc14487bc804b 0x1664026c7b10f76 0x9c05784ff0a86)) (q (w 0x960128011001e 0x1bdc01280c5004d 0x295c03d4025801e 0x52405e40598002) (w 0x9400780590016 0x295c04b4059827e 0x265a035c001064e 0x1ee1ae86d70a7e))) (q (q (w 0x2c045c0b1012d 0x164000859700f6 0x3c012801100ae 0x25c1ae8032812f) (w 0x1eb4007802500d6 0x12fc03d403380ae 0x4402b80590066 0x1f2019c00f004a)) (q (w 0x33c3a98541051a 0x1ac04b805f0066 0x1ad44a6800f0186 0x9402b87ad078a) (w 0x222019c13f00b2 0x9401980070012 0x34402380098002 0x132004c00f0012)))) (q (q (q (w 0x150c2cc85a3000a 0x13fc0088009006a 0xd401e80f70192 0x17cc3da40058012) (w 0x1aa43d887ab0f5e 0xf407b8005078a 0x32002c009006a 0x1c4004400f8076)) (q (w 0x322002c005125a 0x2401a803d01ee 0x2040ae4005800a 0x144406c80f509e6) (w 0x37403280bb0052 0x20c52b80690166 0x401f8119004e 0x50401080630022))) (q (q (w 0x142004c005027e 0x18c00a802700d2 0x1409f81410042 0x1d02004c0090b2e) (w 0x1694004402580da 0x36428884d88013 0xa12019c2190176 0x574019831f05ae)) (q (w 0x2cc032874f01ea 0x17f4006878300d2 0x20c52b804b033e 0x2425d80bf08a6) (w 0x14a403180110002 0x4fc0a0802100c2 0x23c1df4009800a 0x12405e40118156))))) (q (q (q (q (w 0x144067800d0067 0x4fc01080150b2e 0x18c0a080090022 0x3200ac001000a) (w 0x5427088c7004a 0x1409f81410042 0x18400480110216 0x1403180010282)) (q (w 0x1d02004c00501d2 0x8403c814b0c1e 0x460fa813f0282 0x16002800901d2) (w 0x222004c08d004d 0x169c00440158066 0x1bcc10e80a08043 0x144402e844902b2))) (q (q (w 0x295c02580950052 0x111c547846d027e 0x9c33f80bb0046 0x400280210232) (w 0x101c5a880428047 0x21c025819f0a22 0x9c33f80bb0046 0x25a401081190002)) (q (w 0xb02011c0210232 0x30c25583f107e6 0x8c0108005027e 0x8e03a87488043) (w 0x963a7825f0f75 0x243d687830902 0x29a004c021000a 0x24268800d0062)))) (q (q (q (w 0x2952004c02101de 0x27c28a804f0a62 0x2c6a010c0cb0096 0x11400d402988de) (w 0xa600280290037 0x5a402080170055 0x6416987830f66 0x253432c80290b2e)) (q (w 0x27c400083c50b7a 0x2bc01340178f5a 0x25342cb801a8033 0x1043d9401b878a) (w 0x14444b940298f06 0xb4c1028407164a 0x67c01484490002 0x6400d84bb0042))) (q (q (w 0x1eb44f88001002e 0x5e004802700ae 0x1143d7848b0f75 0x662a0874f0f7a) (w 0x120411a808d0f5a 0x24013801701aa 0xb4c0214017800a 0x18404880950826)) (q (w 0x252c26880db033e 0x3cc049800d0096 0x244f8801704e2 0x512004c0050002) (w 0x2402b80e5002a 0x22c09f40178002 0x2400b80010016 0x15419085268017)))))) (q (q (q (q (q (w 0x179c5a885a501c6 0x2400585a7001a 0x5e00584e10002 0xf8200dc0250f05) (w 0x251403f80c3108e 0xf144a6806f001a 0x2c2d3859b0f5a 0x252a010c009002e)) (q (w 0x5c005802100ee 0x2d4401740098012 0x20c000400b8f06 0x1bdc00480a3000e) (w 0x9c00a40078012 0x504034813f01a6 0x1e0038001118e 0x1e243aa825f0fd5))) (q (q (w 0x5603880068013 0x1cc17580130285 0x1c01a8597002a 0xd6c0044013800a) (w 0x1c01a84ab07e2 0x30c3b882eb0f5a 0x5400280730286 0x67c00540098026)) (q (w 0x166c2cb84bb148e 0x1c01a803b0002 0x168c3d9400b8012 0x6c5a880030f5a) (w 0x145a001c2d30f06 0xd0c48685b300ce 0xc05b852d00a6 0x1c01a803b0002)))) (q (q (q (w 0x8c002800b0012 0xe0048007006a 0x2601a801901ad 0x1aa4009c02d0ec9) (w 0x242d387ad078a 0x3dc000800b0006 0xe0038035007a 0x3dc004c01d03a9)) (q (w 0x1c0008003006a 0x3dc00480008007 0x3c42554009806a 0x35a001c0050006) (w 0xc1e286a90026 0xd401e80f70002 0xe0038009000e 0x1c03880850fb5))) (q (q (w 0x1c2001c003000a 0xc01b40058526 0x262088104800f 0x1eec3c1801f0001) (w 0x1d3c0038003081a 0x1032003c0030d06 0xc01c400b8006 0x264069841e8027)) (q (w 0x1a40044015864e 0x1edc1c5873315d2 0xef2004c0070f62 0x66574801780e2) (w 0xc00080350029 0x140084015800e 0x2ba40348016800b 0x7d40064011800e))))) (q (q (q (q (w 0x6e244877a802f 0x200ec0111569 0x77c296801b06ee 0x2c01b80d50022) (w 0x6e004801d0006 0x543d880fb0f75 0xdc11387ad0036 0x6e00e800301aa)) (q (w 0x16b41dc865f0691 0x5a420082c1051e 0x4c3dd87bd0f5e 0x1e0c3d887b30e66) (w 0x7400885430002 0xc01b84ff0036 0x1102004c00b0012 0x2400a801b00b6))) (q (q (w 0x26001801d006e 0x124025821f0765 0x4fc04181410186 0x1e0c002803d02d2) (w 0x4400487b30296 0x1600380010016 0x50c0a080d3001d 0x272004c00700d2)) (q (w 0xc84006865f16ae 0x1eac0cc80cd0582 0x1a400187830f66 0x1eb4000800b000e) (w 0xc113800900c2 0x400c80548013 0xd84113800700d2 0x1400180090016)))) (w 0xa4c00b4001800e 0x1a0c00380690002 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4156,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1180 u95 95) u119 119),Z2240,Z3320⟩,⟨Z342,Z1404,Z2370,Z3647⟩,⟨Z637,Z1789,Z2707,Z3848⟩,⟨(R u18 Z972 18),(R u40 Z2026 40),Z2978,Z4034⟩⟩,⟨⟨(R u65 Z125 65),Z1236,Z2268,Z3441⟩,⟨(R (R Z405 u80 80) u104 104),Z1481,(R u40 Z2452 40),Z3733⟩,⟨Z669,Z1852,Z2757,Z3882⟩,⟨Z1025,Z2091,(R u127 (R u123 Z3057 123) 127),Z4060⟩⟩,⟨⟨(R u1 Z212 1),Z1288,(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨Z497,Z1532,Z2597,Z3774⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1898,(R Z2805 u114 114),Z3914⟩,⟨Z1065,(R u98 Z2151 98),Z3111,Z4104⟩⟩,⟨⟨Z300,(R Z1363 u59 59),Z2343,Z3593⟩,⟨(R u79 Z556 79),(R u98 Z1736 98),Z2654,Z3810⟩,⟨Z922,Z1997,Z2920,Z3939⟩,⟨(R u82 Z1113 82),(R Z2196 u59 59),(R (R Z3227 u125 125) u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1189,Z2250,Z3328⟩,⟨(R u79 Z346 79),Z1430,Z2377,Z3682⟩,⟨(R u79 Z646 79),Z1799,(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨(R u18 Z986 18),(R u40 Z2030 40),Z2992,Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1247,Z2276,Z3473⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3739⟩,⟨Z681,Z1866,(R Z2776 u50 50),Z3886⟩,⟨Z1038,Z2103,(R u123 Z3068 123),Z4064⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3546⟩,⟨Z528,Z1536,(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨Z790,Z1905,Z2872,Z3918⟩,⟨(R Z1072 u81 81),(R u98 Z2160 98),Z3195,Z4110⟩⟩,⟨⟨Z319,Z1369,Z2354,Z3598⟩,⟨Z575,Z1752,Z2665,Z3823⟩,⟨Z935,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3950⟩,⟨(R u82 Z1121 82),(R u123 Z2210 123),(R u63 Z3236 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1212,Z2255,Z3337⟩,⟨Z361,(R Z1443 u96 96),(R u63 Z2390 63),Z3697⟩,⟨Z652,(R u40 (R u34 Z1811 34) 40),Z2736,Z3866⟩,⟨(R u82 Z1000 82),Z2067,(R Z3013 u114 114),Z4047⟩⟩,⟨⟨Z184,(R Z1256 u17 17),(R Z2297 u61 61),Z3493⟩,⟨(R u65 Z446 65),Z1507,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3759⟩,⟨(R Z720 u80 80),(R Z1875 u33 33),Z2783,Z3902⟩,⟨(R Z1048 u17 17),Z2117,Z3087,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),Z2332,Z3574⟩,⟨Z542,(R Z1552 u96 96),Z2630,Z3797⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1917 34) 40),(R Z2881 u55 55),Z3928⟩,⟨(R u18 Z1083 18),Z2174,(R Z3200 u61 61),Z4114⟩⟩,⟨⟨Z330,(R u123 Z1383 123),Z2359,Z3632⟩,⟨(R Z614 u80 80),Z1765,Z2678,Z3835⟩,⟨Z948,(R u40 Z2015 40),(R Z2963 u125 125),Z3957⟩,⟨(R Z1154 u55 55),Z2223,(R u63 Z3266 63),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1227,Z2262,Z3392⟩,⟨Z374,(R Z1469 u61 61),Z2435,Z3721⟩,⟨(R u79 Z659 79),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R u82 Z1011 82),Z2077,(R u127 (R u123 Z3050 123) 127),Z4054⟩⟩,⟨⟨Z194,Z1274,Z2307,Z3517⟩,⟨(R u65 Z452 65),Z1519,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3764⟩,⟨(R u79 Z761 79),Z1886,Z2794,Z3908⟩,⟨Z1057,(R u34 Z2131 34),(R Z3096 u59 59),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z281,Z1341,Z2338,Z3579⟩,⟨Z547,(R u34 Z1719 34),(R u123 Z2640 123),Z3805⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3934⟩,⟨Z1100,Z2183,Z3223,Z4120⟩⟩,⟨⟨(R u79 Z335 79),Z1397,Z2364,Z3639⟩,⟨Z624,Z1777,Z2691,Z3842⟩,⟨Z962,(R u40 Z2019 40),Z2969,Z4022⟩,⟨Z1167,Z2230,(R u63 Z3272 63),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4157,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1181 u95 95) u119 119),Z2241,Z3324⟩,⟨(R u79 Z343 79),(R Z1420 u32 32),Z2371,Z3661⟩,⟨Z638,Z1790,Z2710,Z3849⟩,⟨(R u18 Z974 18),(R u40 Z2027 40),(R Z2989 u50 50),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1239,Z2269,Z3458⟩,⟨Z406,(R Z1494 u95 95),Z2458,Z3735⟩,⟨Z671,Z1854,Z2762,Z3883⟩,⟨Z1027,Z2094,(R u127 (R u123 Z3061 123) 127),Z4061⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),(R Z2324 u111 111),Z3539⟩,⟨Z512,Z1533,Z2598,Z3784⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1900 u97 97),Z2859,Z3915⟩,⟨Z1069,(R u98 Z2152 98),Z3112,Z4105⟩⟩,⟨⟨Z306,(R Z1364 u59 59),Z2345,Z3594⟩,⟨(R u79 Z557 79),(R u98 Z1739 98),Z2655,Z3813⟩,⟨Z924,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2922,Z3945⟩,⟨(R u82 Z1114 82),(R u123 Z2199 123),(R Z3228 u125 125),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,Z2252,Z3331⟩,⟨Z349,Z1436,Z2380,Z3683⟩,⟨(R u79 Z647 79),(R u40 (R u34 Z1800 34) 40),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R u82 Z997 82),(R u40 Z2031 40),Z2998,Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2283,Z3488⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3745⟩,⟨Z687,Z1867,(R Z2779 u50 50),Z3895⟩,⟨Z1039,Z2109,Z3071,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),Z2329,Z3553⟩,⟨Z532,Z1545,(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨Z792,(R u40 (R u34 Z1906 34) 40),(R u40 Z2873 40),Z3923⟩,⟨(R Z1074 u81 81),Z2166,Z3196,Z4111⟩⟩,⟨⟨(R Z322 u15 15),(R u123 Z1371 123),Z2356,Z3603⟩,⟨Z584,Z1754,(R Z2670 u50 50),Z3826⟩,⟨Z936,(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3951⟩,⟨Z1129,(R u123 Z2212 123),(R u63 Z3246 63),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1215,Z2257,Z3339⟩,⟨(R u40 Z362 40),(R Z1445 u96 96),(R u63 Z2394 63),Z3716⟩,⟨(R u79 Z656 79),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3868⟩,⟨(R u82 Z1007 82),Z2070,(R Z3015 u114 114),Z4048⟩⟩,⟨⟨(R Z188 u66 66),Z1262,(R Z2299 u61 61),Z3495⟩,⟨(R u65 Z447 65),Z1508,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3760⟩,⟨(R Z721 u80 80),(R Z1877 u33 33),Z2787,(R (R Z3903 u32 32) u96 96)⟩,⟨Z1051,(R u34 Z2122 34),(R Z3092 u59 59),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2333,Z3575⟩,⟨(R u79 Z543 79),(R u63 Z1566 63),(R u123 Z2634 123),Z3799⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),Z2898,Z3929⟩,⟨(R u18 Z1087 18),Z2177,(R Z3201 u61 61),Z4115⟩⟩,⟨⟨(R u79 Z331 79),(R u123 Z1387 123),Z2361,Z3633⟩,⟨Z615,Z1766,Z2679,Z3837⟩,⟨Z950,(R u40 Z2016 40),Z2965,Z3959⟩,⟨(R Z1155 u55 55),Z2224,(R u63 Z3267 63),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1229 u96 96),Z2265,Z3427⟩,⟨(R Z402 u104 104),(R Z1470 u61 61),(R u40 Z2446 40),Z3722⟩,⟨(R u79 Z660 79),(R u98 Z1840 98),Z2753,Z3877⟩,⟨(R u82 Z1012 82),Z2080,(R u127 (R u123 Z3051 123) 127),Z4055⟩⟩,⟨⟨(R u1 Z205 1),Z1280,Z2309,Z3521⟩,⟨Z455,Z1520,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1892,Z2795,Z3909⟩,⟨Z1058,(R u34 Z2134 34),(R u123 Z3099 123),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z293,Z1342,Z2339,Z3582⟩,⟨(R u79 Z550 79),(R u34 Z1720 34),(R Z2643 u119 119),Z3806⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3936⟩,⟨(R u82 Z1103 82),(R Z2191 u59 59),(R (R Z3224 u125 125) u128 128),Z4121⟩⟩,⟨⟨Z336,Z1398,Z2365,Z3641⟩,⟨Z626,Z1778,Z2692,Z3843⟩,⟨Z963,(R u40 Z2020 40),Z2971,Z4023⟩,⟨(R (R Z1177 u95 95) u119 119),Z2233,Z3317,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4158,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1182,Z2242,Z3325⟩,⟨(R u79 Z344 79),Z1423,Z2374,Z3665⟩,⟨(R Z640 u15 15),Z1791,Z2719,Z3854⟩,⟨(R u18 Z983 18),(R u40 Z2028 40),(R Z2990 u50 50),Z4038⟩⟩,⟨⟨(R u65 Z127 65),Z1242,Z2272,Z3469⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3737⟩,⟨Z674,Z1860,Z2767,Z3884⟩,⟨Z1032,Z2096,(R u127 (R u123 Z3062 123) 127),Z4062⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3540⟩,⟨Z515,Z1534,Z2604,Z3786⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1901 u97 97),Z2870,Z3916⟩,⟨(R Z1070 u81 81),(R u98 Z2154 98),(R Z3123 u128 128),Z4108⟩⟩,⟨⟨Z310,(R Z1366 u59 59),Z2348,Z3595⟩,⟨Z562,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3816⟩,⟨Z926,(R (R Z2006 u104 104) u111 111),Z2932,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u82 Z1115 82),(R u123 Z2204 123),(R Z3229 u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4165,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1204 u32 32),Z2253,Z3333⟩,⟨Z353,Z1440,(R u63 Z2385 63),Z3684⟩,⟨(R u79 Z648 79),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u82 Z998 82),Z2064,Z3003,Z4044⟩⟩,⟨⟨Z158,Z1251,Z2285,Z3489⟩,⟨(R u65 Z441 65),Z1500,Z2488,Z3756⟩,⟨Z691,Z1868,Z2781,Z3896⟩,⟨Z1043,(R Z2114 u97 97),Z3085,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),Z2330,Z3561⟩,⟨(R Z534 u15 15),Z1546,(R (R Z2620 u55 55) u59 59),Z3793⟩,⟨Z795,(R u34 Z1911 34),(R u40 Z2875 40),Z3924⟩,⟨(R Z1075 u81 81),Z2170,(R Z3198 u61 61),Z4112⟩⟩,⟨⟨(R u79 Z328 79),(R u123 Z1376 123),Z2357,Z3613⟩,⟨Z591,Z1763,(R Z2671 u50 50),Z3830⟩,⟨Z937,(R u40 Z2013 40),(R (R Z2938 u59 59) u61 61),Z3952⟩,⟨(R Z1151 u55 55),(R u123 Z2216 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,Z2258,Z3341⟩,⟨(R u40 Z363 40),Z1447,(R u63 Z2396 63),Z3718⟩,⟨(R u79 Z657 79),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3873⟩,⟨(R u82 Z1008 82),Z2074,(R u127 (R u123 Z3045 123) 127),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),Z1267,(R Z2300 u61 61),Z3496⟩,⟨(R u65 Z449 65),Z1509,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3762⟩,⟨Z722,Z1880,Z2788,Z3906⟩,⟨Z1052,(R u34 Z2125 34),(R Z3093 u59 59),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z262,(R u82 Z1331 82),Z2335,Z3577⟩,⟨(R u79 Z544 79),(R u63 Z1568 63),(R u123 Z2635 123),Z3800⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3930⟩,⟨(R u18 Z1089 18),Z2179,Z3220,Z4118⟩⟩,⟨⟨Z333,(R Z1388 u95 95),Z2362,Z3635⟩,⟨(R Z616 u80 80),(R Z1768 u33 33),Z2680,Z3839⟩,⟨Z960,(R u40 Z2017 40),Z2966,Z3960⟩,⟨Z1156,Z2228,(R u63 Z3269 63),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1230 u96 96),Z2266,Z3428⟩,⟨(R (R Z403 u80 80) u104 104),(R Z1471 u61 61),(R u40 Z2449 40),Z3724⟩,⟨Z663,(R u98 Z1841 98),Z2755,Z3880⟩,⟨Z1021,Z2083,(R u127 (R u123 Z3055 123) 127),Z4056⟩⟩,⟨⟨(R u1 Z207 1),(R Z1283 u81 81),Z2311,Z3531⟩,⟨Z486,(R Z1521 u32 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3771⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1893,(R Z2802 u114 114),Z3912⟩,⟨Z1063,(R u98 Z2145 98),(R u123 Z3100 123),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1344,Z2341,Z3589⟩,⟨(R u79 Z551 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3808⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1958,(R (R Z2911 u104 104) u128 128),Z3937⟩,⟨(R u82 Z1107 82),(R Z2193 u59 59),(R (R Z3225 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u79 Z340 79),Z1402,Z2367,Z3642⟩,⟨Z627,Z1779,(R Z2697 u114 114),Z3845⟩,⟨(R Z966 u81 81),(R u40 Z2021 40),Z2972,Z4024⟩,⟨(R Z1178 u119 119),Z2235,Z3318,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4159,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1186,Z2249,Z3327⟩,⟨Z345,Z1428,Z2375,Z3670⟩,⟨(R u79 Z645 79),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u18 Z985 18),(R u40 Z2029 40),(R Z2991 u50 50),Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1245,Z2273,Z3470⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3738⟩,⟨Z675,Z1862,Z2768,Z3885⟩,⟨Z1037,Z2097,(R u127 (R u123 Z3063 123) 127),Z4063⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z522,Z1535,(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z788,(R Z1903 u97 97),(R u40 Z2871 40),Z3917⟩,⟨(R Z1071 u81 81),(R u98 Z2157 98),Z3177,Z4109⟩⟩,⟨⟨Z316,(R Z1367 u59 59),Z2351,Z3596⟩,⟨Z565,Z1746,Z2664,Z3817⟩,⟨Z934,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3949⟩,⟨(R u82 Z1120 82),(R u123 Z2206 123),(R u63 Z3235 63),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4166,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1211,Z2254,Z3335⟩,⟨(R u40 Z357 40),(R Z1442 u96 96),(R u63 Z2388 63),Z3686⟩,⟨Z650,(R u40 (R u34 Z1810 34) 40),Z2732,Z3864⟩,⟨(R u82 Z999 82),Z2065,Z3004,Z4045⟩⟩,⟨⟨Z172,Z1254,Z2294,Z3491⟩,⟨(R u65 Z443 65),Z1506,Z2499,Z3758⟩,⟨Z695,Z1872,Z2782,Z3901⟩,⟨(R Z1046 u17 17),(R Z2115 u97 97),Z3086,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2331,Z3572⟩,⟨(R u79 Z539 79),(R Z1547 u96 96),(R u123 Z2622 123),Z3794⟩,⟨(R (R Z798 u15 15) u32 32),(R u40 (R u34 Z1916 34) 40),(R u40 Z2878 40),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u18 Z1077 18),Z2171,(R Z3199 u61 61),Z4113⟩⟩,⟨⟨Z329,Z1381,Z2358,Z3620⟩,⟨(R Z612 u80 80),Z1764,(R Z2673 u50 50),Z3833⟩,⟨(R Z940 u17 17),(R u40 Z2014 40),(R u123 Z2952 123),Z3956⟩,⟨(R Z1153 u55 55),(R Z2218 u111 111),(R u63 Z3265 63),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,Z2261,Z3384⟩,⟨(R u40 Z373 40),Z1464,(R u63 Z2399 63),Z3719⟩,⟨(R u79 Z658 79),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨(R u82 Z1009 82),Z2076,(R u127 (R u123 Z3049 123) 127),Z4053⟩⟩,⟨⟨(R Z191 u66 66),Z1273,(R Z2302 u61 61),Z3505⟩,⟨(R u65 Z450 65),Z1510,Z2525,Z3763⟩,⟨(R Z723 u80 80),Z1881,Z2793,Z3907⟩,⟨Z1053,(R u34 Z2126 34),(R Z3094 u59 59),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z276,(R u82 Z1332 82),Z2336,Z3578⟩,⟨(R u79 Z545 79),(R u63 Z1571 63),Z2636,Z3803⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z3931⟩,⟨(R u18 Z1094 18),Z2181,Z3221,Z4119⟩⟩,⟨⟨(R u79 Z334 79),Z1394,Z2363,Z3637⟩,⟨Z618,(R Z1769 u33 33),Z2690,Z3840⟩,⟨Z961,(R u40 Z2018 40),Z2968,(R (R Z4019 u32 32) u96 96)⟩,⟨Z1158,Z2229,(R u63 Z3270 63),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,Z2267,Z3432⟩,⟨(R (R Z404 u80 80) u104 104),(R Z1473 u61 61),(R u40 Z2450 40),Z3725⟩,⟨Z664,(R Z1850 u104 104),Z2756,Z3881⟩,⟨Z1023,(R Z2089 u33 33),(R u127 (R u123 Z3056 123) 127),Z4059⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),Z2320,Z3536⟩,⟨Z489,(R Z1526 u32 32),Z2594,Z3773⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1894,(R Z2804 u114 114),Z3913⟩,⟨Z1064,(R u98 Z2148 98),(R u123 Z3105 123),Z4103⟩⟩,⟨⟨(R Z299 u66 66),Z1355,Z2342,Z3591⟩,⟨(R u79 Z555 79),(R u98 Z1735 98),Z2652,Z3809⟩,⟨Z917,(R Z1984 u55 55),Z2912,Z3938⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),(R (R Z3226 u125 125) u128 128),Z4123⟩⟩,⟨⟨(R u79 Z341 79),Z1403,Z2369,Z3644⟩,⟨Z628,Z1781,Z2700,Z3847⟩,⟨(R Z967 u81 81),(R u40 Z2025 40),Z2977,Z4025⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3319,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
