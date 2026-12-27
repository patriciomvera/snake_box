import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2253473 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 56630151028807) (lf 778303) (lf 13825359950)) (node (lf 12013756563) (lf 62128917192783) (lf 3342667) (lf 12013756563)) (node (lf 100617059360903) (lf 53332555702301) (lf 3539325) (lf 100617059360903)) (node (lf 16443220149) (lf 129757540335786) (lf 1335386) (lf 16443220149))) (node (node (lf 13745036271623) (lf 1035945575462789254) (lf 3514795) (lf 16107044954)) (node (lf 14429642887) (lf 63228026200147) (lf 3490139) (lf 14429642887)) (node (lf 1342096881098178570) (lf 13060808269526108487714) (lf 786448) (lf 1342096881098178570)) (node (lf 101167352135846) (lf 62129856913489) (lf 1425498) (lf 101167352135846))) (node (node (lf 13624369291) (lf 13893214411) (lf 3162411) (lf 16643981413)) (node (lf 10478020865789331144716) (lf 1761367) (lf 3211625) (lf 10478020865789331144716)) (node (lf 97318524510375) (lf 13208364209916567371814) (lf 15435874328) (lf 97318524510375)) (node (lf 33539064487963) (lf 1666395641519816754) (lf 15369420854) (lf 33539064487963))) (node (node (lf 13892706439) (lf 61028331806791) (lf 3522875) (lf 13892706439)) (node (lf 1859747) (lf 53332287348761) (lf 3424627) (lf 1859747)) (node (lf 16174686381) (lf 108807751456828358694338600) (lf 1875996) (lf 16174686381)) (node (lf 12617973936) (lf 13872528070709319761976) (lf 16643981370) (lf 12617973936)))) (node (node (node (lf 1204363) (lf 47834057990151) (lf 8658067553) (lf 14362083414)) (node (lf 29139004497941) (lf 62128917192777) (lf 3490127) (lf 29139004497941)) (node (lf 8486285992611741450374) (lf 6510338139) (lf 3441023) (lf 8486285992611741450374)) (node (lf 34638441930791) (lf 13429734148748914294828) (lf 15436374118) (lf 34638441930791))) (node (node (lf 1812045835) (lf 99135754527527676485877768) (lf 3522833) (lf 827488)) (node (lf 31337759301653) (lf 63228026183699) (lf 3440993) (lf 31337759301653)) (node (lf 783720904639398026) (lf 893029) (lf 933904) (lf 783720904639398026)) (node (lf 1515577) (lf 111225898279995991998988336) (lf 15436464230) (lf 1515577))) (node (node (lf 24740957921293) (lf 5436448843) (lf 3162419) (lf 131956831289446)) (node (lf 1269911) (lf 12617996332616565440534) (lf 3244397) (lf 1269911)) (node (lf 96768768688294) (lf 127008828350631) (lf 1015832) (lf 96768768688294)) (node (lf 11584825526706189451290) (lf 68727597867123) (lf 136351656640566) (lf 11584825526706189451290))) (node (node (lf 10035389090457605750796) (lf 100948774286038799349235726) (lf 3547567) (lf 10035389090457605750796)) (node (lf 1482921) (lf 66526963769369) (lf 3375481) (lf 1482921)) (node (lf 92484965266054652776169490) (lf 136905372803241) (lf 16643981340) (lf 92484965266054652776169490)) (node (lf 811075) (lf 136905573990584) (lf 786499) (lf 811075)))) (node (node (node (lf 1543626759) (lf 98531217821732469624815622) (lf 3162371) (lf 131955757547606)) (node (lf 47830433718291) (lf 132505178595529) (lf 3424599) (lf 47830433718291)) (node (lf 7046897705) (lf 6376087631) (lf 196624) (lf 7046897705)) (node (lf 11437260579666835947558) (lf 132507057627309) (lf 16643981347) (lf 11437260579666835947558))) (node (node (lf 2885902347) (lf 14564335817) (lf 3391773) (lf 933984)) (node (lf 10330573028832560988168) (lf 14363025554) (lf 3539297) (lf 10330573028832560988168)) (node (lf 7315365933) (lf 1941733) (lf 1425432) (lf 7315365933)) (node (lf 66524279021593) (lf 132506990739664) (lf 1425532) (lf 66524279021593))) (node (node (lf 13691617421) (lf 14027432139) (lf 3506487) (lf 16107061360)) (node (lf 10335993998) (lf 118761685926086) (lf 3211631) (lf 10335993998)) (node (lf 1450033) (lf 127008761233574) (lf 12214255644) (lf 1450033)) (node (lf 68723570810909) (lf 68727597867093) (lf 14362001466) (lf 68723570810909))) (node (node (lf 1812127763) (lf 114363102478534) (lf 3293509) (lf 1812127763)) (node (lf 1876149) (lf 136354006204616) (lf 3506553) (lf 1876149)) (node (lf 4094107701) (lf 1941731) (lf 12214255651) (lf 4094107701)) (node (lf 1745097) (lf 14020102025498824900668) (lf 1015875) (lf 1745097)))) (node (node (node (lf 13355835527) (lf 127008023109831) (lf 3326211) (lf 786522)) (node (lf 12282159251) (lf 131955422757064) (lf 3359067) (lf 12282159251)) (node (lf 12416589993) (lf 12987084341976450662480) (lf 475152) (lf 12416589993)) (node (lf 11437260579116744491030) (lf 1648379043718676558) (lf 1425466) (lf 11437260579116744491030))) (node (node (lf 10403045515) (lf 50033081294923) (lf 3195173) (lf 16107044965)) (node (lf 50029725442059) (lf 14564368595) (lf 3424615) (lf 50029725442059)) (node (lf 15906218155) (lf 61029942616103) (lf 14362001432) (lf 15906218155)) (node (lf 12416639145) (lf 64329148555347) (lf 117659958689846) (lf 12416639145))) (node (node (lf 11745222795) (lf 8707854109071898132620) (lf 3391803) (lf 1015922)) (node (lf 811043) (lf 1777753) (lf 3457393) (lf 811043)) (node (lf 11879702701) (lf 62129454243881) (lf 14362001436) (lf 11879702701)) (node (lf 174826577150006) (lf 2039929) (lf 1876026) (lf 174826577150006))) (node (node (lf 10403094675) (lf 1712209) (lf 3424585) (lf 10403094675)) (node (lf 56628540137479) (lf 68725987057755) (lf 3391869) (lf 56628540137479)) (node (lf 12685058227) (lf 15906463915) (lf 13825064995) (lf 12685058227)) (node (lf 1876181) (lf 1056863) (lf 13825253454) (lf 1876181))))) (node (node (node (node (lf 1138823) (lf 43435608825863) (lf 1720445433782452286) (lf 136353267253326)) (node (lf 14161240211) (lf 53331750412305) (lf 3359055) (lf 14161240211)) (node (lf 127005875364007) (lf 68725987057693) (lf 3359103) (lf 127005875364007)) (node (lf 9002857885867424759956) (lf 1941613) (lf 786467) (lf 9002857885867424759956))) (node (node (lf 22541666230281) (lf 1646665) (lf 3547567) (lf 933978)) (node (lf 14429905047) (lf 63227623530515) (lf 3318163) (lf 14429905047)) (node (lf 96218878664843) (lf 126459139874978) (lf 1875984) (lf 96218878664843)) (node (lf 101167352135830) (lf 62129722695761) (lf 1425504) (lf 101167352135830))) (node (node (lf 13624500363) (lf 113813212455051) (lf 3244331) (lf 16644874360)) (node (lf 10478164980977407000588) (lf 12617996333166656897094) (lf 3309929) (lf 10478164980977407000588)) (node (lf 97318524510351) (lf 13208364209916567142438) (lf 16107044888) (lf 97318524510351)) (node (lf 11584834534455804051498) (lf 1666395641519685682) (lf 126456051843126) (lf 11584834534455804051498))) (node (node (lf 13892968591) (lf 61028197556295) (lf 3162431) (lf 13892968591)) (node (lf 10773348927599370633250) (lf 66526426882073) (lf 3506547) (lf 10773348927599370633250)) (node (lf 16174686377) (lf 136905372803303) (lf 15435874332) (lf 16174686377)) (node (lf 581699) (lf 136904835801273) (lf 1015866) (lf 581699)))) (node (node (node (lf 1335435) (lf 56630151012359) (lf 8658034801) (lf 14362124374)) (node (lf 46731190542357) (lf 53331750363153) (lf 3391829) (lf 46731190542357)) (node (lf 8486322021408760414342) (lf 6510338135) (lf 3473791) (lf 8486322021408760414342)) (node (lf 34638441930775) (lf 13429788191944442740780) (lf 16107044899) (lf 34638441930775))) (node (node (lf 2885787659) (lf 14027399367) (lf 3277077) (lf 1876064)) (node (lf 31337759301641) (lf 118211795902611) (lf 3473761) (lf 31337759301641)) (node (lf 3020251149) (lf 958565) (lf 16643981328) (lf 3020251149)) (node (lf 31339772715033) (lf 111225898279995991730552880) (lf 16107552880) (lf 31339772715033))) (node (node (lf 42333143965709) (lf 7315497035) (lf 3309875) (lf 15435972710)) (node (lf 1269903) (lf 119311441748167) (lf 3309933) (lf 1269903)) (node (lf 96768768688270) (lf 127558852821190) (lf 286748) (lf 96768768688270)) (node (lf 11584834533905444192282) (lf 66528306159701) (lf 12214829110) (lf 11584834533905444192282))) (node (node (lf 10035389090457605750792) (lf 100949364644900102929465358) (lf 3178821) (lf 10035389090457605750792)) (node (lf 1876137) (lf 136903762043093) (lf 3408249) (lf 1876137)) (node (lf 100617462112403) (lf 8855486620552901755048) (lf 1015836) (lf 100617462112403)) (node (lf 630857) (lf 136904768684216) (lf 15435874371) (lf 630857)))) (node (node (node (lf 4764917767) (lf 118211393167559) (lf 3187075) (lf 14362230870)) (node (lf 30238247673863) (lf 114912791199944) (lf 3473751) (lf 30238247673863)) (node (lf 11879653543) (lf 106390194929471084095537232) (lf 229392) (lf 11879653543)) (node (lf 11437260579666835947542) (lf 7584211047) (lf 16644333688) (lf 11437260579666835947542))) (node (node (lf 5033385995) (lf 15638077641) (lf 3490077) (lf 16643981408)) (node (lf 1269787) (lf 1744981) (lf 3195235) (lf 1269787)) (node (lf 7315234829) (lf 2007269) (lf 12214255640) (lf 7315234829)) (node (lf 11511025036863824265240) (lf 132506990739632) (lf 12214288438) (lf 11511025036863824265240))) (node (node (lf 1171471) (lf 15906480331) (lf 3522871) (lf 136355548954736)) (node (lf 319523) (lf 118761685926038) (lf 3285391) (lf 319523)) (node (lf 62125695672337) (lf 1908841) (lf 475164) (lf 62125695672337)) (node (lf 68723570745373) (lf 68727597867061) (lf 737338) (lf 68723570745373))) (node (node (lf 5570224147) (lf 114363102478478) (lf 3342661) (lf 5570224147)) (node (lf 1026919682631073954) (lf 12765570287955625001034) (lf 3187075) (lf 1026919682631073954)) (node (lf 7852204085) (lf 15906660523) (lf 12215148598) (lf 7852204085)) (node (lf 1876169) (lf 14020102025498824769596) (lf 117661569302606) (lf 1876169)))) (node (node (node (lf 11208417415) (lf 118211393151111) (lf 3350935) (lf 827482)) (node (lf 14429642899) (lf 1728595) (lf 3391835) (lf 14429642899)) (node (lf 15637815465) (lf 12987084341976316444752) (lf 13825064976) (lf 15637815465)) (node (lf 101717107957927) (lf 1974385) (lf 1425475) (lf 101717107957927))) (node (node (lf 11476787339) (lf 43435877294091) (lf 3227941) (lf 16108003440)) (node (lf 50031738724379) (lf 16443416787) (lf 3457383) (lf 50031738724379)) (node (lf 12685025453) (lf 61029808365639) (lf 737304) (lf 12685025453)) (node (lf 16711622839) (lf 64329148424243) (lf 12214550582) (lf 16711622839))) (node (node (lf 13892706443) (lf 1695823) (lf 3440955) (lf 16644014200)) (node (lf 1368227) (lf 53332287348821) (lf 3482023) (lf 1368227)) (node (lf 132503030849709) (lf 66528037642313) (lf 737308) (lf 132503030849709)) (node (lf 1548473) (lf 13872528070710125199448) (lf 15435874362) (lf 1548473))) (node (node (lf 10403111059) (lf 53331750412365) (lf 3490121) (lf 10403111059)) (node (lf 100617059377319) (lf 53332555816989) (lf 3416479) (lf 100617059377319)) (node (lf 16443154611) (lf 1859787) (lf 13825761358) (lf 16443154611)) (node (lf 125358554317000) (lf 1056831) (lf 15369617486) (lf 125358554317000))))) (node (node (node (node (lf 1204359) (lf 56630687899719) (lf 8658067577) (lf 13825441870)) (node (lf 14161436819) (lf 62127843434513) (lf 3440975) (lf 14161436819)) (node (lf 127005875298439) (lf 1810644) (lf 3383707) (lf 127005875298439)) (node (lf 1499191) (lf 68727060930637) (lf 1335392) (lf 1499191))) (node (node (lf 40133852274697) (lf 4899528713) (lf 3383707) (lf 16643981402)) (node (lf 118209782145159) (lf 63228026216531) (lf 3375457) (lf 118209782145159)) (node (lf 11745468587) (lf 827491) (lf 15435874320) (lf 11745468587)) (node (lf 101167352037526) (lf 62129722695729) (lf 1425509) (lf 101167352037526))) (node (node (lf 7453250302387237781643) (lf 13893197963) (lf 3326251) (lf 1015909)) (node (lf 10478164998020038606868) (lf 12617996333166656897046) (lf 3342697) (lf 10478164998020038606868)) (node (lf 97318524477583) (lf 13208364209366475784230) (lf 933912) (lf 97318524477583)) (node (lf 11584834534455804051482) (lf 1666395090623021106) (lf 131953610063926) (lf 11584834534455804051482))) (node (node (lf 927837190347636870) (lf 61028197556239) (lf 3309887) (lf 927837190347636870)) (node (lf 1482915) (lf 53332287332377) (lf 3539315) (lf 1482915)) (node (lf 1466419) (lf 136904835915945) (lf 16107044892) (lf 1466419)) (node (lf 614467) (lf 136905574121688) (lf 14362001475) (lf 614467)))) (node (node (node (lf 1335443) (lf 56630687883271) (lf 8658034785) (lf 15369683030)) (node (lf 10182981059645553156114) (lf 62128917192721) (lf 3359063) (lf 10182981059645553156114)) (node (lf 3825541159) (lf 6510338127) (lf 3506559) (lf 3825541159)) (node (lf 34638307680279) (lf 16175177933) (lf 16107462768) (lf 34638307680279))) (node (node (lf 5033271307) (lf 14564270279) (lf 3277079) (lf 15435874400)) (node (lf 10330573011789929414664) (lf 14363033811) (lf 3490145) (lf 10330573011789929414664)) (node (lf 7315234859) (lf 1876195) (lf 1015824) (lf 7315234859)) (node (lf 66524279136281) (lf 132507057660081) (lf 1425522) (lf 66524279136281))) (node (node (lf 11543879818) (lf 5167996941) (lf 3408183) (lf 136354877866086)) (node (lf 1237135) (lf 119311441649815) (lf 3342701) (lf 1237135)) (node (lf 96768768655502) (lf 127558852821158) (lf 1335324) (lf 96768768655502)) (node (lf 1548349) (lf 68727329415253) (lf 548922) (lf 1548349))) (node (node (lf 10035389090457605734408) (lf 100949364644900102929432590) (lf 3195205) (lf 10035389090457605734408)) (node (lf 1482925) (lf 136903762043081) (lf 3424633) (lf 1482925)) (node (lf 98968060313746) (lf 9150634525732254580904) (lf 1425443) (lf 98968060313746)) (node (lf 11953940565911115726914) (lf 68727329366077) (lf 16107044931) (lf 11953940565911115726914)))) (node (node (node (lf 10134610055) (lf 127007486189767) (lf 3260675) (lf 136353804124246)) (node (lf 47832447000599) (lf 131955422773452) (lf 3490135) (lf 47832447000599)) (node (lf 12416524455) (lf 12987084341976450695256) (lf 1425424) (lf 12416524455)) (node (lf 11437233557518980268054) (lf 7584211023) (lf 1335420) (lf 11437233557518980268054))) (node (node (lf 9597722763) (lf 15638143177) (lf 3522845) (lf 1015904)) (node (lf 32437539397651) (lf 7852433491) (lf 3342691) (lf 32437539397651)) (node (lf 11879686315) (lf 1892455) (lf 475160) (lf 11879686315)) (node (lf 12416639157) (lf 132506990543024) (lf 12214362166) (lf 12416639157))) (node (node (lf 43431850270731) (lf 15906513101) (lf 3211577) (lf 16107143280)) (node (lf 352291) (lf 118761685827734) (lf 3375473) (lf 352291)) (node (lf 62125695639569) (lf 66528037642343) (lf 548892) (lf 62125695639569)) (node (lf 12685050028) (lf 136905641074869) (lf 786490) (lf 12685050028))) (node (node (lf 3422773267) (lf 114363102445710) (lf 3162439) (lf 3422773267)) (node (lf 1368103) (lf 12765570287955625000986) (lf 3219847) (lf 1368103)) (node (lf 7852171285) (lf 1941707) (lf 475171) (lf 7852171285)) (node (lf 1745101) (lf 14020102025498287898684) (lf 13825163342) (lf 1745101)))) (node (node (node (lf 13355901063) (lf 963883583378350214) (lf 3449251) (lf 1876058)) (node (lf 118209782145171) (lf 50033618231379) (lf 3440987) (lf 118209782145171)) (node (lf 15637881001) (lf 1859683) (lf 14362001424) (lf 15637881001)) (node (lf 101717107859607) (lf 62129856946281) (lf 13825851470) (lf 101717107859607))) (node (node (lf 13624270987) (lf 50033081278475) (lf 3309861) (lf 933989)) (node (lf 50031738707979) (lf 16443449557) (lf 3506535) (lf 50031738707979)) (node (lf 15906349229) (lf 61029808136231) (lf 786456) (lf 15906349229)) (node (lf 16711622837) (lf 63228563054643) (lf 12214599734) (lf 16711622837))) (node (node (lf 113811198697611) (lf 44535523139655) (lf 3473723) (lf 113811198697611)) (node (lf 1400995) (lf 53332287348809) (lf 3506545) (lf 1400995)) (node (lf 11879702697) (lf 66528037642281) (lf 786460) (lf 11879702697)) (node (lf 1548465) (lf 13872528070710125199416) (lf 16107044922) (lf 1548465))) (node (node (lf 12013723795) (lf 62127843434573) (lf 3539273) (lf 12013723795)) (node (lf 127005338443943) (lf 68725718605853) (lf 3441021) (lf 127005338443943)) (node (lf 12685090997) (lf 1859755) (lf 14362001443) (lf 12685090997)) (node (lf 1630279) (lf 909407) (lf 126457662455886) (lf 1630279))))) (node (node (node (node (lf 1335431) (lf 56630687948871) (lf 8658067569) (lf 14362034262)) (node (lf 15944596496403) (lf 53331750395921) (lf 3457359) (lf 15944596496403)) (node (lf 6715398561535624495238) (lf 1810636) (lf 3408255) (lf 6715398561535624495238)) (node (lf 34638441930803) (lf 68727060930605) (lf 15435874339) (lf 34638441930803))) (node (node (lf 1138699) (lf 5973352521) (lf 3457297) (lf 1015898)) (node (lf 963870385950048390) (lf 50033618214931) (lf 3408225) (lf 963870385950048390)) (node (lf 11745452171) (lf 860261) (lf 16107044880) (lf 11745452171)) (node (lf 100617260679318) (lf 111225898279995991999184976) (lf 1876142) (lf 100617260679318))) (node (node (lf 15944059559947) (lf 1679437) (lf 3211569) (lf 1876092)) (node (lf 10478164998020038606860) (lf 12617996333166656798742) (lf 3178861) (lf 10478164998020038606860)) (node (lf 96218744414351) (lf 128108608413863) (lf 16643981336) (lf 96218744414351)) (node (lf 11584834534455803985946) (lf 2007157) (lf 12214747190) (lf 11584834534455803985946))) (node (node (lf 9346855575561) (lf 100949364644900102929465414) (lf 3350935) (lf 9346855575561)) (node (lf 1417385) (lf 53332287234073) (lf 3252619) (lf 1417385)) (node (lf 63225878470707) (lf 136905372803273) (lf 933916) (lf 63225878470707)) (node (lf 680003) (lf 136905574121656) (lf 737347) (lf 680003)))) (node (node (node (lf 89070240874630) (lf 98531217785703672605851654) (lf 8657969249) (lf 126458199326806)) (node (lf 1237015) (lf 132505178595533) (lf 3408215) (lf 1237015)) (node (lf 3825606697) (lf 6376087639) (lf 3539327) (lf 3825606697)) (node (lf 34638307581975) (lf 16175177901) (lf 1335410) (lf 34638307581975))) (node (node (lf 5033287691) (lf 15638012103) (lf 3522841) (lf 16107044960)) (node (lf 10330573028832560988180) (lf 14228807826) (lf 3514795) (lf 10330573028832560988180)) (node (lf 7315267629) (lf 1908965) (lf 229400) (lf 7315267629)) (node (lf 66524279119897) (lf 132506789224625) (lf 16644423800) (lf 66524279119897))) (node (node (lf 13691363466) (lf 7315496973) (lf 3424567) (lf 15436054630)) (node (lf 10403111055) (lf 118211661586583) (lf 3162479) (lf 10403111055)) (node (lf 96218677297294) (lf 127558852591782) (lf 1425436) (lf 96218677297294)) (node (lf 68723570860061) (lf 68727329415221) (lf 13825065018) (lf 68723570860061))) (node (node (lf 1204243) (lf 114912858267791) (lf 3227973) (lf 1204243)) (node (lf 1876141) (lf 119311374647496) (lf 3449251) (lf 1876141)) (node (lf 1482805) (lf 9150666052578913616040) (lf 1425571) (lf 1482805)) (node (lf 1679561) (lf 14020102025498824900700) (lf 16643981379) (lf 1679561)))) (node (node (node (lf 11208351879) (lf 127008023060679) (lf 3293443) (lf 14362312790)) (node (lf 10256777044238822162438) (lf 131955422773448) (lf 3539287) (lf 10256777044238822162438)) (node (lf 15637749927) (lf 12987084341976450695248) (lf 12214255632) (lf 15637749927)) (node (lf 11437260579666835849238) (lf 7449927759) (lf 12215238710) (lf 11437260579666835849238))) (node (node (lf 10403029131) (lf 1663051) (lf 3178789) (lf 15436914790)) (node (lf 50029725442067) (lf 102762974726248130400632852) (lf 3359079) (lf 50029725442067)) (node (lf 12684992683) (lf 61029942616163) (lf 13825064984) (lf 12684992683)) (node (lf 136901614297269) (lf 132506722107568) (lf 113261912113206) (lf 136901614297269))) (node (node (lf 43431850270727) (lf 14027432077) (lf 3359035) (lf 16643981426)) (node (lf 417827) (lf 118211594469526) (lf 3441009) (lf 417827)) (node (lf 1369121227708629008) (lf 62129454243913) (lf 13825064988) (lf 1369121227708629008)) (node (lf 4228341815) (lf 134705476960436) (lf 827450) (lf 4228341815))) (node (node (lf 10134659219) (lf 113813011087502) (lf 3342663) (lf 10134659219)) (node (lf 56628540153895) (lf 12765570287955624935450) (lf 3375485) (lf 56628540153895)) (node (lf 12416622771) (lf 1941675) (lf 1335354) (lf 12416622771)) (node (lf 1876173) (lf 1056879) (lf 13825212494) (lf 1876173)))) (node (node (node (lf 13356032135) (lf 1035941177416278150) (lf 3482023) (lf 15435874394)) (node (lf 12282159239) (lf 63227757764691) (lf 3473755) (lf 12282159239)) (node (lf 1400875) (lf 13060754226330580041762) (lf 737296) (lf 1400875)) (node (lf 828762948696850582) (lf 62129856946257) (lf 14362722390) (lf 828762948696850582))) (node (node (lf 11476885643) (lf 12175202411205714526218) (lf 3326245) (lf 1876082)) (node (lf 10403070090) (lf 14564368533) (lf 3178857) (lf 10403070090)) (node (lf 8707709976289488486540) (lf 13208364209916567371846) (lf 1875992) (lf 8707709976289488486540)) (node (lf 16711622825) (lf 1666395641519816786) (lf 12214640694) (lf 16711622825))) (node (node (lf 11745222791) (lf 61028331806795) (lf 3506491) (lf 11745222791)) (node (lf 1466531) (lf 66526963769431) (lf 3359091) (lf 1466531)) (node (lf 16174686383) (lf 108807456308923179341512744) (lf 827420) (lf 16174686383)) (node (lf 1515697) (lf 13872528070710125068344) (lf 933946) (lf 1515697))) (node (node (lf 14161207443) (lf 53331750412361) (lf 3162443) (lf 14161207443)) (node (lf 127005875314855) (lf 53332555767837) (lf 3506557) (lf 127005875314855)) (node (lf 16443187381) (lf 1663147) (lf 14362632278) (lf 16443187381)) (node (lf 47834058006599) (lf 909375) (lf 131955220676686) (lf 47834058006599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f21c5c3290715 0xcfa32ec393072a 0xd0219fc1e303d2 0x7ea069c0d301b2) (w 0x8ac139465f8462 0xe4c2d5466184ee 0x141425b46638b52 0x18b41aa86328ccb)) (q (w 0x19a617485408ccf 0x194c31782e90a85 0x1934334862c8cd7 0x19b627784ec8cd3) (w 0x19be27684ef09ad 0x12a2338c23105e1 0x19d6276867389de 0x19e61ef86778632))) (q (q (w 0x100a33dc35507b5 0x1292212c4250a06 0x1414281467d8a0a 0x1a0620184a50cff) (w 0x199427446838632 0x115e28284568d0b 0xa342924687894a 0x128c21e46898c92)) (q (w 0x1a2e0f680e308e2 0x13a225dc41f0975 0x1a36201867f8cfe 0x9d2347c67b0726) (w 0x94432f4691802a 0x1352349c2750cbf 0xbec2b246958a0a 0x143420146978c42)))) (q (q (q (w 0x1a6614683188a1b 0x181a34dc0630299 0x186234ec3090616 0x1a7634e8609061e) (w 0x1122349c69304ed 0x28c068444989e6 0x8bc1a3836c8d3f 0xedc12a83b28d43)) (q (w 0x8ac11882d48d47 0x12de34a84b68d4b 0x8ac10f828f03f5 0x1a9e1b183b28d2b) (w 0x129a354c2b90cbd 0x3a355c4f909f6 0x18c2db46ad8afe 0x16400746af8b2e))) (q (q (w 0x12b2358c5970ae6 0x136c24346b3895e 0x12262578488890f 0x1262227c41d089d) (w 0x1ad625284998a0a 0x1162210c42108bd 0x1084250445989f6 0x16062c0800e8843)) (q (w 0x3a35bc49909ed 0x161400746b98b2a 0x15de2bb800e8b0b 0x100a35dc21904e1) (w 0x18c2fa45098a12 0x18c2d146bd8b42 0xc2431346bf8bee 0x13bc24846c18c6a))))) (q (q (q (q (w 0x1236282848c8d87 0x52a2b9c573001d 0x123425246c58246 0x1b2627d84f88d8f) (w 0x3ca365c06301a1 0x18c0a546cd82b2 0x18342bf80f28d9f 0x183623581ec8aff)) (q (w 0x1656323859501e5 0x106e071841b087d 0x69a21fc15d0d99 0x782366c0db01be) (w 0x116422646d182be 0x1b4e0cc81c5089b 0x120a36ac30b062d 0x1b5e25284838a0a))) (q (q (w 0x13ec24d46d984da 0xbd436dc48f0937 0x16c40af86548dbb 0x102420286328dbf) (w 0xd0c25d84928dc3 0x1212371c2c70927 0x40c1a746e589de 0x1ba6081814e8dcf)) (q (w 0x9d413982210086 0xa9430f46eb80ba 0xd541a146ed8c96 0x15be2b7800e8ddf) (w 0x3a366c6cd001d 0xaac169457b8af6 0x42606d81088de3 0xed41d9823306d9)))) (q (q (q (w 0x1bd60bd816c8de7 0x1bde07d815d0299 0x1be6197833307cd 0x1bee1188235076d) (w 0x9dc11882510531 0x107c26c46fd84ea 0x167c16f85ae883f 0x18d417e861889b3)) (q (w 0x7d414c46ff8aba 0x19bc1f0470183e2 0x1c0e33383a70cdf 0x137a270c4ef09c1) (w 0x19d418d44df8a0a 0xfcc20e84fc8a0b 0x1a1c18d441d89da 0x13ae36484ea89db))) (q (q (w 0x1862382c15f0765 0x1042383c5f70622 0x421b870989e6 0xf2c1ef470b81c6) (w 0x1c3e17483de8e1b 0x104620984110001 0x662209c22b0441 0x59c226c1c3089a)) (q (w 0x104e20982728e23 0x7540f0471384ee 0x3a438bc1630e2b 0xc342fa471981ce) (w 0x72a383c7070612 0x118238dc40102ce 0xf241f944238846 0xc0c0e783f288c3)))))) (q (q (q (q (q (w 0x1c3e0d6870e8e3b 0x342282c2e90a0a 0xcb4191471f811e 0x115c27b432381c2) (w 0x73c1f981c50e43 0x17540b386ff0aba 0x2cc31a840107f2 0xc6c33a83e08e47)) (q (w 0x19be33783aa8637 0x52a392c1670789 0x52a09dc1370276 0x59c0e247278226) (w 0x1cae0dc81e08e53 0x187a396c3830761 0xc6a397c62d0612 0x11fa18dc28d06aa))) (q (q (w 0x18c2b7447f89e6 0x6c068473180c2 0x8b410f473380c2 0x1cde16b82d30e6b) (w 0x68a39cc4ef0971 0x9da39dc109022a 0x7c16b473d8432 0x18c139473f8036)) (q (w 0x1aa635482d48e83 0xec41da811b06d9 0x1d1610d82d68e87 0xf941f5817f07ad) (w 0x1d1e1a983ea82ff 0xfe41d584b70685 0x49c0a744b787fa 0x1d2e03182768e93)))) (q (q (q (w 0x11aa39dc73b034d 0x11ae0f680010e12 0x22c04380250042 0x1562384c0af0162) (w 0x8723a6c6070176 0x7d4183474f845a 0x12bc26e4305860a 0xd261a48322860f)) (q (w 0x68a3a8c1b5087d 0x10fc3a8875382d6 0x100c33f83de887f 0xc523a8c3c90cff) (w 0x126c28347558d02 0xbe420182f30eaf 0x11aa3acc3090812 0xeca3adc239047a))) (q (q (w 0xd8c1db475d82c6 0xb1c36383188ebf 0xa9c14e846a8ec3 0xecc1c881fa8ec7) (w 0x9541c043918df6 0x197e118865f03f6 0xd54174867707c1 0x1d9610c82d68cef)) (q (w 0x53a3b3c2f905ed 0xe413947278e4e 0x1ad418a47698082 0x138a3b6c2f50ed7) (w 0x1dbe25083bf095e 0x8fc20c84670901 0xc1c25647718002 0x142e2858402860f))))) (q (q (q (q (w 0x124624886730629 0x100a339c281074d 0xc0c3aa47738a0e 0x1dde17c87548eeb) (w 0x100c27c84fb0a0d 0x7b23bcc3ef0a0f 0x129c18a447388e6 0xc4a27cc4f909f6)) (q (w 0x1252281c5030cfa 0x108c2874495895e 0x114e23484528cfb 0x1dee168801d05a5) (w 0x1df6139801904e1 0xfd23bfc1cf0389 0x12b625684af09fe 0x1dee3bd821f05a1))) (q (q (w 0x1df6138877d0441 0xbd43c0c6b5062d 0x12a436182c48f07 0xd3408a83ea8f0b) (w 0x11bc0f6478786ca 0xd3400f821c88df 0xd8c1f247898696 0x1e3608b836a8f17)) (q (w 0x1b1c189478f87d6 0x11c40f64791858e 0x1e4e33a83da88e3 0xc62281c5030805) (w 0x12bc25046d98db2 0x19f633e84028943 0x7123cac1d70b31 0x1b9425c467d8cfa)))) (q (q (q (w 0x1a0634083168973 0x1b96201875705e9 0xf6a3abc3530765 0x864168479786a6) (w 0x1e6e1b183b08f33 0x9b23cec0f50681 0x6ec1f4479f83fa 0x5b606f816c8f43)) (q (w 0xf5a083c0db020d 0x37409443d78666 0x42e06d810a8253 0xdaa350c32f0d41) (w 0xcbc1b7436b865e 0xdb6197836c86df 0x1cc237ac0df0de9 0x354090473180b6))) (q (q (w 0x19ee205867a8243 0x8421afc32706bd 0x79411f421183c6 0xd861938360847f) (w 0xe2206bc0d702d1 0x78c10741698652 0xc7e06c831e841f 0x1c3a190c0d90641)) (q (w 0x1643a44389881a 0x1d2618487668e1f 0x10fa34cc40f0d31 0x7943b8443f801a) (w 0x1b4e0eb86d28ecf 0x1d82282c40d0a09 0x7943ad47618616 0x1dc618487768eb7))))))) (q (q (q (q (q (q (w 0x1e423b1c1e70ec5 0xc243b647778616 0x19de20686768edb 0x218dc40f0635) (w 0x10640004417882e 0x620a80008833 0x38a20ac43701c5 0x10ec07144378872)) (q (w 0x38e21e80e28873 0x76221dc46503b1 0x11b40f641d988c6 0x10f623d822883db) (w 0x8a2231c4790451 0x122c15b422988fa 0x11962688398856f 0x100a1ccc4cf0731))) (q (q (w 0x13ec21844038a1e 0xade27d82b68863 0x109a231c4ef08c5 0x12bc219442789b6) (w 0x10f6257843c8867 0x10ba214c4690851 0x11a421a442f88d2 0x11a62798474886b)) (q (w 0x762220c4f30881 0x13cc1cc41d989e6 0x11b627a84b28733 0x7b221bc4f5086d) (w 0x139c21c41ed89ea 0x11be273846e8873 0x105a000c4d30001 0x128c23844178946)))) (q (q (q (w 0x1116233844488e3 0x3a20cc4670831 0x39400740db81b6 0x386070800e81cb) (w 0x3a06ec0dd001d 0x162400740df81be 0x11d62c7800e88cf 0x3a23cc58d001d)) (q (w 0x164c007447b8a9a 0x1e00380f2801f 0x3ca005c00b01e5 0x7a418f400d801a) (w 0xc7e0f4832081e7 0xc7a079c32501e5 0x45c350431f864a 0x11f600186ea8643))) (q (q (w 0x32245c4090ee1 0x7f413844a38306 0x75c0dd8596895f 0x133e05d877e8967) (w 0x13460eb80a30b2d 0x134e005800701bd 0x2ec1fa86b705ed 0x15ba26dc1cf05fa)) (q (w 0x139e005800d000e 0x15ba277c005017d 0xfca04ec09d014a 0x82c13640a58d92) (w 0x1d6a105c39700ae 0x1adc17a44f38552 0xbd436d82c489eb 0x6f40df84e689f7))))) (q (q (q (q (w 0x13d41f9450f8b4e 0x1dca27ac1cf0176 0x73c2cc40a5814a 0x13442cc454d87e6) (w 0x12ce259859889a3 0xfcc26783bb05e9 0x13dc22c849b0b13 0x2ec0e784250ee6)) (q (w 0x163e1dd83f28b1b 0xb122c9c24504e5 0x5c06d46a1812a 0x107620e83de8d6f) (w 0x132a261c4710985 0xd7a238c16908e2 0xcec1df44c18982 0xf42b744cb8586))) (q (q (w 0x13d617e84f4807b 0x1bae1c383850d15 0xb4a3b8c423099d 0xf1c1f4477f8536) (w 0xbf405d85888f23 0x1dbe3b782f28b13 0xec23d1c01905ad 0x127433683db06a6)) (q (w 0x139e2d384e68f4b 0xb0c179825d0625 0x1434361849b0d66 0xc4a3d3c5090ee6) (w 0x1b0c25382c304c2 0xb0a130c49d0936 0x97c13183130d8e 0x9863d3826105e6)))) (q (q (q (w 0x98e1ca82810a05 0x98224ec11106bd 0xbec2a74261854a 0x143435983170a07) (w 0xaba361c3950502 0x1e9e16a82d100fe 0x4c40b44217842e 0x5a23d4c3ef07e6)) (q (w 0xba429847ab8992 0x1cb23d7c5af0f5b 0x1ec61ed83ef06a6 0x13023d9c7af0ea9) (w 0xf7c150811103da 0x126433682f307b6 0xbca0f6c4f709fa 0x13243d2846f0542))) (q (q (w 0x7b41f787a90706 0x9e412f827f04f6 0x1ea20f6c3c9072e 0x1314266835f03d6) (w 0x4c408881710836 0xfbc1f983db07be 0x129c25486c90cda 0x16c41e481ed0626)) (q (w 0x16bc2b6859b0b4a 0x1ecc1cb86c30b56 0xeca0b8c5030f5e 0x16b20f6c3b50466) (w 0x4420c417182e2 0x461368267005e 0x9ee1ed849d07bd 0x9ea0b8c1710b41)))))) (q (q (q (q (q (w 0xfca13dc7a903d6 0x8bc1a6427f89f2 0x1e1418a435f86a2 0x127604081a288df) (w 0xf0c17a81c107e5 0x1dcc270849b0d92 0x81c16143c38a12 0x7c411587a68983)) (q (w 0x85e0f882168457 0x1316364866d0f61 0x4820b8c1710b45 0xb52221c4390886) (w 0x130c1b044c98142 0x130e0dd81e086c3 0xc0c0e784ad062d 0xd2c00f810689f3))) (q (q (w 0x5dc0b64503869a 0x414361c1a7034a 0x26c2b74105813e 0xb54029879e8adf) (w 0xa4c1d8478581a2 0xbb417581fa8f3f 0x7c41b3817e8f4b 0x1ece1c683b08f63)) (q (w 0x5fa3dac11909cd 0x14c23dbc1f10466 0x16b413087b985c2 0x168c2d085b105f2) (w 0xe3c3c384e68f77 0xf540fa879f06e2 0x169c1b1878b02fe 0x168417c86808f0f)))) (q (q (q (w 0x1e1c2d583950502 0x96c3dd859f042e 0x85e2d185b102e2 0xe5c2c6c58d0a9d) (w 0x16c417c85a90b5a 0x168c2cc82170b42 0x1e1e1408316842f 0x23c05d808d0159)) (q (w 0x940688599079e 0x1334239842b0f52 0x15c02a84190002 0x15b42cd85a500a6) (w 0x169c3d2824704c6 0xb64130859f0a62 0x5c42d685a105f2 0x11aa046c0b3042e))) (q (q (w 0x1a401082250052 0xaa4046806b04d2 0x16943a482f30542 0x1e94123856d0b36) (w 0x9842cf85310b4e 0x10bc21481710b5a 0x129424c84830962 0xbe418984a70d92)) (q (w 0xa610b82d90b42 0x342046c2a109e5 0xb3409a81290076 0x2cc2d3834b0cbe) (w 0xf3403a875a844b 0x1d604683bf078a 0xbd403a831d0449 0x1ac0108025011a))))) (q (q (q (q (w 0x126426f802904ca 0x145425884a50852 0xecc13c81510626 0x15b42d2838d0762) (w 0x1e9413185ab06c6 0x167c29882eb0b4e 0x168417c82d904c2 0x122c10b81710b5a)) (q (w 0xa62d0821705b2 0x1d618a86b505ed 0xa62d180290b61 0x85c0b8c2d90915) (w 0x16a42d083970b46 0x1302014c5b10052 0x9e43964217854a 0x129427b831307de))) (q (q (w 0xe3c3da422585f2 0x12ba131c3b1076e 0xec0944265846e 0xe341da8381026a) (w 0x1aec13983230cc6 0x73c2c442698482 0x1b242cc854f0857 0x129425384230932)) (q (w 0x9e4189846b8962 0x16b42d387a504d2 0x5c4014859d05b2 0xb0c13282f2895f) (w 0xc52132c48d0932 0x35a260c265094a 0x14c41e280950382 0xfd410783cf0676)))) (q (q (q (w 0x92c23b844b07de 0x1d9c20c841703d6 0xbd400980710066 0x1b2416182c505e6) (w 0x129c246849909be 0x7ea225c313094a 0xb6426044f3871a 0x112a260c2a50b3a)) (q (w 0x167c15284c104f2 0x15b42cd8171095e 0x16842d682d90052 0x12be10c834a8897) (w 0x112e2d8844b0b45 0x1d9c23b81eb041d 0xcc038c0710832 0xb0c17982f50026))) (q (q (w 0x123424c81eb858a 0x1bc2107c313094a 0x84c0fd87310136 0x10662d3827104e6) (w 0x11de2d6858d0b31 0x130601484190b39 0xd4400a809d020d 0x8641b282d504ea)) (q (w 0x16261ea83e8813b 0x7ec0b0850f09ce 0x198c3d88369076a 0xdec1ba8245013a) (w 0x167413485a70982 0x1a4416a409d8052 0x27423b44c18436 0x11dc2d8409d8b62)))))))) (q (q (q (q (q (q (q (w 0x11dc131866288ef 0x5fc1ea82bb0f32 0x169c04e83e507d6 0xc5a04ec0290b3a) (w 0x16b40bfc27908d6 0x16c422585a3013a 0x183423f823e813b 0x98c124831684c7)) (q (w 0xa4019859b0b4a 0x109425282db05ba 0x128417982f50eaa 0x9262d682a50a1a) (w 0x167425287b904c9 0xb8418a42bb854a 0xaee01482bb0a62 0xb0c162801300e1))) (q (q (w 0xbcc17a87b90066 0x166c252848d0932 0xcd415285a30ada 0x9e42d685a3062e) (w 0x2742cf85ad0576 0xbca009c5a30052 0x8dc3dc82a50ed6 0x16742d387b10efa)) (q (w 0x92433185ad0052 0x7042cc40718b3e 0xf14131824b07ea 0x166c2d2833b040a) (w 0xa4414781fb0566 0xce01985a70b3a 0xbd401987b90585 0x126426f86c905e6)))) (q (q (q (w 0xa9425284a7091a 0x1c413c83170b62 0x16b400985a90cc6 0xa404e859f0492) (w 0x1a82009c5a30896 0xa3418b403385c2 0x4e00985a080e3 0x1aec260803d04e9)) (q (w 0xc1c1d4403d8432 0xb5c00a856e813b 0x129424c82f30536 0x9d411b8245062a) (w 0xa42ce82190d76 0xf242d841c185b2 0x13a418983a107b6 0xa943aa8265094a))) (q (q (w 0xb640e0859f040b 0x167400985af0b46 0xb52124c5ad0052 0x1e6410c803d00fe) (w 0x167c26c8204807b 0x16bc2d18249007a 0x16b4014859d0026 0xf6c1ce83ee807b)) (q (w 0xa940f542058792 0x19b410285b083d7 0x129c25484250d92 0x16bc16c8313094a) (w 0x92613c85ab0b5a 0xace10c87010f4d 0x167c26c82a5041d 0xf413c82490566))))) (q (q (q (q (w 0x16742b6859b066a 0x168400985a30052 0x11da01ec5ab0b5a 0xf62d0803d0cc6) (w 0x131c2d883c904f5 0x1b243368399097e 0x129425384a9084a 0xb640e082790626)) (q (w 0x70619a839b0052 0x13f41f7824b0f51 0x3cc1df876f09c2 0xe6423284c708da) (w 0x16642d883c90786 0x1e6414d820f8052 0xa42ce83350382 0x7061cd85ad0b42))) (q (q (w 0x19b4112c7970449 0x12a2124c509084a 0x9ee18a84a7098a 0xace2d683c905b2) (w 0x5840b2818309cd 0x6a41d983c10eba 0xe0c0e68353066e 0xfbc1f983db07be)) (q (w 0xafc26f86c90cda 0x129425384a9057a 0x8c4147831303f6 0xf2412482b304f2) (w 0xa42ce85a70b62 0x16a42d782d90b5a 0xf243d682488567 0x84c3d342498b62)))) (q (q (q (w 0xdd420c42bb83e2 0x16742d382690e86 0x16bc15982490052 0x16b42d8817f0b5a) (w 0x92601d827282ff 0x70415982bb02fd 0x1684014859d0b5e 0x5fe27482248053)) (q (w 0x5fc24684df0995 0x83c2d882a50792 0x13643aa82a50736 0x168401e80290b3e) (w 0x16b400985af0b46 0x1b2433682048027 0x129425384a9084a 0x1aac1f940298626))) (q (q (w 0x5fe33a8314807b 0xe841f784eb07b5 0xa61e48029073e 0x9920e0c6b30629) (w 0x94c1d84205854a 0x83e14783630d76 0xf82112c24104e1 0x12640f542538d1a)) (q (w 0x7ae18a84a5091a 0xe9c132c3070631 0xace17c85a084d3 0x4e2d180130b62) (w 0x1d9215fc2b9055d 0xf6a03dc08300f6 0x1e4c18c42db89d2 0xcde144835b05bb)))))) (q (q (q (q (q (w 0x1a641bac3070755 0xa941624399851a 0xe8615282c2873b 0xb2617986db0591) (w 0x16c21e1c421038d 0x4e00985a30812 0x72220cc1bf07d5 0x11041dd823d0242)) (q (w 0x2ec20a82f505ee 0x14542a783cf02aa 0x16b42cc82f907e6 0xeac1d3812f0b42) (w 0x108c24c841f0d92 0x12c425284ab094e 0x15b42d282810632 0x112e00983ff07f6))) (q (q (w 0x9040d286bb0f19 0x167c2cb87a509a2 0x16b42cc820503ae 0x169c17c8315094a) (w 0x8d416c801307f6 0x5440f0420587c6 0xa0422583ab039a 0xc54255841f07fe)) (q (w 0x4c1fd85a105f2 0x119614685148897 0x7840a8846b8756 0x11b61ff83fb039a) (w 0x31c2408047047d 0x55405d841b05ee 0x16641e785150a9e 0xe1c1c283ab0b5a)))) (q (q (q (w 0x8141fa83f304f2 0x1b24225859d08da 0x129c21a8499083e 0xc5425884a50956) (w 0x15b42d285a105f2 0x16ac00983ff07f6 0x8161f1835305b2 0xc0c225c4ad0629)) (q (w 0x168c10285b088db 0x11de1e485ac840b 0xc5425386c907e6 0x7840e6854f0606) (w 0x16bc1b7811b023a 0x168c2d8801307f6 0x46e102823505b2 0xfec1f383c70a99))) (q (q (w 0x81615e83d6823b 0x4742d8447f87ce 0xc5425386c90026 0x16c41fd854f0606) (w 0x1a6208ec01305b2 0x168a04ec28d013a 0xf9a08dc11b023a 0x2640b6411d8302)) (q (w 0x9fa256c1a1034a 0xfec2a7827f8606 0x4a25fc1cd0026 0x46e08d84c18966) (w 0xc5425386c90a99 0x4c1fd854f0606 0x16bc2d182d908ee 0xa8c0c380d6898b))))) (q (q (q (q (w 0x112407983bf0782 0x1bac20d8415096a 0xf7c0e881cf06ba 0x19b41f983db0cf6) (w 0x129c25484df0d92 0x153c1818315094a 0x166c2d283c9066e 0xe1c00983fb0ada)) (q (w 0x19b423b83de81af 0x1312079c3150952 0x1baa08dc5b10236 0xfba151c3d307a2) (w 0x4c1fd83c901ae 0xcde0d883e081af 0xeaa224c3fb06ba 0xffc1fd828906b6))) (q (q (w 0xa343a383aa8513 0xc54255841f0a2a 0x7840a883ff07f6 0x35c2d644c58026) (w 0x16ac26280d78b5e 0xfec18a84a70d92 0x16c42d1811b0026 0x132e05d82f4898b)) (q (w 0x12fc1e383e901ad 0xc5425386c9098a 0x46c2d5801307f6 0xeaa06bc5b10b46) (w 0x12ac1f5841f06a6 0xfec28a828d062e 0x1ebc0a8801307fe 0x1e441f944bf83c2)))) (q (q (q (w 0x119418b44c587f6 0xfec26284ff0d66 0x1ebc25f81cd0026 0x168c08d85ab01ae) (w 0x168c2d882b30b62 0x4c1fd80f281af 0x13042d781a90b62 0x168c15985a301ae)) (q (w 0x13042d740f38b62 0x35c29880f305d2 0x1fc06d40d78b46 0xe5435740f38036) (w 0xace13a85b68237 0x1baa25fc1cf07e9 0x15ca1aec35b06ba 0x13062e0800d0016))) (q (q (w 0x46e1ca811b0565 0x145a159c3710761 0xacc1a543b18506 0x17141cb85c3045a) (w 0xace11a8231072a 0x7c42e086af0d25 0xace15985b7045a 0x13162db86af04e9)) (q (w 0xfdc1e482f904f5 0xbec3b6427b87fa 0x130600384c089a3 0x16e41b187b30f49) (w 0x17041cb82610b86 0xff41ff83f705b2 0x9ee16c827a89b3 0x13862e385cb0b7a))))))) (q (q (q (q (q (q (w 0xbe426c82250b6d 0x13842e487a50b7a 0x8962e585c70b82 0xfdc17c82610989) (w 0x16f42e583fd07fe 0x8942dc85c705b2 0x46c2e242258b76 0x10ac2a8411b844a)) (q (w 0xfdc2e385b3044b 0x126436483fd07fe 0x12c425284a70846 0xff41fb82f90626) (w 0x46c2de85bb04f2 0x16f208dc5cb05b2 0x13c435982618632 0xfdc16c81a907be))) (q (q (w 0x13162e4827907fa 0x16f417c803d0631 0xf2426281e1039a 0xff41fb82d90b92) (w 0xe542e2815f04f2 0xdfc0a5403d8b2e 0x56c0a544c582be 0x28404d857289b3)) (q (w 0x17413b44e185ae 0x1c9c085814e89d7 0xc4a284c12709fb 0x143e1fe83f705f2) (w 0xffc24b84230449 0xe84247849b0d92 0xff408d81fd05b2 0x1b24112454d87ee)))) (q (q (q (w 0x125c24784230936 0x170c10c85b90742 0xff41ff83f705b2 0x16cc2e5811b03fa) (w 0x1722112c5bb0b8e 0xd4c382427b84f6 0xddc33683db091f 0x9bc28784fd0952)) (q (w 0x17241e4827b04f2 0x15342dc87a50436 0x46c1fb82d90b82 0x171419a85c70b66) (w 0x16f411285970726 0xed213dc5cb0b76 0xe3413983810286 0x165c13d8241051e))) (q (q (w 0xcd41c983230b8a 0xa9436e4143844a 0xe3438242258742 0xe5c2e183630b2e) (w 0x50c2db83950b8a 0x1e6c1b9814e8483 0x1e2400c801f0526 0xd8c12087a5043a)) (q (w 0x170c08d82b30b82 0x165c1ca85c5072e 0xeda120c1430b6e 0x165c1ca85c502be) (w 0x16ea13dc1430b6e 0x172c12085c7007a 0xf613d81430b6e 0x9ee0a182b30525))))) (q (q (q (q (w 0x524159c3770769 0x57c1a3827b06e7 0xe5c2e1811b007a 0x16dc2cb83950b8a) (w 0xe341da403d8286 0x165c0af83950b8a 0xf6a08dc3950b8a 0xf243c9427b8cda)) (q (w 0x16ec2e585c70a1e 0x9e42e483b306a6 0xf41c6811b02be 0xe542e285970482) (w 0xb641fb81430b6e 0x18c13a403d8b7a 0x50e1d985c48237 0x9418c84630951))) (q (q (w 0x118e2e084c08483 0x125e1f086850685 0x1542260c1170215 0x16f2287c3170606) (w 0x1aba2a6c5170506 0x110409043b18762 0xeec0b481c9098e 0xfcc099824f005a)) (q (w 0x1b2406382f707ea 0x129c21a84230932 0x1db418a84b1094a 0x171c18481cf0176) (w 0x5a62d985cb0b76 0x9f4133824b074d 0x199426a84bd0912 0x99e14882708393)))) (q (q (q (w 0x3ce16880f305a9 0x9c6073815b0de5 0xa4a13ec3af0295 0x57c1db83bb8d46) (w 0x131e12882928883 0xb522b7c0630e0d 0x1f406f42bf857e 0x1636050869c8ae7)) (q (w 0x169e0fa81bb05e1 0x197e1d981390019 0x77c0d186f507cd 0x18bc1b584b70cce) (w 0xeb41c044b782a2 0x3d413c84b70692 0x864085872f03fa 0x1a943a5814b0e4e))) (q (q (w 0x1da4020803f0e1e 0x1a7438380030012 0x68a1a4c56f01a2 0x1ec04084fd03be) (w 0x34434e870701b6 0xeb62b7814b0692 0x1d2c25bc6a904e9 0x1d72331c21b0e8a)) (q (w 0x1bca33ac70106ee 0x1c0433a868586ee 0x19d631582eb0642 0xd5c0ba808b0dd5) (w 0x3141f983f506b2 0x12ec21984f70686 0x71c22e845f08ae 0x14f436086ff039e)))))) (q (q (q (q (q (w 0x17a41fe840107f2 0x18bc2ae85830c52 0x2cc2ea86750d2a 0xeb40a0811f01ea) (w 0x7f4169807b0e5e 0x198c06d808305ae 0x15bc06883490c56 0x9ca0bac69d0e0e)) (q (w 0xeb40ba835986fe 0x15bc383869d0cc6 0x77c25141758c56 0x1c8c1e3815d03ba) (w 0x4d40d385bd0c62 0x5340a7808100f2 0xd2433181750b0a 0x1c1c2b7862b01a2))) (q (q (w 0x1c3c2c240798d3a 0x1e42c6869d0136 0xd2610c86fc82eb 0x2ec36981670c61) (w 0x5d407a855d0c32 0x23c34e80a30b7a 0x18d203cc5d500f2 0x17542ae8079039e)) (q (w 0x5d608181a480f3 0xeb606e80db029d 0x128e03180a10cc5 0x10fe27e843f0295) (w 0x1042c0807b06fe 0x181c251806301a2 0x1e4184861d0616 0x197c14c456f8e0e)))) (q (q (q (w 0x169c3d2836d036a 0x69c0d180fb0282 0x20c169843f0426 0x8642c080d10102) (w 0x128c2b787410e96 0xc2430e830b0c0e 0x1636383806300f2 0x1b0438d830309d9)) (q (w 0x47c2c685bb0c46 0x174c05983f9087e 0x1d0413c874b0432 0xb4c16c855b0ade) (w 0x187425185810106 0x181c383806301a2 0xfe603c830b0612 0x1c041b583e705e1))) (q (q (w 0x68c37a81df02be 0x1c9c004821303be 0x128c3a5821909fa 0xc2430e830b0c0e) (w 0xfe401f814b00f2 0x18c2b7874101a2 0x57c38042138e0e 0x1d040a58009055e)) (q (w 0x3441fc803f0ade 0x84c169870700c6 0x1e418583090c0e 0x86402184fc8427) (w 0x14221fcc27504e6 0x26c2c080630146 0x84c383861d0946 0x1e418583090c0e))))) (q (q (q (q (w 0xa6437e822a887f 0x18c05183f902be 0x10fc10c874b0486 0x128c109809b0b02) (w 0xc2430e830b0c0e 0x52a21fc70700f2 0x18c21f84ed824e 0x128c109809b0b02)) (q (w 0xc2430e830b0c0e 0x41a03cc70700f2 0x41e1a58351022e 0x1682109c3550c49) (w 0xc242d1443f80f2 0x41a03cc079087e 0x5b40d141078432 0x15be37c8642887f))) (q (q (w 0x18da2c0c1670321 0x1636196832f095e 0x86439e84b70ec9 0x7a4192870a896f) (w 0x8d411782d48b4f 0xb4c00c87348cbf 0x641a8466385ae 0xbc41694675802e)) (q (w 0x27c04c86ac8d1b 0x27c2b9469181a2 0xd3234ac1a50342 0x44c38a469d86c6) (w 0x27c08480e901ce 0x882089c1a30342 0xba420e42918522 0x1bec279441d8792)))) (q (q (q (w 0x8be117822089e7 0x53a350c22d0441 0x12438546a986fe 0x21c0624049808e) (w 0xa141d546bb816e 0x103c14082688d83 0xc0c18a4269872a 0x19ce20786728da7)) (q (w 0xfec17d878105ed 0x1c23a46db8802 0x1a23ac63f0016 0x134a36ec15d02b2) (w 0x522378c15d02b2 0x36c005800701ba 0x15da382c00b000e 0x1c1e2ec800b000e))) (q (q (w 0x16435881d70aed 0x174c0eb85ba8d63 0x52401c86b68e17 0xa943b646b78296) (w 0x1c1600687048e2b 0x13d238dc15b0d6d 0x1cb615287238792 0x534091805f01b9)) (q (w 0xf7a0adc15b0292 0xd7c10e417f82fe 0x13d615284f4843b 0x17fa397c29b0ed9) (w 0x15aa39ac283051a 0x53a3a1c2f905f6 0xe3c37947458202 0xd1c1d980d68e8f))))))))) (q (q (q (q (q (q (q (q (w 0x4a439d81350272 0x69c04182d70802 0x4d605186cd0102 0xbc41bf87010e81) (w 0x50408a81bb0de6 0x28c0d38103043e 0x1d2609c80ef045a 0x6d438281f905e1)) (q (w 0x4d40a087490376 0x20c16b82d3045a 0x1b3404081a7022a 0x77c0a541358146) (w 0x100406b4135826a 0x7d41498749876e 0xd1c0dd81df05e2 0x69c09a873b00f6))) (q (q (w 0xb5c169822d0102 0x1ee05186cd0106 0x4d6331810300c9 0x134203dc0cb00f5) (w 0x7c4157475d87f6 0x86439d476b843e 0x1c0400582930e36 0xfc00481f903ea)) (q (w 0x1cf41dd829683f3 0xeec0a581088777 0xeee35282d50642 0x1a941dd82b905e1) (w 0x1c6e1aa82688777 0x15a42b185650aae 0x188438d861e8edf 0x1dbc3ae86250bea)))) (q (q (q (w 0x1d742a7471b8802 0xb640a585a30b42 0xe401f829b0166 0xb5419087488efb) (w 0xa0430147898146 0x12941a1831706aa 0xbd424f84990976 0x127e20083ff07f6)) (q (w 0x1e2e2b482e90a5d 0x14ea24fc2fb093d 0x1e223c8c62505d2 0xfc1dd877d0296) (w 0x77c0dd81150082 0xe6051807b0072 0x28c08187410e6d 0xbc40fc87490777))) (q (q (w 0xb4c16b822d0642 0x6ec0da81df0072 0x1ec02081150336 0x2436140398146) (w 0xe6051803900f6 0x177203dc2850ced 0x17842ea807b0e8e 0x6a4200800d0376)) (q (w 0x14642e785350bb2 0x69c0a281150bb6 0x1b340318663010a 0xe434f80a300b2) (w 0x7e632f836c8337 0x178a0cdc1b50335 0xa0c36c43218792 0x1b6620083ff07f6))))) (q (q (q (q (w 0xb5c16c81fd0baa 0x40c0d3808505a6 0x18c2e780a300a6 0x1b340cd869f0a32) (w 0x28c01c869f00b2 0xbec10983428337 0xedc3c586690cd6 0x1ce425283170376)) (q (w 0x1b643c284850906 0x10041ff83fb0506 0xb540fe869f00a6 0xb4c04281a701ea) (w 0x12e43c242138146 0x18bc1aa82850686 0x18b40dd83b70c66 0x7f420083ff0426))) (q (q (w 0x2140d380f505aa 0x17fa109c0a305a6 0xedc39a86030cee 0x14dc2fe86bf0376) (w 0x1a7c0d484010426 0x149c05d849e8427 0x14940dd83b70a26 0x197c10985210a3e)) (q (w 0x40c0a2821f0456 0x2140fe81a701ea 0x18c16982d50536 0x28c34f80590d9a) (w 0x8ae05d875c8427 0x522242c29b0a3e 0x121409a849f824a 0x6e40ef8513001a)))) (q (q (q (w 0x18c2908523036a 0x28c34f80590d9a 0xe40cd821305b2 0x77c24f800c826b) (w 0x7f436c85fb0372 0x69c0bb808505ae 0x14ea242c2d90206 0x1af4310861f00f6)) (q (w 0x1c6c3b780bb0c4a 0x13c006813f0706 0x10040da81db076e 0x19c40f781f30352) (w 0xa6c16c82f103f2 0x2140d381150556 0x6ec051869f0cc6 0x2140d38147028a))) (q (q (w 0x28c02984850cc6 0x1ee34f805900c6 0x18bc1c182850e05 0x51c02783b7027e) (w 0xbc433881a703de 0x198c0fc82ab010a 0xb640d483ff07f6 0x340dd86330bee)) (q (w 0x13e0dc862b036a 0x12160fa82930769 0x13c25cc103093d 0x6e40ef81db001a) (w 0x4d403d862b036a 0x16436680630426 0x66c05180390d3e 0x168c174822a809f)))))) (q (q (q (q (q (w 0x16bc2d0854f0a62 0x175417486d880f7 0x14d42e785190bc2 0x66e042816c826b) (w 0x84e3b2829b00f5 0x4fc1c184f90b61 0x167401a803b0506 0x153c20083fb00ca)) (q (w 0x19da01ac5a30a2a 0xedc2d58065851a 0x16a404282d704de 0x1cc4109873b03f2) (w 0x14c428a85a3006a 0x6a420084e70b5e 0x6e40da81bb0146 0x13c0ef81db0b32))) (q (q (w 0x41201ac0390d3e 0xae41c84039800a 0xc00f873f01e6 0x56c2cc404f8bb2) (w 0x146403285dd009e 0x6d40ef87070baa 0x28c0d4840103f2 0x176c2f08535000a)) (q (w 0x1b0a01cc0350072 0x13e01a80050146 0x1cfc14d807b0071 0xd40dc804f0202) (w 0x17c35840358376 0xe40ef814c8073 0x75c231404f806a 0xbec2a9407b8e0e)))) (q (q (q (w 0x75c2ec41058baa 0x127a0adc00d08c6 0x6fc027815b02b2 0x1b62027c035037a) (w 0xb4c16b82d903fa 0x2ec17d87828427 0xec4109829b0e16 0x10041fd85510b7a)) (q (w 0x75c35780530136 0x75c0a585170457 0xae401c814a8573 0x75c23181590573) (w 0xe4601a81bd037e 0x37400d80bf01a1 0x118c09283908bfb 0xd40de81bf03ae))) (q (q (w 0x56c092814a8723 0x52c09185fc88c7 0x6fc0de846300f6 0x48e01a81df009e) (w 0x1c2418e818d0789 0xb2c11e82390696 0x1e1413582d907c6 0x1294217848309be)) (q (w 0x177c17d83170962 0xa0c109829b0e16 0x334065810b0b9e 0x48c029805f00c6) (w 0xfec2a985190baa 0x6fc0d4840107fe 0x15d42eb85cd009e 0xd41c885b30a6a))))) (q (q (q (q (w 0x14c109404f8966 0xd740a141238296 0x73c1e983f50706 0x15c42df85b507f6) (w 0xad42e5835303ae 0x1b2433683e107be 0x1d7418a84a70952 0xfec38580bb05f6)) (q (w 0x16f4174855103be 0x75c299804f0b92 0x50e20081a9006a 0x52402f81150215) (w 0xc841c4418d8296 0xa0c18c84a90cda 0x10041fd80630b9e 0x1a12109c2e90f2a))) (q (q (w 0x84c2ef4115822a 0x1942ee8115029a 0x17640d484010bb6 0x16cc3ca85e10a6a) (w 0x84e1be8350822b 0x18c0a3813503fa 0xa0c282414780a6 0x1cf417d83c90b9e)) (q (w 0xdfc38585e30bbe 0x4540a385530b66 0x178401a85b30f2a 0x4560a18535009e) (w 0x8e43ad80930e11 0x4141798553047a 0x126433682230e1a 0xbc42ef870b085e)))) (q (q (q (w 0xaac25884a50952 0x48c16a83190536 0x1bc04d81fd0506 0x18c01c81350b9e) (w 0xfec08a814b00a6 0x175c2e681a90802 0xd42d987950aea 0x14d402785e105d2)) (q (w 0xa8c2f141158286 0x19b414483890892 0x27425584a9083e 0x5440af85dd0d32) (w 0x10041ff83fb022a 0x1e542ba85d70b9a 0x178417480350b66 0x17540a18535009e))) (q (q (w 0xd60a185190286 0x13e050805f01a1 0xc0c14183c90a09 0x7d4157868c822b) (w 0xc0c313412383de 0x14a209ac7430ab6 0x5fa0a1c52d0792 0x13ea0a3c40107f6)) (q (w 0x12441ce42898802 0x10041fd846e8557 0xbc61f385c88597 0x8e611e82390ec5) (w 0x1bfa11ec7310759 0xd741ba4321826a 0x9fc04e869907a2 0x6c0a64391851a))))))) (q (q (q (q (q (q (w 0xe0200dc573002a 0x8d43c643d18646 0x1e3a1e9c3e707d2 0xf4c1eb82bd03e2) (w 0xa540f7829687bf 0xa5e0fa8292852b 0xabc3d38005043d 0x94011868a88c7)) (q (w 0x18d4206865a804b 0x6ec0d0446f8dc2 0xb2615282c88923 0x172c26e86b30a1d) (w 0x57c2e2828d0756 0x13ee28b85bd02a2 0xd41f4818103a9 0x3ca287c1d70b72))) (q (q (w 0xae2079c003003e 0x13ec0f0850f026e 0x16e401a83eb06a6 0xfec16c85bd05c2) (w 0x75c2cb840107fe 0x172417485bc8573 0xae60eb85330572 0x14f227dc1bb07d5)) (q (w 0x18ca171c2df05c6 0xb8e171854705c2 0x143e30482e90a71 0xdaa0cdc17b0335) (w 0x2fa119c23304fa 0x9f604186b7007e 0x17f6171850f0c29 0x2040d1865f8376)))) (q (q (q (w 0x52c169803f017e 0x9f416c80cb0192 0xa343c084ca84fb 0xfec2b4863305f6) (w 0x1d0410f46858802 0xb5415781f10e02 0x19ac342850f05a6 0x1bd402087a105c6)) (q (w 0x40c0808081017e 0xb6406481a50346 0xae413e81df02be 0x1bd43d085fc855f) (w 0x3240d182d30102 0xabc14d850f85b2 0xabe15c827d03be 0x66c17487a10a55))) (q (q (w 0x32428785210346 0x9f40ef82af0a22 0x17ca13ec2b905b2 0x682157c53705c2) (w 0x66c0d1450f82f6 0x6ec3d0819b85a6 0xba417086250c0e 0x9f429d80c90c32)) (q (w 0x121213ec2b905b2 0x13ec1ef83d706ce 0xb8431843d78f42 0xd432f44858a8a) (w 0x16404286cc8cbf 0x1a7c02782d30346 0x4f41eb404f8146 0x40c0bd81e10e0a))))) (q (q (q (q (w 0x68c031814501f6 0x1e8437c80d1034a 0x1b4409d870487af 0x19ae37c83df02be) (w 0x14ec2a082070591 0xb2620082e1055e 0x18642ae84f50c69 0x10041fd84850592)) (q (w 0x1cd436d42c98642 0x18242ac851d0e9a 0x11411b82c90c0e 0x1edc06d805104ea) (w 0x7843c6814103de 0x19ac07681810da2 0x8bc07d808f078e 0x684081809f09f6))) (q (q (w 0x26406686f90dea 0x13c2fe87a107ae 0xb6415c865f04fa 0xee01d8148809f) (w 0x12cc3d080a30335 0xba417085af0b3e 0xae402785310b46 0x1741fc404f85b2)) (q (w 0xee01d814c81db 0xfac1f382bd09e5 0x8bc11982748337 0xbdc35a86d4845f) (w 0x1d2c13a823704f2 0x1d8213ec30f00c6 0xfac2fe42b9840e 0x111424042c985b2)))) (q (q (q (w 0x78c0ff836087f3 0x7d417741e3864e 0x11161ca867286c3 0x1182240c00d09a5) (w 0xc3c1ce4461880a 0x121609284d8873b 0x85a03dc15b00f5 0x7cc3d8415b8622)) (q (w 0x35e03c80d6842f 0x1a42134c30d04d1 0x3642d344b38d3e 0x134e207878681b3) (w 0x98a26cc3950d81 0xc07641e583ca 0x98e37c83d281db 0x1a3a0f1c20703c5))) (q (q (w 0x10143a843d38816 0x13d619486ea89e7 0xd7204ec40f0139 0x102413f435d864e) (w 0xa8e19482a28b4f 0xb72120c28b0481 0xff4014428b881a 0x7ae18481ea8053)) (q (w 0xe82019c30b0065 0xbb415d42dd861e 0xc2e18684d28577 0x13e2138c0ef04e1) (w 0xc3c112430d8812 0x9061738240844b 0xa2187c4050839 0x1c9c117402987ee)))))) (q (q (q (q (q (w 0xe8600a87a2845f 0x13c20083fb04c1 0xf8c1d9426183ae 0x1076252826087c7) (w 0xffc02b820904d9 0x14c38f44d38802 0x13e61fd86d90ec2 0x1db411cc23905ed)) (q (w 0xfec2dd82fb0176 0x16fc2b8804f0802 0x134c2a885bd0932 0x107424181d70a2e) (w 0x123416e85c68cbf 0x13c32f81ff083a 0x1c1220ec70b03ae 0x3f409b865f8302))) (q (q (w 0x3f60a6814b03c2 0xf9c1e3871d0b95 0x17141ad866b8b92 0x16f41fd83530882) (w 0x96c25386c90aa2 0x10742dc8223006a 0xd6e0eb859704c2 0x16ec27080bb0e5d)) (q (w 0x16f402783fb024e 0x11060eb85970aa2 0x15440a585cb0606 0xd6c12081fd0b2e) (w 0x14cc28b840107f6 0x75c20e85b90b7a 0x165c115803889c3 0x1712115c1d70a2e)))) (q (q (q (w 0x13840a8815f09b2 0x165c1fd835b0456 0x984255841f0a2e 0xd6e0eb841d0b72) (w 0x44404b808b015d 0x1044024842d0c1a 0x16fc2b885b50002 0x1c2a000c0470096)) (q (w 0x21c05680730eba 0x1ac02b8001016a 0x145c299804f00da 0x10bc21485510b7a) (w 0xeac1ad841d0962 0xffc0a8815f0b8a 0x984255841f07f6 0x5740ac807b02de))) (q (q (w 0x1a2a000c1d70b2e 0x30417f83010262 0x15e05a80870186 0x1042035c3870b95) (w 0x1b6402a806700ae 0x1ac20a84690422 0xcd400080210046 0x16fc2b885b5009e)) (q (w 0x15442de85170a66 0xd6c20e84b1086a 0xffc0af85c50752 0x984255841f02a2) (w 0x56403d816f07f6 0x60eb859702ba 0x42e183550cd5 0x57c2e283ab06a6))))) (q (q (q (q (w 0x165c1ff83fb02a2 0x12ac20f85510b7a 0xd413084a70d92 0x60eb841d0b72) (w 0xf9c1e385a70b95 0x10041a983550b92 0x7342a885bd009e 0x16e401a800103c2)) (q (w 0x532010c1d7083a 0xf1c15185c904c6 0x5542e5830307e6 0x170c01084d904d2) (w 0x16d42cb804f07f6 0x15442de85170ae2 0x129c36484ab083e 0x7840e6835b04c2))) (q (q (w 0x8ac1cd80350002 0x860eb841d0b72 0x171c1a3846105e1 0x52c2e583030882) (w 0x8ac01080fd029a 0x15442de85c10b2e 0x73413084a70d92 0x16e401a800103c2)) (q (w 0x5a2000c1d7083a 0xfec00085cb0606 0x75c2a885bd009e 0x42c10c84408003) (w 0x52c09d81d501d2 0x16dc35781e1029a 0xc0c01a85970002 0x75c2a885bd0b96)))) (q (q (q (w 0xd4c1c882f08043 0x171403d83ab02de 0x5440af815902ba 0x73c1f983c70042) (w 0xffc1fd85cb0606 0x15c42da804f0802 0x15442de85170b7e 0x129c36484ab083e)) (q (w 0x165c251803504c2 0x75c00085b70b82 0xfec05d87148003 0x16e43858021809e) (w 0x16f42e583030002 0x75c2e381d70aa2 0x19e00184ee8003 0x145c2e2828d0b79))) (q (q (w 0x534036c15f00d7 0x1ce00081d70b2e 0x25e00081d70a99 0x7e00f83470981) (w 0x9d400f83b700d5 0x25c2db800104f2 0x165c036807303ae 0x16f2035c00103ae)) (q (w 0x75c000806b0762 0x4f438284e68003 0x1ae1db83b5065e 0x16c427883030381) (w 0x6a40dd85af07c2 0x4027840107f6 0x10041fd846c80db 0x7840e685b100e7)))))))) (q (q (q (q (q (q (q (w 0x13c2d1854f00da 0xed41c183b706a6 0xa0c296406d84f2 0xa0c2ab40978c0a) (w 0x73c03940ad8a26 0x13c04b80ad016b 0x1d041bc814a8183 0x19941a140c380c6)) (q (w 0xfd4316825d09ee 0xc8407a810309b6 0xfec15981490c32 0x73c000840107fe) (w 0xed41c186350aba 0x17dc13c83b706a6 0xe0c03680c30182 0x2d2036c279076a))) (q (q (w 0x6d438240b5809e 0x9e41b940c18372 0x4c604c875281fb 0x56c1a284b5063d) (w 0x120c24686650022 0xfec1898777094a 0x1d2a0b4c40107fe 0xa4a0e0c7410522)) (q (w 0xed40f683e906c2 0x5e40d142118de6 0x1c1412ec1e10457 0x130c37942618182) (w 0x52c07781390276 0x9a60a681030dee 0x26423382b90b09 0x13b406884b3011e)))) (q (q (q (w 0xfec0a681030202 0xa460368001009e 0x100405d82fb0471 0x123424c82c50b42) (w 0xc640ff8209094a 0x14542d1854f09f2 0x16942cf80d1011e 0x10041fd82910ada)) (q (w 0x434f806d009e 0x2d41c1821083ff 0x60430285f70aae 0x40c060870503c2) (w 0x17ec0a686f704d2 0x434f81ff0b3a 0x7cc0fb8292816b 0x406482610566))) (q (q (w 0x1b34042873683ef 0x7da042c0350346 0x40a586f704d2 0xf842d741f7816a) (w 0x7841a981a90376 0x4a409c81370766 0x4a6000804f07f6 0x7fe1c1830d0b61)) (q (w 0x1243d083370b5d 0x31c1e380870112 0x16c418185a7018a 0x95c177813f039a) (w 0x7b41a9829303ea 0x40ff83b3076a 0x14c42cd85a50ada 0x12a433684b1086a))))) (q (q (q (q (w 0xc64252848309a6 0x168c20083fb009e 0x1b428a859f0b3a 0x139c0da825c827f) (w 0x4fc0ff83b3022e 0x2cc03680010802 0x7d6064854f0b46 0x139a094c03f0251)) (q (w 0x694104c1b9036a 0x2cc00081f5027e 0x19b409480c90a9e 0xfec02783190952) (w 0x4a62d1840100da 0x12a4336875707c1 0x2040bc816c827f 0x4a401a81a303c2))) (q (q (w 0x2d40fb80010192 0xc640ff813e816b 0xfec0d481bb0b5e 0x1b4000804f0802) (w 0x11dc2d341298a9e 0x100402781cd0b62 0x11dc2d8413f8b5e 0x12a433683db0b5e)) (q (w 0x1b41fd804f0632 0x7d62d785a30802 0x4220fbc40103fd 0x5e4256816d000a) (w 0x7d41b183690226 0x7840fb83b306a6 0x1b42a785a30252 0x10c0e0406d8002)))) (q (q (q (w 0x98409880a3075a 0x40c13486f70296 0x754078814d0202 0xeca089c1db04d2) (w 0x7820b6c32f0662 0x9a40b680c10226 0x1b600080b500da 0x6d40f080cd0455)) (q (w 0xf5a05ac06d0002 0x334149808506c2 0x40c1b681bb0196 0x4f40a483b303da) (w 0x18c000806b026e 0x1c14036805900be 0x9c2035c16d016a 0x81c32741138972))) (q (q (w 0xe3c08941c18c0a 0x1c1403581e10376 0x1ae0b68001016a 0x3ec05ac0cd0349) (w 0x1b4000806b0372 0x1b409480b480d7 0x153a089c06b0002 0x4fe09481e1027e)) (q (w 0x39c09e86a70211 0x334115813f03aa 0x4a408981e1002e 0x1b4000806b0b46) (w 0x10041fd827e80d7 0x426081826280db 0x44e08480b50299 0x44a094c20709f1)))))) (q (q (q (q (q (w 0x130c37b813b0cbe 0x35c0dd83d90ade 0x81209ec00100d6 0x33408983d70302) (w 0x35c0dd84c30196 0x32e000806b027a 0x1684010c2fb0041 0x153c2d185ad0b3e)) (q (w 0x1adc01f86cc8227 0x68c0d280810202 0x124c0ad4081806a 0x1ada09ec3ff040e) (w 0xffc371413f807e 0xd7c1b741d58802 0x49406041ed869a 0x6940dc81ed065a))) (q (q (w 0x52400080cb00d6 0x5404c80dc83eb 0x5340a4803b03ea 0x19431541f58002) (w 0x18ec31b86430a46 0x6a424f80c10a7e 0x32c03580010802 0x53400080b503ea)) (q (w 0x28c0948610816b 0xa0c000804f0192 0x4a6098800c8183 0x7d632783550cb5) (w 0x7de1ff83fb092d 0x20430482dd0c31 0x26424a86310d96 0x10c1a180db097a)))) (q (q (q (w 0x46c3a0814b03fa 0x148414285f70d7e 0x13c1ff86670c5a 0x40c08080f50196) (w 0x7fe13c8001016a 0x1acc18a82fb0a3d 0x46c0fe8343097a 0x14ac28d851306aa)) (q (w 0x7fc3448281051a 0x13c20083ff07f6 0x40c07a80cb00d6 0x7fe13c8001016a) (w 0x184431080210ca1 0x11e404c86cb0102 0x18c3a0814b0086 0x159431785270e6a))) (q (q (w 0x404035827903fe 0x104a0ffc001016a 0xbec36d827d046e 0x2cc04086110c42) (w 0x2641fd80630d96 0x184410381688423 0x1b6c14d82370776 0x13c05d875d05f6)) (q (w 0x17b42c5810101ea 0x5a600081030c92 0x84414a85ff0c42 0x2d4081810100de) (w 0x1ac31785650002 0xeec308421183fe 0x5a414d8237054e 0x188405d875d0db6))))) (q (q (q (q (w 0x40402782950bfe 0x8820b4c62f0002 0xfc13b86610d3e 0x5a40a582218086) (w 0x1594108847900b2 0x2d4081810100d6 0x1c4a108c1ff0002 0x264068808106fe)) (q (w 0x18c0a5822101b6 0x405a81010206 0x26400480848443 0xb0c14f8472810b) (w 0x125421e86310022 0x12f40e480ab0912 0x81c0fb834303aa 0x18b429e85f70c12))) (q (q (w 0x199c2c185e90c52 0x10041ff83fb0c66 0x1bba008c06f009e 0xb0c37680ab87fe) (w 0xc642528665091a 0x169a0e4c40107f6 0x13c20081cf0792 0x192c010861e83ef)) (q (w 0x180401085f48457 0x13c0e4822b040e 0x195c0ad86248393 0x12340e4864d0c06) (w 0x2140088319094a 0x40c10882210202 0x32c05a80f50002 0x7fc20083fb009e)))) (q (q (q (w 0x9ac11d838a82b7 0x36420d8055099a 0xe9c0d7812f0546 0x80410583410756) (w 0x19ec1aa80ab0cee 0x17cc30a851d0892 0x179430585390c1e 0x107c336815b0afa)) (q (w 0x12ac25484830cca 0x2140088319094a 0x10041ff83fb00de 0x40407a80cb009e) (w 0x7fc00080b50206 0x15a008c2210422 0xf2c20b8473049e 0xcac3568613004e))) (q (q (w 0x28c15f873680ab 0x15202bc1030202 0x15c2f982010416 0x111c22a81570366) (w 0x5cc071841b086e 0xf840fe812f021e 0xcfc06983ab074e 0x199420f866d0156)) (q (w 0x12a419584350906 0xa2c25884a50956 0x10041ff83fb0632 0x40407a81d7009e) (w 0x15a02ac3550002 0x182405187370ed6 0x1a7a06cc1030202 0x183c02c80a30102))))))) (q (q (q (w 0x2d4081810108ce 0x1a1431240818002 0x14ac05187370536 0x36404080550c2a) (w 0x2d408181010196 0x88410881ff0002 0x8431240558022 0xb12010c6330cae)) (q (w 0xee401384170122 0x14dc300857b01c6 0xcac097810f02e6 0xcfc0698207041a) (w 0xd041d583a707c2 0xfec1aa80ab0cf6 0x1994246840107fe 0x19b4255841f094a))) (w 0xfec18c822b0952 0x40407a804f0802 0x40c0010206 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214329403),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(8,6494042124698884988957),(9,11677712446),(13,806241102067851402),(15,128106460790951),(16,9150125540348206211101),(18,16617053857904990317674203731435069449),(20,2535600816706752643054070257090622),(25,12618009843415447429145),(26,14429921343),(28,819751349247926335),(29,96768768655499),(30,119309226336310),(36,16616688715103144019930474951534026758),(39,5973205051),(42,6494042091163780341789),(43,64987363754658029754441874),(50,299615645461932319828600889361),(51,1269895),(53,132502962823227),(54,37783211944479808920453149),(56,106390195001530327535157265),(57,37782916796574629567627293),(58,316941969976585272188461465626),(60,95),(61,819754099772031039),(64,2297214980856094783930500575583199406605164573),(66,69521167655635011071164479),(70,2332724719933924086383570313297926),(75,113258019954769),(78,279807698323468965197577060369),(82,316950433269060380278733127740),(85,108203325476538536287526950),(86,113256207884316),(90,792729752825225275),(96,4868152196621988501971759696142353),(97,1067467474789073071),(101,136901009334331),(105,1612349146718330915),(107,1966254),(109,91819019944070),(110,94018043199622),(111,98416089710726),(112,124804368777350),(113,14905419600110310195234),(114,99515601338502),(118,7933036814229268979851),(121,118761685573767),(126,1085464278964944977),(130,6241869882),(131,69823804979453883109982342),(132,75264635363083714307678375),(133,1035927981128999046),(137,117659421630523),(138,2535600816706162203105429503025169),(141,114363102445743),(142,1121523863249158325),(144,163830185680906),(145,1117010918846414994),(148,8412544060559849750675),(152,101167352160403),(154,794717),(157,103915594293390),(158,2332734627081311016713830569336870),(159,792729752087707787),(161,8121131024),(163,36574286124867380446748728),(180,4868288389069252803528387090407453),(182,16175112368),(184,8006449938423016546366),(186,1040432681274695830),(191,316949224343182218854402818104),(198,8486335539904828006570),(205,75264524669134864467296432),(224,1035941172315086919),(234,257522661258232982507863982102),(236,213859239936054),(241,297137346941367964621597106216),(242,30226244894692669982834698),(245,174243681585005869207664093169994271572002),(246,9150666051479267508390),(250,1117019159747502185),(251,37783396492990287110955037),(252,9150634525731381903510),(255,792729747120971835),(258,16443449524),(260,101717107916972),(261,100949106390483070995275783),(263,9187564043225576104141),(264,792729749201346619),(265,127006881964198),(267,136905372664009),(270,69823804974949734867583110),(272,932341891633504315),(274,34760011924706101771681818),(276,130567825837508035028238344),(279,576949579437753854169768378502),(281,70428415436174596618125454),(286,932341339932147846),(287,1486230763086635018),(288,316944085707459059534216241169),(292,936862535503929483),(297,316949224121852815167011143736),(305,9187577558973266985127),(306,13614273640482575417424),(307,1085481323207401670),(317,15532735037343984844888),(318,4198949065106680199868584605442074),(324,227808473537925018619830550550),(330,16107839694),(331,117112015798472),(341,2596433184796368979650289248952342),(343,963883576465236046),(345,132505111232683),(347,126034796753829742013726740),(349,136903627759817),(351,968389931650171026),(356,127557711626329),(357,29319845722928921511976982),(365,15200693644017212915800),(366,12618090910408166268998),(369,16643727447),(386,221),(387,3023201),(389,1585329197751697487),(390,37782916796577929243353117),(391,309521584070576447955929595929),(397,299615645461932318731236999185),(400,93),(401,1884387),(420,8855477606205949075598),(428,114363102224526),(430,2535600816102142132265419658395682),(437,1080992019110232232),(442,106692426456441132325404720),(452,13872496542762679066649),(460,2596428236965589709277856065257489),(462,12618090910408166268950),(464,118211594018951),(470,788210208669253766),(477,532377693172998648643257163910),(481,12802319643320634392602),(488,129757808771242),(489,36574286196931022201487422),(495,75264487744119317680521383),(497,9187564045974489211056),(508,2711851),(513,1945625415150977086),(522,14315123789751604543522),(523,14942159955973048975366),(524,136904768684201),(527,3481969),(528,2842939),(529,3547451),(530,1860057022230937662),(531,3481873),(533,517286693199637728055689100903967705489437),(535,3547417),(536,3416349),(537,3514653),(538,3547421),(540,14647165183078376472610),(541,222105577144374),(543,828762948830937234),(545,30225064149931420949954570),(546,13577312604388730871887),(549,316950432973853928304224698428),(550,153522700935644899692954042390),(551,3449143),(553,3547447),(555,3383611),(556,3416379),(560,14020088512500852293692),(561,69521204589671502350762184),(562,95665095712849),(563,1035908187906162790),(565,911176461910068568802512871472),(567,2031745),(568,277331515718236839119298248748),(570,810742502202163314),(572,1080944184179867760),(573,80273610948636),(574,64685206127272410331078795),(575,1121523865128206516),(576,1026919683100868776),(577,3383631),(578,132502896615566),(579,3481935),(581,4612181467718820233278),(582,3383639),(583,132506990272617),(584,136901480038566),(586,3514711),(588,3383643),(589,3416411),(590,828762947153215635),(592,3514715),(598,101167352152230),(599,1044962122311327951),(603,8523422700980246069390),(605,3481959),(607,114852675792881974466011165),(608,1049465169229701254),(609,136901815623856),(610,132504775680142),(611,114912791191752),(612,118761685827719),(613,104575551798932480008347677),(615,94905288935628472513347613),(616,38689205305894383349112858),(620,111225898279992691517685777),(621,316950432973840415854866948125),(623,3383667),(629,932356186829086859),(633,309521584070634995852476137528),(634,2535581007851665260734022372622370),(637,136904768684215),(638,8486322025257252274310),(641,8560329705972183711912),(642,36574286124867379909812249),(643,1715941834155081790),(644,8486322025255373201542),(645,1909596618132013118),(646,1927611016641495102),(647,1103483076057931942),(695,15369437304),(697,98416425255046),(699,80273610948666),(703,963869287847886934),(704,93695994050526330485137446),(706,80273610948704),(708,1121515068766748853),(710,125908511481958),(711,940873120095320660024565923891),(713,114363101986955),(714,98967590600828),(723,37783211944483109133058077),(766,16644751449),(814,126457662546031),(816,113813011112078),(817,8486470663288824971407),(818,3383655),(819,1117019159009239136),(820,136354877718617),(822,3449209),(823,2596448044913134032524009166798896),(824,136354006204625),(826,127008760782983),(828,316949224343182218854134317112),(829,13872496542763753201752),(830,316945898985363894700081561626),(831,316949224343240765649289986104),(832,38689684948265196768067646),(833,38689684948265196499632190),(834,614054531429511088533861261329),(835,2892091),(836,1080990361252012113),(841,8412692695292820635790),(842,101167352037514),(843,131948912320605),(844,12987016787982040104977),(845,113811266068646),(846,1121528813870399654),(847,118209782169742),(848,1035947225669755014),(849,132506722082992),(850,118211527385238),(851,1121528814205984944),(852,111612175630478),(853,3121505),(855,100065155334198),(857,3514721),(860,80273610948732),(861,85837127803408787347546131),(863,9597354062),(866,792729753295634571),(867,2892119),(868,3416445),(869,113811198787734),(871,113811266068650),(872,132503769120943),(873,106390195055573523063570461),(875,2892111),(877,29319808793404828972982298),(878,1026919682966675591),(879,11879284848),(882,316945898985499019732876509210),(883,1044962120432017583),(884,1040432130981970062),(886,126450683011155),(887,108203325476542386792874022),(888,8412526043962652614802),(889,74962293209726508034556072),(891,100617059377294),(892,16711983288),(893,132505715417264),(894,1080983221473689742),(896,16107872465),(898,8412526042313250930856),(900,3122240455364105195389349438561857214248787978),(903,11745411211),(904,284744949599716521441556217878),(905,8486466158039661658246),(907,1085468677347049641),(908,16174743721),(912,3121467),(913,2596457950851484377201856932700189),(914,13651108582383788974135),(916,94904919870141509616984090),(917,103366375375017),(918,2596457950851484377201857268244509),(921,113810661916807),(922,1080977166776803345),(923,8486470663288824971398),(926,1040449725315760270),(928,114363102478511),(930,824254950485901447),(933,113813011087535),(934,117653516017691),(935,977398780709625990),(938,38689684948265196768133182),(940,37782990583552574948458558),(941,2028466290842674116885172300431366),(943,1121528813870252208),(944,38689205292383034577305622),(945,2028466291749516060052333485178886),(946,1040449725517127830),(947,23576857725373137717116934),(948,114363102093451),(950,38689205310399632647012378),(952,130870832069163690460856349),(953,1873567821113049150),(954,316950433047640904598794256413),(955,316941969902780279295553617942),(956,316950433269060387975448985662),(957,8486475169637500305608),(959,118761685434451),(965,136345952133148),(968,136345952141401),(972,1040450275608510671),(974,13208620918393929523298),(976,136905573990583),(978,1121521666105204940),(981,1783487032405360684),(987,1121521666038046921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253473,get4 s2253473 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253473 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc318813d0c31 0x8404086670c5a 0x40c07a804f00aa 0x7fc00080b50196) (w 0x4600882210422 0x81c2ac808500ad 0x129433280ab03fa 0x158c2ab855d0632)) (q (w 0x84411080110ad2 0x13c20083fb03fe 0x40c08080f50196 0x1ac06b8001016a) (w 0x861cd80d68023 0x1b242d784610b59 0xc541e384a707ce 0xfec0e783030b4e))) (q (q (w 0x8241a9804f0802 0x842d581610002 0x1b7c2a780110b46 0x1b7a010c0110042) (w 0xfec23540558606 0x84008815107fe 0xfec2d5846504ca 0x152010c04f0802)) (q (w 0xd1c1f340558736 0x28c16b85af034a 0xa6c2d6811303ee 0xfec2d080bb0eda) (w 0x169c1e3800100aa 0x168c01081cf0802 0x15602780110a9e 0x1b7a02bc36307cd)))) (q (q (q (w 0x168c010839b00aa 0x8600881df0022 0x28c1dc879d0349 0x168408980bb0eda) (w 0x842d4800107fe 0xc5425286650a9e 0x168c1fd8401009e 0x16bc1f383530b5a)) (q (w 0x1b41e385ad03ee 0x13c2d881cf0606 0x584104854f0b46 0x8606b80110002) (w 0x15634a810101b5 0x2ec035c2fb00e9 0x26404f83ac80eb 0x144c03a851e8103))) (q (q (w 0x8dc027840107f6 0xa34140851b0e82 0x15203ac2790042 0x18ac0ef80918252) (w 0x44000815902ba 0x199a055c0750042 0x3d411681d509f6 0x182423e822f0c5a)) (q (w 0x1a7c374814f011e 0x1da40fe80430d96 0xa142fb811b0e82 0x2ac00180590a42) (w 0x9e40108001009e 0xa142fb407580ea 0x6d40cf40ab8a42 0xf9c0bd81a2816b))))) (q (q (q (q (w 0x3660e784608197 0x13d2087c27b09ad 0xd5432b411386ae 0x341d641298c96) (w 0x57436e800b025f 0x43c1d5413d82b2 0x54402783ff07f6 0x119a087c0750022)) (q (w 0x56436e800b001a 0xfec337415782ba 0x440a8804f07fe 0x6d40ab415b80ea) (w 0x6d400641578c6e 0x2c006800e82e7 0x6d40dd8643000e 0xd4208cc11902b2))) (q (q (w 0x464000419f843a 0x127208cc0210022 0x91438941af8132 0x6bc36541b38006) (w 0x20603180550102 0x2420e4c00500a9 0x1be404841d58c86 0x56408c800103aa)) (q (w 0x246008802102ba 0x13ec1f382bd05dd 0xe7430441d58146 0xc640ebc6310c32) (w 0x135426e848d0d66 0xfec0ea83530756 0x544027840107fe 0x44051808f00ea)))) (q (q (q (w 0x17d20eac0010232 0x8341c285790ec6 0xb1c37681c1040e 0x181a0e0c401058a) (w 0x7042ac874d0db6 0x50402286fd046e 0x8b40bd86e70342 0xc9c1a984fb07ce)) (q (w 0x123420f83ab0752 0xfec18c84a50956 0x544027840107fe 0x23c02c802700ea) (w 0x88c000839b0146 0x2c0ea81ef00a2 0x4640ae80910df2 0x324008802102b2))) (q (q (w 0xa941908288808b 0x18642ae86090176 0x23c02780450c62 0x78a022c0010146) (w 0x1c241d586030222 0x92c217841f04fa 0x1b6c25884ab03fa 0x1d8404e80bb05f6)) (q (w 0x18cc2b4829d0d32 0x18942a386150d0a 0x16442f786410a56 0xfec04780a3008a) (w 0x4027840107fe 0x84008807502a2 0x19c2022c091004e 0x8dc1dd82d30e02)))))) (q (q (q (q (q (w 0xa9405d86db0c2a 0xe6c34285690536 0x14ac0d2800300ea 0x24432b86330c4a) (w 0x46400080450042 0x4240bd800a80a3 0x6940d180510df2 0x5640ae8091008a)) (q (w 0x8400880010232 0xf2431a40458736 0xf643188667021e 0xe0c1e84051808a) (w 0xc64255841f0752 0x504068804100a2 0xfec0da8175034a 0x4027840107fe))) (q (q (w 0x16403a801102a2 0x10fc00040518042 0x440ef80510012 0xd34196848080a3) (w 0xd540ab8103034e 0x40d4815b06a6 0x840ae8159008a 0x6bc06840918022)) (q (w 0x2440d28055028a 0x24600880210002 0x2440da813100a9 0x146010800100a2) (w 0xee429486990c61 0x199407a83ff0682 0x123416284dd0d66 0x1004028808f09aa)))) (q (q (q (w 0x246022810f009e 0x24429286990c59 0x1acc00080210206 0x246027840109ba) (w 0x149404ec6990ccd 0x1374359809106aa 0x1141ec804f0802 0x24600080210206)) (q (w 0x17ac1ae829d0c3d 0xf640fa83550b0e 0x129404e410f82de 0x4f408782c5091a) (w 0xea41aa85250c6e 0xffc1fd80910756 0x1d40a8804f0802 0x514047804507b2))) (q (q (w 0x401080110206 0x1a64304409180a2 0xd541d584dd0d66 0x40c048851d0c1e) (w 0x13c20083ff07f6 0x28c022807502a2 0x44010800100a2 0x184c1e4861680eb)) (q (w 0x26438780548123 0x56c0d4802100a2 0x27603a8001008a 0x27c23380750e1d) (w 0x401080510132 0x276022809d06aa 0x2740f6870f01c1 0x26404f815d00ea))))) (q (q (q (q (w 0xe6c02283d900a2 0x11601080110002 0x1c3a028c70105dd 0x6d436e40758206) (w 0x57c31d847900aa 0x1540b9869480ab 0x5640ae863b00ea 0x44000810302be)) (q (w 0x1aa02ac0450042 0x68a035c40107f6 0x6d40404075806a 0x57c31d8063027a) (w 0x40088021008a 0xa640848122813b 0x1c4c051807502f6 0x1043b48661029e))) (q (q (w 0x2740018009007e 0x18c09e81b500aa 0x84022815f0c76 0x1aa020c0010022) (w 0x159411b86210176 0x34404f87130c5e 0x13c03180410d3e 0x57c02a80450002)) (q (w 0x18ba020c0110042 0x192429380d10182 0x57c02085ff00aa 0x1ae02280110042) (w 0x2d203ac02100b2 0x26404ec00d02d6 0x1ac02f814508f2 0x5740ac800100ea)))) (q (q (q (w 0x44010815f0c76 0x27423c406b808a 0x56402f8145019e 0x17e0af863b02ba) (w 0x18bc10382fb0449 0x184431085650ca2 0x19240278479010a 0x2cc02085ff00aa)) (q (w 0x84022815f00d6 0x6d40e480010022 0x18ec000805f027a 0x114008802102be) (w 0xa0c0b4400180d6 0x1042ff85270c5e 0x159402c803f029e 0x840af806b0002))) (q (q (w 0x1caa000c0450022 0xa941df401182c6 0xba418181468043 0x18fc1e486468083) (w 0xf2423a40458c86 0x2c006800f0d72 0x382007c045000e 0xcb4003800b001a)) (q (w 0x15608181ec809f 0x194202fc00d01b5 0x188a035c6550792 0xf7203ac56705fa) (w 0x224024408586aa 0x12606380c5010e 0x1182043c1030341 0x118204cc4050a0e))))))) (q (q (q (q (q (q (w 0xfaa04ec3150d56 0xd9404fc3e7040a 0x28c0ba40b5837e 0x33e0b381928183) (w 0x386006800701b9 0x4c084c0010b31 0x340038584821f 0x42c041118016)) (q (w 0x44631581108233 0x2c006800708cd 0x101c28541238c6e 0x433e41418002) (w 0xccc19783e482af 0x58e1e182f682b7 0x1eaa0b4c2f9062d 0x3d4226416b8872))) (q (q (w 0x40a5814d023e 0xa34181868082df 0x15620b9c0790c12 0x59c0008423099e) (w 0x101c14681688327 0x64c258860902d3 0x57c30883fd0c0e 0x17442dc86130a3a)) (q (w 0x5ce20381728327 0x184428e80010ab2 0x64e0c985d102be 0xc5c25887710c0d) (w 0xff41fb80010506 0x2a408c41a78606 0x2cc219844f018a 0x70c068845f08b6)))) (q (q (q (w 0x5bc08f80f5011e 0x17cc031814b029a 0x14e418181cf034e 0x4304851d0ab2) (w 0x17442dc861302ce 0x30c1da40a98326 0x9e414186110be6 0x1024181868102e6)) (q (w 0x1e4304851d0ab2 0x64c05485d10002 0x5e40bb86d08153 0x31600084248187) (w 0x1ca20b7c3930c1d 0x102c04241778002 0x167c0548616810b 0x68401d801a8153))) (q (q (w 0xf7a00dc10302ea 0x68201dc26302f6 0x12b20bcc17902fa 0x66c1d940fb81f6) (w 0x66e17c83f28327 0x1cd428d82810a4d 0x6be203862e834f 0xc6417c82830be9)) (q (w 0xbe405241c1862a 0x38600580e0814b 0x72618583070889 0x75614083750615) (w 0x78e29682f90a3d 0x7be2fa80bb0aad 0xfaa07fc0ff0959 0x45c25641f786c6))))) (q (q (q (q (w 0x7fe0b38156822f 0x81617b808d05e9 0x2c003800d08f1 0x59c15283c4801b) (w 0x103c20486548413 0x3631d800c841b 0x84629b82e90c05 0x144210ec2e90bc1)) (q (w 0x844141852b05d2 0x196a110c315062e 0x14d2111c54905d2 0xc0c2b4421d843a) (w 0x155c1818604844b 0xc5417c80968457 0xbe4111422d8632 0xb8430b422f8442))) (q (q (w 0x89432d42398a92 0x8b6117822c844b 0x12b2117c2e10a81 0xf54177417982f2) (w 0x95e2b784808477 0x17ac32582f903d5 0x97630f864f0b0e 0x78c31387910381)) (q (w 0x14a20e0c221045a 0xeda110c6010506 0x2441e9422d868e 0x17f4048c6110c1e) (w 0x3a407f42618c2a 0x98e1e483f081ff 0x1a2429381430cf5 0x86416a42658a56)))) (q (q (q (w 0x2c003805e84d3 0x1774032851880bf 0x174a032c5e10bb6 0xb343a74105820a) (w 0xf7c2564271803a 0xa3434b427b8df2 0x13a43aa868304ca 0x5cc30b4265884a)) (q (w 0xb7c28e86110ab2 0x169a0b9c3d904ca 0x158c30783c905be 0x1c5a132c64f0c96) (w 0xc0c056427d81ce 0x1d543418097812e 0x144c1468564815b 0x14d417085d084ff))) (q (q (w 0x14bc1708558850b 0xa2e1e483d28513 0x102032c0650a69 0x177c2f085530792) (w 0xa4600085350bc6 0x15a432b842b0c49 0x71214ec5e10cb6 0x40e341c58002)) (q (w 0x72e00081ca838f 0x10ea0e1c0010385 0x40ec429f8002 0xa8e00084ce83b3) (w 0x2d2065c1b70195 0xc240b440b581d2 0xa9e0b686f282d3 0x11c20f9c1f30f6d)))))) (q (q (q (q (q (w 0x40b142b98652 0x5ae194816a82c7 0xa20eac39503a9 0x103433c402987fe) (w 0xb1620783988587 0xaaa052c4090149 0x421542ab8612 0xbc637c83de859b)) (q (w 0x64a01dc6f90075 0x4067419382da 0x66e204819a819f 0x7520f9c23103e5) (w 0xc2405241d5881e 0x8161888204814b 0xc52135c28304d5 0xa5a17fc319012e))) (q (q (w 0x6415f41f183e2 0x2ec26840198742 0xafe1aa82c4852f 0x7e407481b9022d) (w 0x7e61668618822f 0x7d2180c0bb0ad5 0x187a183c25309e6 0x35a184c5630176)) (q (w 0xc2e0dc80e901f6 0xc6c32783c90c95 0x51e0a3814300d6 0xf840fa83c90251) (w 0xa3425482c30cda 0x51c0f186970d32 0x146415f85d4828f 0x41ff85dd0bb6)))) (q (q (q (w 0xe541c9825c83eb 0x159406c85dc84bb 0x1b2412e86510caa 0xc840b98315094e) (w 0x98613085fd04bb 0x18c4317828b0c59 0x17f40fa82610c6a 0x24612e809083eb)) (q (w 0x24416f816f0c21 0x1cb42ae409182e6 0x182431886190baa 0x7d2048c0910c6a) (w 0x17fa0b7c1e102a2 0x5ce32e8649072e 0xe4c14682e30d05 0x194c326852b0002))) (q (q (w 0x7d62f086330c2a 0x51c2ea416f82de 0x13ca0a3c1a90002 0x18c4317862d0726) (w 0x6a40a382610c6a 0x18920a3c16f0bfa 0x193400083930916 0x1784319865b0ca6)) (q (w 0x5d20a3c5fd028e 0x1ba40a481df019a 0x51c08181ed06fa 0x4a20a3c30b01ae) (w 0x1b2094c253060e 0x17542a982df0792 0x42e885e30bbe 0x2460fa8091039a))))) (q (q (q (q (w 0x2440b7c10302f1 0x2460a381db01ae 0xf2420a81b10081 0x16b42d2856d0b46) (w 0x1c12020c1d103a6 0x6d4153816d071e 0x4408786d102be 0x9bc0cf41478122)) (q (w 0xdf433a83b506a2 0x5340b687050272 0x40c0af81b50292 0x440a3810f0da2) (w 0x1cc2a940118122 0x1ce00085e30baa 0x155c11586c9097d 0xbfc1cb84a70b9e))) (q (q (w 0xe5c2fb414784ca 0xe5c302419f8c5a 0x67c13281470363 0x18d41318630828f) (w 0x51c21280ad09ee 0x43c1bb814b00c6 0x89422540ad8706 0xe0c05686330cb6)) (q (w 0x734153838300e6 0x76c38c85fd03ba 0x43c0b780910022 0x6ca008c01103b6) (w 0x1942ea407380ba 0xf741aa812280cb 0xc32006c00d001e 0x176c2b1862d0d12)))) (q (q (q (w 0x1960d48064801f 0x18d2048c78b0ab9 0xdd40b440ad8446 0x51e0a88519051a) (w 0x73404c821d00d9 0xc0c2e9814703c2 0xd541c985df0792 0x176c2ee85530baa)) (q (w 0x50c052851e80db 0x413f828d039e 0x18c40fc855c814b 0x50c05283168287) (w 0x129420184230642 0x1dcc24d842509ee 0xe02052c06d0002 0xbdc08f8383046e))) (q (q (w 0x108c24c81c7001e 0xbf41f9850109ee 0x187c18483c9039e 0x2941c9864b0ac6) (w 0x18ba007c06d0646 0x2662b280990606 0x48412683f9047d 0x71c17b802d0256)) (q (w 0x10d42118499018e 0x2ec1f9850109ee 0x2641cb862105fa 0x1ac3248565039e) (w 0x1b4000800f0ca2 0x18d41908070801f 0xe4c21284a50a5a 0x178c00086550c9e)))))))) (q (q (q (q (q (q (q (w 0x196032800f801e 0x192c2b187230c3d 0xb5414d81fd0dde 0x52407a819d05a6) (w 0x13a4006810f024a 0x4a421284bb05b2 0x4403280010282 0x77c0dc81b50352)) (q (w 0x73c04c400d801e 0x19442ee85650002 0xc3c316400d801a 0x150430f81cf05fa) (w 0x6a432585db0ac6 0xbf4187862e80cb 0x15942a18621039e 0x1941c986510bba))) (q (q (w 0x3600781a9001a 0xe4c00080ad060d 0x195432785e30cb2 0x3600781a9001a) (w 0xa72007c0e901f5 0x109427b84030846 0x19341c987730936 0x342f080010ca6)) (q (w 0x1960dc80fe801b 0xdf40a481df0181 0x44087810300aa 0x6a006c00d00ca) (w 0x169a02ac1b902ba 0x7641e482e90082 0x153c2d685a30a62 0x16bc2d881850026)))) (q (q (q (w 0x19617e80d88083 0x1ae07481b904f9 0xa4c03183770295 0x45c1db86a30d4a) (w 0x193a036c15f0146 0x1b415340718362 0x34020815f00d6 0x6e400740118022)) (q (w 0x6d4092870480d7 0x40c0a480550036 0x1040af816d0022 0xe4c2ed400d801a) (w 0xe4c31640118bba 0xad40f240418c5e 0x92202ac2f705ea 0xa0c28c406d8086))) (q (q (w 0x176c1cb85ce8133 0x660028018814b 0x2b609e86c50015 0x13202dc05b0b25) (w 0x2240124037806e 0x1322012c0af0162 0xc04313404d8436 0x17d41cb861e8113)) (q (w 0x2c603c80c4815f 0x1d52060c0790d01 0x31603c86190f22 0x43a06cc0790ea9) (w 0x102430240fb80f2 0x1e400940ff8bee 0x8340d786348027 0x45e03c8424821f))))) (q (q (q (q (w 0xa8a094c0790dc9 0x5fa032c0650e42 0x1e418c414180f2 0x51e03c83148287) (w 0xbda0b7c0790d31 0x1e417a417f80f2 0x6be03c82f2833b 0xc4a0d8c079062d)) (q (w 0x1e416341b380f2 0x6e603c826c836b 0x100a0ecc0790cfd 0x1e43b941db80f2) (w 0x7d603c850c83db 0x136a0fcc0790599 0x1e4105420d80f2 0x89603c830c8417))) (q (q (w 0x902115c0790b4d 0x1e4341424180f2 0x93603c84ca8493 0xb12129c0790ef1) (w 0x1e40ab425d80f2 0x58e03c816282af 0x9aa0ffc07903fd 0x1e4369426180f2)) (q (w 0x70603c81c084c7 0x32132c0790ee9 0x1e404e400d80f2 0x15603c8054813b) (w 0x196203cc0150e89 0xda420c426b8812 0x9be0de858884db 0xda40df847f04d9)))) (q (q (q (w 0x2ec0b1427d81d2 0x158c0e785da82c7 0x52c00b810a8517 0xa76210824c802f) (w 0xa9e0df81bd0e09 0x6e200cc0150031 0x143c1f442b583fa 0x143c02b42bf836e)) (q (w 0xe3c35342c3836e 0xb1e27d800c858b 0x37a004c009027d 0x1b5c130405d80ba) (w 0x4ba06fc2830362 0x1e242800b000e 0x1772005c0170291 0x118c156401782ce))) (q (q (w 0x8fc1fc8120825f 0x4fe17c81468243 0xd3a08ec17d0239 0xa340d8417d856a) (w 0x98617d817e847f 0xb840a186c70739 0x102418180c0855b 0x98605d8260856b)) (q (w 0x12aa129c3c904a5 0x1a60348143084e 0x8ca166c77f0339 0xb8e0318769007e) (w 0x204171869f00e5 0x1ce0748063036e 0x9da0dbc06306b1 0xebc0a6801f06fe)))))) (q (q (q (q (q (w 0x46a0dbc063036e 0x6dc0a78233003e 0x3a4031836300e6 0x177c04a82ac8237) (w 0x6de2e985d50a6a 0xdaa118c2310531 0xf9c0748233846a 0x12dc30940e984f6)) (q (w 0x99617082648533 0x18ba156c2e10a21 0x5b2055c1a70156 0x10340a042e382be) (w 0xaf437d82ee8283 0x174a179c05703ee 0x2540da42f58002 0x1d9405482c905ef))) (q (q (w 0x77c0a784fd003e 0x18c0c28009007e 0x324000853503fa 0xfe17082f68013) (w 0x92c0d5811302d5 0xfbc0ca81d103a6 0xd0c1dc83bd0456 0x44e1ff83fb068a)) (q (w 0x1e940e982470049 0x3dc07c82910092 0x177c15081130312 0x17642eb85cd0aea) (w 0x178c16c85350aa6 0xbc03440258002 0x1d9c2ee83a5005a 0xee4123828f07de)))) (q (q (q (w 0xa441a283430f4a 0x940c58093031e 0xb4c16c85e30bbe 0x14642ec857507fe) (w 0x12c42298435085e 0x2a425386c90cca 0x61429a848d007e 0x67414d85530db6)) (q (w 0xfec0d884a50932 0x1bc00085d504f2 0x67414d8009017e 0xbd405980c900ce) (w 0x2a410c85db0932 0x6c4252848d007e 0x1d0413c83fb020a 0x6140fe85d50a6a))) (q (q (w 0xeb2004c0010e96 0x13f4365809b024e 0x2a410c80090436 0x6c4252848d007e) (w 0x408285d50a6a 0x7f4031818507f6 0x263a082790e96 0x15dc012c0670e65)) (q (w 0xb42016c001048a 0x3b410c829b0462 0x29c08581af0486 0x1b2c3998499075a) (w 0x1b6c0d880b3094a 0x18c1fd85d3020a 0x17541468553046e 0x61400085190bba))))) (q (q (q (q (w 0x18c354815f02ba 0x2cc36d85d2805f 0xfac2f040698002 0xd4c37e866d0712) (w 0x50c12e81fd0952 0x2a414283c70ec2 0x1f404d80770306 0x14d403486cb011e)) (q (w 0x154c14681df03ba 0xffc1fd802f0baa 0x4f40a88237030a 0x57c2ee80630bb2) (w 0x532017c0010a32 0xb6031802f005a 0x1774037c01f076d 0x1de13c828d04ea))) (q (q (w 0x2a41fd8001036d 0x1dc03486cb0136 0xb42ea85190aa6 0x2411b802f029a) (w 0x173c0c2800100c6 0x16ca004c1090002 0x1a4a004c0090002 0xb61f386a1057a)) (q (w 0xbe065817500e5 0x18c039802d058d 0x6ec04080030df2 0x1984028402d801a) (w 0x10c03682bf0586 0x28c01686e90206 0x1be404080ad005e 0xfec37b800d0376)))) (q (q (q (w 0x173c08480630012 0x5d401d40098002 0x340dd81a50346 0x17dc1328556805f) (w 0x181405185f30a6e 0xbc00481030cba 0x334374403b8bfe 0x8d41b5835106fa)) (q (w 0xafc0bd827107ce 0x6ec37c815d0de2 0x1a6006849100fa 0xec034817903c1) (w 0xee017800d0376 0xb2034c1370d9d 0x6ec081827b0146 0x144036402d801a))) (q (q (w 0x1bf400e821901ba 0x5402e4051829e 0xf9c074823500a2 0x12b403e82bf02f6) (w 0x340dd802d0922 0x9d200ac02f0076 0x4a016c27704a2 0x4a00ac009002a)) (q (w 0x43c00a402f8012 0xee237800c802b 0x5940a580cd0345 0x1460e381c5023e) (w 0x11c02582e700a9 0x13dc06382630336 0x115c21984a10d66 0x155c0f7805108be))))))) (q (q (q (q (q (q (w 0xbe42fc851b0a6e 0x18140dd85f70bea 0x3fc00684c3039a 0x5401785cf02be) (w 0x1460dd803a801b 0x6c36880730239 0x15601d815f00a2 0x5b402a80690e09)) (q (w 0x3c0af80510da2 0x54017800d00a2 0x3e2048262801b 0x4fa00ac40f047d) (w 0x354221402f8812 0x156202809c80a3 0x64a02ec40504a5 0x6b40a0406986c6))) (q (q (w 0x1ce05d855c80db 0x68203bc2a50499 0xf642b7825700be 0x1e203ec03b0376) (w 0x5d42b9801d0426 0xec0dd8103010e 0xafc11983e6803b 0x6ec13d806b02f6)) (q (w 0xec24880d7003a 0xbc409880da80d7 0x40401d801d0376 0x67200ec0d700d6) (w 0x82c20b82a9016e 0x177c2e984830932 0x154c2ba85cd0a32 0x6c4000829f094a)))) (q (q (q (w 0x96c0c281a70182 0x74013810f001a 0x126c0fc406b8642 0x2c40f684f708b2) (w 0x18c430c855d0002 0x43c03586350baa 0x1a2400082b480d7 0x158c327862d0bb6)) (q (w 0x3412d817300d6 0x8e415a828880d7 0x1c3c06b40798492 0x40c06b401d803a) (w 0xe0200ec06b003a 0xe3c09283b5098e 0x96c04f807d06ce 0x6c191827d001a))) (q (q (w 0x6ec07d801d02be 0x7c4159401b8076 0xd9c3d080a305de 0x30c08e81810346) (w 0x96c0a5813b01c2 0x1b441ec856f001a 0x6ec07d815f0e32 0x6a006c01d0076)) (q (w 0x3406681a30186 0xec00e81bb01f6 0x92404b80d8801b 0x760d681d88037) (w 0x193201dc1250015 0x1952035c603072e 0x1d432c407d839e 0x20600680a880eb))))) (q (q (q (q (w 0x1d7a032c16700c9 0x13aa043c6a704aa 0x843054093848a 0xcac192861b0c7a) (w 0x6cc1d1805c8043 0x45c16d8117094a 0x157419080910052 0x1762b483c90816)) (q (w 0x13e02f804f0d39 0x8642c6802d03f5 0x17e117862c805b 0xada048c0010bbd) (w 0x1d6c172808b079a 0x804102808d016e 0xb2a045c2830416 0xa9429a82e1012a))) (q (q (w 0x3400085b30bbe 0x141429a408d85f2 0xf2404c800d0b66 0x42ef80090bc2) (w 0x14c0a2817c8133 0x1b6c11b8258813b 0xf0201bc0b3006e 0x9c18e8709030e)) (q (w 0x28413880e50696 0xdc068808f0136 0xfac16c87a5013a 0x75403d838506a6) (w 0x5440ac85dd052a 0x7341c181e10da2 0x96c1ff83f307de 0x17342eb8035060a)))) (q (q (q (w 0x177c00685b30bb2 0x14d407d8099016a 0x137c24184b1085e 0x6c425386c9094a) (w 0x2400085190506 0x122013c3fb05f2 0x90410184170172 0xfb407184f50d76)) (q (w 0x13640e4815302aa 0x15c1f385dd06a6 0x9c1e383cf079a 0x12c42558435083e) (w 0x146429a82830362 0x175c01a800907f6 0x26400085df0b9a 0x23405485db05f2))) (q (q (w 0x42ba800d0002 0x9c0008552804f 0x28403380d0804f 0x13f40938576806b) (w 0x340008039006a 0x3440418736806f 0x26c002800904b6 0x6e40458534800b)) (q (w 0x129425384830932 0xffc1fd80df0362 0x42eb857505f2 0x177c2a980090506) (w 0xdc00280530a32 0x9c19a80fb0002 0xa1404a8776800b 0xa0c1fd80010a6a)))))) (q (q (q (q (q (w 0x81c00085b305f2 0x2401380050152 0x17540008519001a 0x33416b40058002) (w 0xde0d68656804f 0x53201cc0610069 0x9ac318405382be 0x19e05d862280c3)) (q (w 0x114c3538037032d 0x6c411284b10706 0xde03086590122 0xa62041c22d04e9) (w 0x9e401b808f012a 0x342e3863f0106 0x16b40af814d01ea 0x13040598732806f))) (q (q (w 0xe0c21183b3038e 0x73c0d882250962 0x9e403782748107 0x47c03a80370106) (w 0x52c0a686310a8a 0x19642ef800d02be 0x16b4031856700c2 0xc0c00a40378ca2)) (q (w 0x45c25285290c62 0x6c431840158122 0xe7c24c84a500df 0x1d405d820d02fe) (w 0x18c13982370c46 0x1842b380150b5a 0x12c09040158cb2 0x71c0bf812b0056)))) (q (q (q (w 0x10c422c849b018e 0x12e253806e8057 0x96c025802b0c45 0x9e4294807500ce) (w 0x159c0e78061002a 0x562ef80370cb2 0x6b4174848f07c1 0x77c02b402b8b5a)) (q (w 0x19b401586570d4e 0xe0c11081b10952 0xc0c1f983f5078e 0xad2015c5670c62) (w 0x151201bc3950502 0x194400685c70056 0x159c3008631006e 0x129c32586c90122))) (q (q (w 0x88415a81b1072e 0x5430086310606 0x177c0488567039e 0x9d200ac0610cb2) (w 0xae1db814d003e 0x55a025c21504cd 0x1522030c407039e 0x51a033c53d0812)) (q (w 0x75a037c16f03c6 0x165203ac53d012a 0x193a041c1110812 0x17a2045c62d0812) (w 0x18a2046c5f10812 0x1482047c6450812 0x172a048c52d0812 0x26600685bd0812))))) (q (q (q (q (w 0x2762ea84090bc5 0x27e2b584090ab9 0x28e31384090c31 0x29e0df81bd0105) (w 0x43a056c3fb0e21 0xfec00980b782be 0x1d7c0f982928173 0x1c62043c46f010e)) (q (w 0x1b3c043800b031a 0x4c00680b9021e 0x604041408787f6 0x29c0f083e904da) (w 0x4c087815f08de 0x2e6043813707f6 0x2e43688125014d 0x11bc1fd8013021e))) (q (q (w 0xf8c36840b9810e 0xfec00981370272 0x2fe05c808708de 0x1d6c01182010451) (w 0x3fc048820b0092 0x46c13c80bb0542 0x28c35d8163049a 0xe3404f8321076a)) (q (w 0x20c1a9808b01a6 0x9f40c9806900ce 0x2e416c83f70f4a 0x108c047808d02da) (w 0x10cc22e84bb090e 0x59c0e1845f0942 0x21c08f8099002a 0x29c0f0809d039a)))) (q (q (q (w 0x11bc1fd8013017e 0x3d434d80fe8047 0x22c0da80ad040e 0x2a403382f3012a) (w 0x70c22f84950046 0x7840e6809d02ce 0x3405f80a70132 0x47c23783fb0026)) (q (w 0x5405c82d9010e 0xfec00980b7021e 0x4a427b858e8047 0x126011811702ae) (w 0x7d2002c0050bc5 0x8c0a140678046 0x21e01181468107 0x6c2045c02307c1))) (q (q (w 0x8c1f9408d8046 0x2460118116811f 0x7e204cc02303b5 0x8c058409d8046) (w 0x28e01181ea813f 0xaaa053c0230181 0x8c0ff40ad8046 0x2de01182968163)) (q (w 0x12fa05cc0230381 0x8c06240bf8046 0x30e01181b68183 0x6a03cc02300f1) (w 0x8c00e401b8046 0x8e011806e803b 0x1a2037c063096d 0xa74151406982be))))))))) (q (q (q (q (q (q (q (w 0xc02c8508818b 0x8f402186ce8007 0xe22021c0630e7a 0xb7c31240598792) (w 0x4bc3bd40c98c32 0x346343808c8197 0x600080050ba5 0x1892002c0730c31)) (q (w 0x2da039c5690176 0x45429a40d3854a 0x154c2e785d50a32 0x177206ac5e10bc6) (w 0x178c2a985cf006e 0x35e04a80ce806f 0x148206cc2af0bed 0x21c03a40db855a))) (q (q (w 0xca03ac4950d66 0x3142b04033854a 0xbe4257857f054a 0xe5430e86370bf6) (w 0x4c171863b0726 0x1ec2ca832f065a 0x59c07580f101de 0x176400685c1002a)) (q (w 0x15bc0d6853e81bf 0x38600685c10352 0x37c30e817102b5 0x3ac2ca800d00f6) (w 0x212071c0f101de 0x48c0718643008a 0x38408c80f5069a 0x13a42e0832f065a)))) (q (q (q (w 0x114c00a85d9013e 0x3bc03d80df0132 0x11607580f1001a 0x11431d82e30025) (w 0x3bc075800d00f6 0x187a022c62b01e2 0xeb203dc6210726 0x1fc05082cf0126)) (q (w 0x4c03f82b100c6 0x1e92004c25b0012 0x1140034013808a 0x1fe02282a6800f) (w 0x1ba027c045009d 0x241344045808a 0x26c02140098f32 0x4c0044043808a))) (q (q (w 0xb1403f4013841e 0x1c92022c15f00d2 0x1552034c1e703d2 0x108c2f885e70546) (w 0x540b3806909ca 0x342da40698b9a 0x26c35c406980d2 0x39c01d406f8142)) (q (w 0x17e02f860e8077 0x1e400d828301b5 0x403340798002 0x216000809880cf) (w 0x15618181cf00a9 0x232049c2a50189 0x1284359826104be 0x1f40bb80b108be))))) (q (q (q (q (w 0x18842b286970176 0x56401d407d8bba 0x26600081908077 0x1d6204fc0010331) (w 0x404840a18002 0x28e03480a28123 0xae2053c001014d 0x4060406980d2)) (q (w 0x6e000801a8183 0x17200ec0010039 0x4024405d8002 0x600080368093) (w 0x71201bc2c100e9 0x2b2018c1c30062 0x5c2e2407585f2 0x17d41ca8620802f))) (q (q (w 0x6a407a8098815b 0x73408f81e10292 0x114422f81770396 0x1b429a409982ce) (w 0x72036c5e1043a 0x57c07d401d8792 0x178400e85e281b7 0x15ac02e8564803b)) (q (w 0x130420c810a80bb 0x17a06fc00d01e6 0x1d42f1405f872e 0x8ec0fb40758ba6) (w 0x3401d405780ae 0x17141c985c28077 0x38e113806881c3 0x85a072c3970aad)))) (q (q (q (w 0xbac01640e785da 0x18ba016c3350012 0x1892074c5f7072a 0x3ae1e086270792) (w 0x3f2076c04501f5 0xb6410e808d01be 0xbe0af802f05f2 0x14642f181690bb9)) (q (w 0x4cc07140ef8ba6 0x21c04680bf049e 0x10cc35984f7018e 0x31422f84570542) (w 0x158c14583090546 0x38e30f82f90bb6 0x189406480550ab5 0x6401a40c98ba6))) (q (q (w 0x59c10480ea8033 0x14d410e801c806b 0x17841818028803b 0x35a014c5dd0bc6) (w 0x35e312853b035a 0x30611182a30181 0x3ae29682a30a3d 0xa3432a82a30c41)) (q (w 0x9fc077816701d6 0x21405386b30846 0xa2077c13500ce 0x243344029843a) (w 0x27432740f185b2 0x1264258842300f6 0x1ee25386c9094a 0x8c03d83490011)))))) (q (q (q (q (q (w 0x3ce1c9805d01e2 0x129406b849900ed 0x17f401b802308a2 0x3ec03180f30102) (w 0x3bc02e8029026a 0x1954032862081e7 0x17401480f30ca6 0xaec016402981de)) (q (w 0xa340618081005b 0x232008c0110a32 0x4d4344856300f6 0x8e4049853a80bb) (w 0x1ee09a828905c2 0x24e2ad854b0145 0x27c1e7810d00a1 0xc40478387019e))) (q (q (w 0x73c05f80950386 0x1dc0b386270a76 0x13fc24c80210126 0x1294228845f09c6) (w 0x20403d8023006e 0x440b3805d005a 0x96c1c980fb00c6 0x792008c0ef026a)) (q (w 0x2fc127804705ce 0x13dc0638261001e 0x115c21984a10d66 0x2ec15182a108be) (w 0x195431081cf018a 0x5c2a185270aca 0xa400885dd0c72 0x3e12d800d026a)))) (q (q (q (w 0x10404086bf0059 0x3140308633054a 0x1431a832100ca 0x18bc2ae81670c32) (w 0x3e12d800f0baa 0x1812008c303017d 0x1f200bc5570546 0x12c42118017072a)) (q (w 0x3bc09a80ad011a 0x3c055800102ce 0x18d400280608003 0x3a4317855d02ce) (w 0x5400780010baa 0x3e17080a28003 0x88c3c583030181 0x5e042842302ce))) (q (q (w 0x1acc010c321010d 0x7400b802380ce 0x9e40684017802a 0x18c08f802b0386) (w 0x73c07d815f0d9e 0x88c3c581670606 0x76000800d043a 0x178418183c900d9)) (q (w 0x462014c5e30aa6 0x196c0d6808b0672 0x12c422985490c9e 0x1b2a015c4a90cda) (w 0x26406e80b30136 0x3ec0af80030d9e 0xe4014800d0d66 0xcec16e40038042))))) (q (q (q (q (w 0x123406480e3006a 0xdc252802b09c6 0xc0408135010e 0x5c000839b003a) (w 0x842001c02902ce 0x158a00ec669072e 0x1ac00e805501ca 0x5c014800300e2)) (q (w 0xbc07d4003802a 0x1acc2f182850ba6 0x1bc166401780ce 0x14ea00ec6270112) (w 0x282010c52f013a 0xb3414d80bd03ca 0x11ec143809b05a6 0xae2af85130ab6))) (q (q (w 0xa1c0e1812d00d1 0xac07581cf0022 0x16c00e802105ca 0x4d40538279044e) (w 0x128412d839b009a 0x13dc042842300ce 0x202008c2d90122 0x59c008801d80f6)) (q (w 0x460008023002e 0x3ec00bc06300a5 0xa14015c0df0047 0xac00e402d85b2) (w 0x416c802d02ce 0x42c011401d8006 0x4006827d0032 0x25403a402b8006)))) (q (q (q (w 0xcc313402d8a6a 0xcf404f402f8a92 0x38c0108095007e 0x13fc2468499005e) (w 0xdc252845108be 0xb40b38135010e 0x4400e802b0102 0x3ea008c0010736)) (q (w 0xb5413780cd000e 0x9f400d82d90196 0xc0738019043e 0x2da003c0110002) (w 0xb5414d855705b2 0x38c0668663072e 0x2bc07d816700a6 0x42c0038071014a))) (q (q (w 0x39c13e8019043e 0xc000839b001a 0x1e406c40078022 0x17c06c401b8036) (w 0x21c04b8082803b 0x70c22f86b3003a 0x1c640e6800b023e 0x57c01d807f0da2)) (q (w 0x6c05280fb02ce 0x3400880070102 0xe00a80030002 0x9a003c15f0085) (w 0xdec1e2873d0536 0x137c0038107063a 0x6409a8087094a 0xcd4006821901e2))))))) (q (q (q (q (w 0x34c06b4007802a 0x17f4049803708a2 0xa40b380070102 0x4d412d8015066a) (w 0x13a003c0010006 0x1a9c0ef816100ae 0x140c1bd83710096 0xd8c02280b50026)) (q (w 0x4001800d000e 0x1cc02c8020800f 0x3ec0af80990112 0x108c24c86c90cda) (w 0x129425384a90d66 0x1c06a80b90962 0xc0768001002a 0x57c36740038002))) (q (q (w 0x19430c400781f6 0x18d42ae85d50017 0x42a008c633002a 0x5c03f8719004a) (w 0x4407d815f0076 0x140584011801a 0x73c008819f002a 0x162ae85d50c6a)) (q (w 0x542ea800b0c65 0x1574002863501da 0x3ea000c0010006 0x12400a4003898a) (w 0x172c0e782fb0176 0x15442d985bd0b76 0xeca002c001001a 0xc13b8377003e)))) (q (q (w 0x1abc011800701b6 0xe12d800d01c2 0x54004800f0151 0x1401e8003066a) (w 0xbec299857104b6 0x342a885bd0b76 0x27400a40038002 0x129c21184990d92)) (q (w 0xa0c04684b1094a 0xbec2e580030b6e 0x15442de85b30b76 0x680010a2e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h61 h79 h80 h95 h96 h97 h111 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2253473 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1752,(R u63 Z3246 63),(R Z4111 u121 121)⟩,⟨(R u65 Z449 65),Z2019,Z3670,(R u65 Z449 65)⟩,⟨Z960,Z2344,Z3879,Z960⟩,⟨(R u82 Z1332 82),(R (R u117 Z2749 117) u119 119),(R Z3998 u109 109),(R u82 Z1332 82)⟩⟩,⟨⟨Z146,(R Z1796 u97 97),Z3337,(R Z4129 u109 109)⟩,⟨(R u79 Z556 79),Z2070,Z3739,(R u79 Z556 79)⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z2513 u53 53),(R (R Z3909 u72 72) u112 112),(R (R Z1046 u23 23) u53 53)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2865,(R (R Z4024 u23 23) u109 109),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u117 Z1881 117),Z3517,Z4149⟩,⟨(R Z692 u16 16),Z2170,Z3794,(R Z692 u16 16)⟩,⟨Z1156,(R Z2616 u59 59),(R Z3934 u76 76),Z1156⟩,⟨Z1453,(R (R Z2934 u59 59) u61 61),Z4043,Z1453⟩⟩,⟨⟨(R u79 Z344 79),Z1964,Z3596,(R u79 Z344 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2230,Z3837,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1223 96),Z2671,(R Z3954 u78 78),(R u96 Z1223 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z3096 u59 59),(R Z4063 u93 93),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1764,(R u63 Z3267 63),(R Z4115 u112 112)⟩,⟨Z471,Z2028,Z3686,Z471⟩,⟨Z966,(R u63 Z2385 63),Z3883,Z966⟩,⟨Z1346,(R Z2776 u53 53),Z4006,Z1346⟩⟩,⟨⟨(R u1 Z199 1),Z1824,Z3399,(R Z4133 u112 112)⟩,⟨Z568,Z2083,Z3760,Z568⟩,⟨(R Z1070 u93 93),(R u34 (R u18 Z2560 18) 34),(R (R Z3915 u72 72) u121 121),(R Z1070 u93 93)⟩,⟨Z1394,Z2883,(R Z4028 u23 23),Z1394⟩⟩,⟨⟨Z261,(R u34 Z1906 34),Z3553,Z4154⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2196 u59 59),Z3813,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2636,(R (R Z3939 u76 76) u126 126),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1472 u61 61),Z2966,Z4048,(R Z1472 u61 61)⟩⟩,⟨⟨(R Z377 u16 16),Z1980,Z3620,(R Z377 u16 16)⟩,⟨(R u82 Z907 82),Z2242,Z3858,(R u82 Z907 82)⟩,⟨Z1256,Z2691,(R Z3959 u78 78),Z1256⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3120 u123 123) u128 128),(R Z4085 u112 112),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1770,Z3317,Z4120⟩,⟨Z516,Z2043,Z3719,Z516⟩,⟨(R u18 Z985 18),(R u63 Z2396 63),(R (R Z3895 u72 72) u76 76),(R u18 Z985 18)⟩,⟨(R Z1363 u59 59),Z2795,Z4013,(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1836 98),Z3452,(R (R Z4138 u112 112) u121 121)⟩,⟨(R Z590 u16 16),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3764,(R Z590 u16 16)⟩,⟨(R u18 Z1094 18),(R u98 (R u82 Z2586 82) 98),(R (R Z3922 u23 23) u76 76),(R u18 Z1094 18)⟩,⟨Z1414,(R (R Z2906 u119 119) u128 128),(R (R Z4033 u23 23) u126 126),Z1414⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u98 Z1932 98),Z3578,(R Z4162 u121 121)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3820,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1182,(R (R Z2646 u119 119) u123 123),(R Z3944 u78 78),Z1182⟩,⟨Z1519,Z2977,(R Z4054 u93 93),Z1519⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2005 u111 111) u119 119),Z3639,(R u1 Z417 1)⟩,⟨(R u82 Z914 82),(R (R Z2275 u76 76) u112 112),Z3863,(R u82 Z914 82)⟩,⟨(R u18 Z1299 18),(R u125 (R u117 Z2731 117) 125),Z3983,(R u18 Z1299 18)⟩,⟨(R u98 Z1736 98),(R Z3199 u61 61),(R Z4101 u126 126),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1789,Z3327,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u79 Z550 79),(R (R Z2063 u72 72) u112 112),Z3733,(R u79 Z550 79)⟩,⟨(R u82 Z1007 82),(R Z2460 u16 16),(R (R Z3902 u72 72) u93 93),(R u82 Z1007 82)⟩,⟨(R Z1367 u59 59),(R (R Z2829 u23 23) u53 53),(R (R Z4018 u23 23) u93 93),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1854,Z3489,Z4145⟩,⟨Z627,(R u98 Z2145 98),Z3787,Z627⟩,⟨(R u82 Z1109 82),Z2601,(R Z3929 u76 76),(R u82 Z1109 82)⟩,⟨(R u96 Z1425 96),Z2920,Z4039,(R u96 Z1425 96)⟩⟩,⟨⟨(R u79 Z340 79),Z1955,Z3591,(R (R Z4166 u121 121) u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2223,Z3829,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1210 96),Z2654,(R Z3950 u78 78),(R u96 Z1210 96)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),Z3071,(R Z4058 u93 93),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩⟩,⟨⟨(R u65 Z437 65),Z2011,Z3654,(R u65 Z437 65)⟩,⟨Z937,Z2332,Z3874,Z937⟩,⟨(R u82 Z1319 82),(R u117 Z2736 117),Z3993,(R u82 Z1319 82)⟩,⟨(R u98 Z1742 98),(R u63 Z3235 63),Z4106,(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1753,(R u63 (R (R Z3247 u59 59) u61 61) 63),Z4112⟩,⟨(R u65 Z450 65),Z2020,Z3680,(R u65 Z450 65)⟩,⟨Z961,Z2345,Z3880,Z961⟩,⟨Z1337,Z2753,(R Z3999 u112 112),Z1337⟩⟩,⟨⟨Z158,Z1799,Z3339,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u79 Z557 79),Z2074,Z3756,(R u79 Z557 79)⟩,⟨Z1052,(R (R Z2538 u97 97) u121 121),(R Z3911 u72 72),Z1052⟩,⟨(R (R Z1390 u95 95) u123 123),Z2871,(R (R Z4025 u23 23) u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1882,Z3521,Z4150⟩,⟨(R Z693 u16 16),(R Z2191 u59 59),Z3799,(R Z693 u16 16)⟩,⟨Z1158,(R Z2619 u59 59),(R Z3936 u76 76),Z1158⟩,⟨(R Z1469 u61 61),(R (R Z2935 u59 59) u61 61),Z4044,(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 Z346 79),Z1970,Z3606,(R u79 Z346 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2233,Z3840,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1226 96),Z2678,(R Z3955 u78 78),(R u96 Z1226 96)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3117,(R (R Z4064 u93 93) u126 126),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1765,(R u63 Z3269 63),Z4116⟩,⟨Z472,Z2029,Z3708,Z472⟩,⟨Z967,(R u63 Z2388 63),Z3884,Z967⟩,⟨Z1347,(R Z2778 u53 53),Z4009,Z1347⟩⟩,⟨⟨(R u1 Z200 1),(R u98 Z1826 98),Z3417,(R Z4134 u112 112)⟩,⟨Z573,Z2094,Z3761,Z573⟩,⟨(R u18 Z1082 18),(R u34 (R u18 Z2561 18) 34),(R Z3916 u72 72),(R u18 Z1082 18)⟩,⟨Z1402,Z2884,(R Z4030 u23 23),Z1402⟩⟩,⟨⟨Z262,(R u34 Z1911 34),Z3560,(R Z4155 u121 121)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2198,Z3816,(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R Z3941 u78 78),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1473 u61 61),Z2968,(R Z4049 u126 126),(R Z1473 u61 61)⟩⟩,⟨⟨(R Z378 u16 16),Z1982,Z3632,(R Z378 u16 16)⟩,⟨(R u82 Z909 82),Z2252,Z3859,(R u82 Z909 82)⟩,⟨Z1264,Z2696,(R (R Z3960 u78 78) u126 126),Z1264⟩,⟨(R u34 Z1719 34),(R (R Z3122 u123 123) u128 128),Z4091,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1777,Z3318,(R Z4121 u121 121)⟩,⟨Z520,(R (R Z2059 u72 72) u112 112),Z3721,Z520⟩,⟨(R u82 Z997 82),Z2456,(R (R Z3896 u72 72) u78 78),(R u82 Z997 82)⟩,⟨(R Z1364 u59 59),(R u63 Z2811 63),Z4014,(R Z1364 u59 59)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1837 98),Z3456,(R Z4139 u112 112)⟩,⟨Z618,Z2117,Z3767,Z618⟩,⟨(R u18 Z1095 18),(R u98 (R u82 Z2587 82) 98),(R Z3923 u76 76),(R u18 Z1095 18)⟩,⟨(R Z1415 u32 32),(R (R Z2907 u119 119) u128 128),(R Z4034 u93 93),(R Z1415 u32 32)⟩⟩,⟨⟨Z300,(R u98 Z1937 98),Z3579,Z4163⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2219 u111 111) u123 123),Z3823,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1198,Z2647,(R (R Z3945 u78 78) u93 93),Z1198⟩,⟨Z1520,Z2978,(R (R Z4055 u93 93) u109 109),Z1520⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2008 u111 111) u119 119),Z3641,(R u1 Z421 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2297 u61 61),Z3866,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1303 18),(R u117 Z2733 117),Z3984,(R u18 Z1303 18)⟩,⟨(R u98 Z1737 98),(R Z3200 u61 61),Z4103,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1790,Z3328,(R Z4125 u109 109)⟩,⟨(R u79 Z551 79),Z2064,Z3735,(R u79 Z551 79)⟩,⟨(R u82 Z1009 82),(R Z2461 u16 16),(R Z3906 u72 72),(R u82 Z1009 82)⟩,⟨Z1369,Z2859,(R Z4020 u23 23),Z1369⟩⟩,⟨⟨(R u65 Z232 65),Z1856,Z3491,Z4146⟩,⟨Z628,(R u98 Z2151 98),Z3789,Z628⟩,⟨(R u82 Z1113 82),Z2606,(R (R Z3930 u76 76) u109 109),(R u82 Z1113 82)⟩,⟨(R u96 Z1427 96),Z2922,(R Z4040 u109 109),(R u96 Z1427 96)⟩⟩,⟨⟨(R u79 Z341 79),Z1958,Z3593,(R Z4167 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2224,Z3830,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1212,Z2664,(R (R Z3951 u78 78) u109 109),Z1212⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z3092 u59 59),(R Z4059 u93 93),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2013,Z3658,(R u65 Z443 65)⟩,⟨Z948,Z2333,Z3875,Z948⟩,⟨(R u82 Z1323 82),(R u125 (R u117 Z2743 117) 125),Z3994,(R u82 Z1323 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3236 63),Z4107,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1754,(R u63 Z3265 63),(R Z4113 u126 126)⟩,⟨(R u65 Z452 65),Z2021,Z3683,(R u65 Z452 65)⟩,⟨Z963,(R (R (R (R Z2378 u78 78) u109 109) u112 112) u126 126),Z3881,Z963⟩,⟨Z1341,Z2767,(R Z4000 u112 112),Z1341⟩⟩,⟨⟨Z159,(R u34 Z1803 34),Z3341,(R Z4131 u109 109)⟩,⟨Z558,Z2076,Z3758,Z558⟩,⟨(R u117 Z1053 117),(R u34 (R u18 Z2551 18) 34),(R Z3912 u72 72),(R u117 Z1053 117)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2872,(R Z4026 u23 23),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z244,(R u117 Z1894 117),Z3525,(R Z4151 u126 126)⟩,⟨(R Z694 u16 16),(R Z2193 u59 59),Z3800,(R Z694 u16 16)⟩,⟨Z1161,(R Z2620 u59 59),(R (R Z3937 u76 76) u121 121),Z1161⟩,⟨(R Z1470 u61 61),(R (R Z2938 u59 59) u61 61),Z4046,(R Z1470 u61 61)⟩⟩,⟨⟨(R Z349 u72 72),Z1974,Z3611,(R Z349 u72 72)⟩,⟨(R u82 Z903 82),Z2236,Z3841,(R u82 Z903 82)⟩,⟨Z1235,Z2682,(R Z3957 u78 78),Z1235⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3118 u123 123) u128 128),Z4081,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1766,(R u63 Z3270 63),Z4117⟩,⟨(R Z484 u2 2),Z2031,Z3716,(R Z484 u2 2)⟩,⟨(R u18 Z972 18),(R u63 Z2390 63),Z3885,(R u18 Z972 18)⟩,⟨Z1353,(R u117 Z2782 117),Z4010,Z1353⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1827 98),Z3427,(R Z4135 u112 112)⟩,⟨(R Z587 u16 16),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3762,(R Z587 u16 16)⟩,⟨(R u18 Z1083 18),(R u98 (R u82 Z2577 82) 98),(R (R Z3917 u72 72) u126 126),(R u18 Z1083 18)⟩,⟨Z1404,Z2901,(R (R Z4031 u23 23) u121 121),Z1404⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u34 Z1912 34),Z3574,Z4156⟩,⟨(R u80 (R u79 Z755 79) 80),Z2205,Z3817,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R Z3942 u78 78),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z2971,(R Z4051 u93 93),Z1500⟩⟩,⟨⟨(R Z379 u16 16),Z1983,Z3633,(R Z379 u16 16)⟩,⟨(R u82 Z910 82),Z2257,Z3860,(R u82 Z910 82)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2697,(R Z3981 u23 23),(R (R Z1286 u93 93) u121 121)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3195,Z4095,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1778,Z3323,Z4122⟩,⟨Z522,(R (R Z2061 u72 72) u112 112),Z3722,Z522⟩,⟨(R u82 Z998 82),(R Z2458 u16 16),(R (R Z3900 u23 23) u72 72),(R u82 Z998 82)⟩,⟨(R Z1365 u59 59),(R u63 Z2814 63),(R Z4016 u126 126),(R Z1365 u59 59)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1839 98),Z3458,(R (R Z4140 u112 112) u126 126)⟩,⟨Z624,(R u34 Z2125 34),Z3774,Z624⟩,⟨(R u82 Z1103 82),Z2594,(R (R Z3924 u76 76) u93 93),(R u82 Z1103 82)⟩,⟨(R u96 Z1421 96),(R (R Z2909 u119 119) u128 128),Z4036,(R u96 Z1421 96)⟩⟩,⟨⟨Z304,(R u98 Z1943 98),Z3582,(R Z4164 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2221 u111 111) u123 123),Z3826,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1201,Z2652,(R Z3947 u78 78),Z1201⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),Z3007,(R (R Z4056 u93 93) u112 112),(R (R (R Z1551 u78 78) u93 93) u126 126)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2009 u111 111) u119 119),Z3642,(R u1 Z423 1)⟩,⟨Z917,(R Z2299 u61 61),Z3868,Z917⟩,⟨(R u18 Z1308 18),(R u125 (R u117 Z2734 117) 125),(R Z3985 u93 93),(R u18 Z1308 18)⟩,⟨(R u98 Z1739 98),(R Z3201 u61 61),(R Z4104 u109 109),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1794 u97 97),Z3333,(R Z4126 u109 109)⟩,⟨Z554,Z2065,Z3737,Z554⟩,⟨(R u82 Z1011 82),Z2488,(R Z3907 u72 72),(R u82 Z1011 82)⟩,⟨Z1375,Z2860,(R Z4022 u23 23),Z1375⟩⟩,⟨⟨(R u65 Z233 65),Z1867,Z3495,(R Z4147 u121 121)⟩,⟨Z638,(R u98 Z2157 98),Z3791,Z638⟩,⟨(R u82 Z1120 82),Z2613,(R (R Z3931 u76 76) u112 112),(R u82 Z1120 82)⟩,⟨(R u96 Z1433 96),Z2932,(R Z4041 u112 112),(R u96 Z1433 96)⟩⟩,⟨⟨Z342,Z1959,Z3594,Z342⟩,⟨(R u82 (R u65 Z862 65) 82),Z2228,Z3831,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1213 96),Z2665,(R (R Z3952 u78 78) u112 112),(R u96 Z1213 96)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z3093 u59 59),(R Z4061 u93 93),(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨(R u65 Z446 65),Z2014,Z3660,(R u65 Z446 65)⟩,⟨Z950,Z2339,Z3876,Z950⟩,⟨(R u82 Z1325 82),(R u125 (R u117 Z2744 117) 125),Z3995,(R u82 Z1325 82)⟩,⟨Z1746,(R u63 Z3244 63),Z4108,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1763,(R u63 Z3266 63),(R Z4114 u109 109)⟩,⟨Z460,Z2026,Z3684,Z460⟩,⟨Z964,(R (R (R (R Z2379 u78 78) u109 109) u112 112) u126 126),Z3882,Z964⟩,⟨Z1342,Z2768,Z4005,Z1342⟩⟩,⟨⟨Z194,(R u34 Z1810 34),Z3395,(R (R Z4132 u109 109) u126 126)⟩,⟨(R Z562 u76 76),Z2077,Z3759,(R Z562 u76 76)⟩,⟨(R u117 Z1065 117),(R u34 (R u18 Z2557 18) 34),(R Z3914 u72 72),(R u117 Z1065 117)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2880,(R Z4027 u23 23),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z249,Z1905,Z3546,(R Z4152 u126 126)⟩,⟨(R Z695 u16 16),(R Z2195 u59 59),Z3810,(R Z695 u16 16)⟩,⟨Z1167,Z2630,(R Z3938 u76 76),Z1167⟩,⟨(R Z1471 u61 61),Z2965,(R Z4047 u121 121),(R Z1471 u61 61)⟩⟩,⟨⟨Z354,Z1979,Z3613,Z354⟩,⟨(R u82 Z906 82),Z2241,Z3854,(R u82 Z906 82)⟩,⟨Z1248,Z2690,(R (R Z3958 u78 78) u121 121),Z1248⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3119 u123 123) u128 128),(R Z4083 u109 109),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1769,(R u63 Z3272 63),Z4118⟩,⟨Z512,Z2040,Z3718,Z512⟩,⟨(R u18 Z981 18),(R u63 Z2394 63),Z3886,(R u18 Z981 18)⟩,⟨Z1358,(R u117 Z2783 117),(R Z4012 u121 121),Z1358⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1828 98),Z3439,(R Z4137 u112 112)⟩,⟨(R Z588 u16 16),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3763,(R Z588 u16 16)⟩,⟨(R u18 Z1089 18),(R u98 (R u82 Z2583 82) 98),(R (R Z3918 u76 76) u78 78),(R u18 Z1089 18)⟩,⟨Z1410,Z2904,(R Z4032 u23 23),Z1410⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u34 Z1924 34),Z3575,(R Z4157 u126 126)⟩,⟨(R u79 Z761 79),Z2211,Z3818,(R u79 Z761 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R (R Z3943 u23 23) u78 78),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1510,Z2972,(R Z4053 u93 93),Z1510⟩⟩,⟨⟨Z406,Z1991,Z3635,Z406⟩,⟨(R u82 Z912 82),(R (R Z2271 u76 76) u112 112),Z3861,(R u82 Z912 82)⟩,⟨Z1288,Z2699,(R Z3982 u23 23),Z1288⟩,⟨(R u98 Z1735 98),(R Z3198 u61 61),Z4099,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1780,Z3325,(R Z4123 u126 126)⟩,⟨(R Z538 u15 15),(R (R Z2062 u72 72) u112 112),Z3724,(R Z538 u15 15)⟩,⟨(R u82 Z1000 82),(R Z2459 u16 16),(R Z3901 u72 72),(R u82 Z1000 82)⟩,⟨(R Z1366 u59 59),(R u63 Z2823 63),(R Z4017 u23 23),(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z225 65),Z1852,Z3488,Z4142⟩,⟨Z625,Z2140,Z3784,Z625⟩,⟨(R u82 Z1107 82),Z2595,(R Z3928 u76 76),(R u82 Z1107 82)⟩,⟨Z1424,(R (R Z2910 u119 119) u128 128),Z4038,Z1424⟩⟩,⟨⟨Z307,(R u98 Z1944 98),Z3589,(R Z4165 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2222 u111 111) u123 123),Z3828,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1203 u23 23) u32 32),Z2653,(R Z3949 u78 78),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u63 Z1566 63),(R (R Z3016 u121 121) u126 126),(R Z4057 u93 93),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2010 u111 111) u119 119),Z3651,(R u65 Z434 65)⟩,⟨Z926,(R Z2300 u61 61),Z3873,Z926⟩,⟨(R u82 Z1316 82),(R u125 (R u117 Z2735 117) 125),(R Z3986 u93 93),(R u82 Z1316 82)⟩,⟨(R u98 Z1740 98),(R u63 Z3234 63),(R Z4105 u112 112),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1795 u97 97),Z3335,(R Z4127 u109 109)⟩,⟨(R u79 Z555 79),Z2067,Z3738,(R u79 Z555 79)⟩,⟨Z1023,(R Z2511 u53 53),(R (R Z3908 u72 72) u109 109),Z1023⟩,⟨(R Z1388 u95 95),Z2862,(R Z4023 u23 23),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1875 u53 53),Z3496,(R Z4148 u121 121)⟩,⟨(R (R (R Z669 u78 78) u93 93) u109 109),(R u98 Z2158 98),Z3793,(R (R (R Z669 u78 78) u93 93) u109 109)⟩,⟨Z1126,(R Z2615 u59 59),(R Z3933 u76 76),Z1126⟩,⟨(R u96 Z1438 96),(R (R Z2933 u59 59) u61 61),Z4042,(R u96 Z1438 96)⟩⟩,⟨⟨(R u79 Z343 79),Z1961,Z3595,(R u79 Z343 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2229,Z3833,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1217 96),Z2670,(R Z3953 u78 78),(R u96 Z1217 96)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z3094 u59 59),(R (R Z4062 u93 93) u121 121),(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R u65 Z447 65),Z2016,Z3661,(R u65 Z447 65)⟩,⟨Z952,Z2342,Z3878,Z952⟩,⟨(R u82 Z1329 82),(R u125 (R u117 Z2746 117) 125),Z3996,(R u82 Z1329 82)⟩,⟨Z1751,(R u63 Z3245 63),Z4110,Z1751⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
