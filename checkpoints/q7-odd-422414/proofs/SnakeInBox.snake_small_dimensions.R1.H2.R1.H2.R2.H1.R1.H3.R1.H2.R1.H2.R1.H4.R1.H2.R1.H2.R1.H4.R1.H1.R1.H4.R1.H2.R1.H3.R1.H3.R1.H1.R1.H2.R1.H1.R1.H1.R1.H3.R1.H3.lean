import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2082233 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686289) (lf 128108608643239) (lf 102265050841116)) (node (lf 82209907429036952849072136) (lf 136901614280857) (lf 134156727763122) (lf 12483076154)) (node (lf 12550643867) (lf 5973352521) (lf 3522841) (lf 138555109113976)) (node (lf 11342766215) (lf 1540279456911474758) (lf 3309929) (lf 11342766215))) (node (node (lf 2617434119) (lf 133602945163411) (lf 136904835670185) (lf 524318)) (node (lf 10403111059) (lf 102816283967642) (lf 9150688575524852891828) (lf 16912449600)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 3309867) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 119311240331416) (lf 3506553) (lf 15637749927))) (node (node (lf 1812062219) (lf 12685058197) (lf 15906726093) (lf 1335360)) (node (lf 30238650343447) (lf 139100905971869) (lf 2072701) (lf 16643981390)) (node (lf 53328528793617) (lf 44535523155985) (lf 3473729) (lf 53328528793617)) (node (lf 1417261) (lf 68725718491165) (lf 102264245534736) (lf 1417261))) (node (node (lf 43431850270731) (lf 1515577) (lf 15638077617) (lf 12214362166)) (node (lf 7969822190145161576596) (lf 1745097) (lf 3195139) (lf 16912449632)) (node (lf 1466531) (lf 5973385299) (lf 3359063) (lf 1466531)) (node (lf 8707709976289488486540) (lf 133606435250403) (lf 100065759117336) (lf 8707709976289488486540)))) (node (node (node (lf 1335431) (lf 63225878470707) (lf 127558852591782) (lf 10469687324)) (node (lf 7674638256168252850316) (lf 1116994424494424216) (lf 112434528969722038816768052) (lf 133053390143546)) (node (lf 51129237069837) (lf 14027399367) (lf 3359007) (lf 51129237069837)) (node (lf 12282290311) (lf 1777753) (lf 3285391) (lf 12282290311))) (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 130307900334283) (lf 786462)) (node (lf 14161436819) (lf 35738222026781) (lf 1693419988130267224) (lf 15435874371)) (node (lf 1288047087694594062) (lf 14832738507) (lf 3359031) (lf 1288047087694594062)) (node (lf 1400875) (lf 14832787659) (lf 3375485) (lf 1400875))) (node (node (lf 11476770955) (lf 1499191) (lf 16980484301) (lf 704547)) (node (lf 47830836371475) (lf 35738222010417) (lf 1711436585662906428) (lf 1876054)) (node (lf 53328528777233) (lf 53331750395921) (lf 3178821) (lf 53328528777233)) (node (lf 3288702989) (lf 16980353229) (lf 9664380944) (lf 3288702989))) (node (node (lf 43432789794827) (lf 66524816023607) (lf 15570960560) (lf 12214640694)) (node (lf 17044376608787) (lf 1876181) (lf 3350935) (lf 16242221170)) (node (lf 1417379) (lf 6241820693) (lf 3244381) (lf 1417379)) (node (lf 11812552846) (lf 827491) (lf 10201186328) (lf 11812552846)))) (node (node (node (lf 89070240874630) (lf 102816619602099) (lf 16712016103) (lf 128653330300956)) (node (lf 1812127763) (lf 1414163272302936090) (lf 139104664576213) (lf 639040)) (node (lf 85837127663781805736280076) (lf 14564335817) (lf 3490079) (lf 85837127663781805736280076)) (node (lf 8486322021408760414342) (lf 53332287348761) (lf 3539315) (lf 8486322021408760414342))) (node (node (lf 13356032135) (lf 7852171315) (lf 129758144512202) (lf 15704342558)) (node (lf 86321931657363) (lf 68723570860061) (lf 136905641238745) (lf 16912449603)) (node (lf 18144022470681) (lf 15906611405) (lf 3359035) (lf 18144022470681)) (node (lf 15772000427) (lf 120960373571738) (lf 3539325) (lf 15772000427))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 9298226494919463764140) (lf 15436374118)) (node (lf 100615582834835) (lf 1441187618913386528) (lf 139104127525053) (lf 16643981398)) (node (lf 88521223381137) (lf 114912656949392) (lf 3293509) (lf 88521223381137)) (node (lf 12684992683) (lf 139103053652125) (lf 126453501706256) (lf 12684992683))) (node (node (lf 9731956871) (lf 35737953443865) (lf 1666395641519816754) (lf 133053121708086)) (node (lf 32437539397643) (lf 56630687899719) (lf 3383707) (lf 128658296356966)) (node (lf 1876137) (lf 14832836821) (lf 3440993) (lf 1876137)) (node (lf 35737416605713) (lf 1876195) (lf 126454038577176) (lf 35737416605713)))) (node (node (node (lf 4764803079) (lf 133603213615283) (lf 136904835915945) (lf 286750)) (node (lf 5570256915) (lf 103916399583387) (lf 139104933028021) (lf 15435874368)) (node (lf 6936696433977169445004) (lf 15772262603) (lf 3309861) (lf 6936696433977169445004)) (node (lf 7046897705) (lf 66526963769369) (lf 3375481) (lf 7046897705))) (node (node (lf 84122371432583) (lf 12148170901) (lf 129207784521898) (lf 12214255651)) (node (lf 954862087250813074) (lf 139100906021045) (lf 136905574121656) (lf 1876046)) (node (lf 18144022437905) (lf 5436465167) (lf 3350935) (lf 18144022437905)) (node (lf 15772115115) (lf 68725987057741) (lf 9663922192) (lf 15772115115))) (node (node (lf 95118293082253) (lf 101167352135846) (lf 201217742258254) (lf 16644333688)) (node (lf 1253401) (lf 680003) (lf 139104060407996) (lf 15435874400)) (node (lf 417827) (lf 16309199059) (lf 3457359) (lf 417827)) (node (lf 15906250925) (lf 1585320401323032608) (lf 138548129792016) (lf 15906250925))) (node (node (lf 44533509398541) (lf 136901614297269) (lf 134706483585203) (lf 12482797626)) (node (lf 102814874558611) (lf 127007083520135) (lf 3457297) (lf 133056611369066)) (node (lf 1026919682631073954) (lf 14832803989) (lf 3162467) (lf 1026919682631073954)) (node (lf 1450157) (lf 1892455) (lf 138548666662936) (lf 1450157))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879653521) (lf 128108608413863) (lf 10469507100)) (node (lf 88520417992841) (lf 136901614182553) (lf 133605831098546) (lf 15369453626)) (node (lf 12550627475) (lf 5436416009) (lf 3244315) (lf 12550627475)) (node (lf 15503532199) (lf 1540279456911474710) (lf 3244397) (lf 15503532199))) (node (node (lf 4765048839) (lf 133603213598867) (lf 9150634525732254580904) (lf 548894)) (node (lf 12013723795) (lf 1548349) (lf 9298262528114529304756) (lf 639043)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 3326251) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 1810643) (lf 3539321) (lf 12416589993))) (node (node (lf 2885902347) (lf 16443220149) (lf 15906726061) (lf 1335363)) (node (lf 47830836387863) (lf 139100905906333) (lf 68727329235005) (lf 16912449614)) (node (lf 53330676293663) (lf 53331750412361) (lf 3506497) (lf 53330676293663)) (node (lf 3288703019) (lf 12839492372788570325020) (lf 9664200720) (lf 3288703019))) (node (node (lf 17043571204103) (lf 35737953558581) (lf 15839592656) (lf 12214452278)) (node (lf 7969822186296669536392) (lf 1876169) (lf 3227907) (lf 15436914790)) (node (lf 1859747) (lf 6241820755) (lf 3424599) (lf 1859747)) (node (lf 11879669927) (lf 1053968771944571042) (lf 102264782405656) (lf 11879669927)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 127008761233574) (lf 10469769244)) (node (lf 1543675923) (lf 1531963) (lf 139104933028083) (lf 136351925076026)) (node (lf 51131384569883) (lf 14564270279) (lf 3408159) (lf 51131384569883)) (node (lf 15503646887) (lf 53332287348821) (lf 3482023) (lf 15503646887))) (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 130307900334251) (lf 827422)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 1693419988130267192) (lf 15704342595)) (node (lf 1288047087694561294) (lf 15906480331) (lf 3424567) (lf 1288047087694561294)) (node (lf 10994736873683535806474) (lf 1728715) (lf 3391869) (lf 10994736873683535806474))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 16980484269) (lf 1335382)) (node (lf 30238650327047) (lf 11806208974138999439392) (lf 1711436585126035516) (lf 15435874390)) (node (lf 53330676293661) (lf 53331750363153) (lf 3195205) (lf 53330676293661)) (node (lf 7315267629) (lf 14832738461) (lf 9664462864) (lf 7315267629))) (node (node (lf 43432789794823) (lf 66524279136281) (lf 1990771) (lf 15369420854)) (node (lf 17044376608779) (lf 125358554317000) (lf 3449251) (lf 16643981413)) (node (lf 1482915) (lf 7852433429) (lf 3318163) (lf 1482915)) (node (lf 11812520078) (lf 860261) (lf 10201251864) (lf 11812520078)))) (node (node (node (lf 1006706695) (lf 100617462112403) (lf 15638257865) (lf 133051376877596)) (node (lf 3422740499) (lf 1414162721943142426) (lf 139104664576181) (lf 704576)) (node (lf 103914654638235) (lf 15638077641) (lf 3522847) (lf 103914654638235)) (node (lf 3825606697) (lf 66526426882073) (lf 3309941) (lf 3825606697))) (node (node (lf 22541129293831) (lf 4094074901) (lf 129758144512170) (lf 16241279006)) (node (lf 99516339658901) (lf 68723839311925) (lf 136905641238713) (lf 704590)) (node (lf 18144022470673) (lf 15906480269) (lf 3391803) (lf 18144022470673)) (node (lf 129205167038635) (lf 1810525) (lf 3383707) (lf 129205167038635))) (node (node (lf 13624500363) (lf 101717107957927) (lf 876647) (lf 15704809578)) (node (lf 100615582834823) (lf 1441187618644951072) (lf 139104597410012) (lf 16912449622)) (node (lf 10805772432) (lf 1728595) (lf 3342661) (lf 10805772432)) (node (lf 15906218155) (lf 53332555800657) (lf 128652524994576) (lf 15906218155))) (node (node (lf 79174434898054) (lf 66524816023593) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 32437673615379) (lf 56630687948871) (lf 3211529) (lf 133056342933606)) (node (lf 1482925) (lf 16443449557) (lf 3490145) (lf 1482925)) (node (lf 35737416572945) (lf 1908965) (lf 128653061865496) (lf 35737416572945)))) (node (node (node (lf 1543626759) (lf 133602810945683) (lf 16712016073) (lf 1335326)) (node (lf 5570453523) (lf 103366643826858) (lf 136905641074869) (lf 15704342592)) (node (lf 8117288054694580748428) (lf 15772246155) (lf 3326245) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 136903762026649) (lf 3408249) (lf 11879653543))) (node (node (lf 92919001391241) (lf 16443154611) (lf 1941613) (lf 12215148598)) (node (lf 954862087519248530) (lf 103916399599773) (lf 136905573990584) (lf 15435874382)) (node (lf 35736342749209) (lf 5302181903) (lf 3375425) (lf 35736342749209)) (node (lf 15771984011) (lf 53332555702301) (lf 9663963152) (lf 15771984011))) (node (node (lf 918828891648401546) (lf 101167352135830) (lf 15906709713) (lf 16912769148)) (node (lf 84628054252200188107210772) (lf 811075) (lf 1139544861982818492) (lf 15704342624)) (node (lf 811043) (lf 14295916691) (lf 3162451) (lf 811043)) (node (lf 12684992653) (lf 1585320401054597152) (lf 85772107743256) (lf 12684992653))) (node (node (lf 44533509398537) (lf 101717107875993) (lf 133605898215603) (lf 12482887738)) (node (lf 10537361555) (lf 13423403142) (lf 3522833) (lf 136355146301546)) (node (lf 1368103) (lf 16443416725) (lf 3309923) (lf 1368103)) (node (lf 11879653521) (lf 7047274595) (lf 10469228572) (lf 11879653521))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 127558852821190) (lf 10469531676)) (node (lf 114909770817673) (lf 833265998702641304) (lf 2007157) (lf 126456320278586)) (node (lf 12550627467) (lf 7047159881) (lf 3391773) (lf 12550627467)) (node (lf 127005875314855) (lf 1540279456911376406) (lf 3309933) (lf 127005875314855))) (node (node (lf 9597689991) (lf 6863008549520194945170) (lf 1925227) (lf 639006)) (node (lf 14161207443) (lf 35738222026805) (lf 9298276040562678857908) (lf 704579)) (node (lf 17044242358287) (lf 6241755149) (lf 3309873) (lf 17044242358287)) (node (lf 15637815465) (lf 1810635) (lf 3187075) (lf 15637815465))) (node (node (lf 9597722763) (lf 16443154581) (lf 139104127639757) (lf 639011)) (node (lf 47832447000599) (lf 1135011022429913260) (lf 1711436585663037532) (lf 786518)) (node (lf 35736342732825) (lf 44535523123217) (lf 3522881) (lf 35736342732825)) (node (lf 4094009387) (lf 16980353237) (lf 9664225296) (lf 4094009387))) (node (node (lf 43431850270727) (lf 35737953558569) (lf 15839592624) (lf 12214517814)) (node (lf 7969822190145161560200) (lf 1745101) (lf 3293443) (lf 15705350250)) (node (lf 368681) (lf 7852433491) (lf 3490135) (lf 368681)) (node (lf 11879637135) (lf 1089997568963535010) (lf 10201071640) (lf 11879637135)))) (node (node (node (lf 1335435) (lf 63225878437907) (lf 1908841) (lf 10469810204)) (node (lf 1812111379) (lf 1414163272303001642) (lf 136905641320661) (lf 138550948364346)) (node (lf 85835946946058649289785356) (lf 15638012103) (lf 3440927) (lf 85835946946058649289785356)) (node (lf 15503515783) (lf 53332287348809) (lf 3359091) (lf 15503515783))) (node (node (lf 11208417415) (lf 8929061901273685835922) (lf 130307900137643) (lf 1875998)) (node (lf 46731190542357) (lf 33539064504349) (lf 1693419988130136120) (lf 16241279043)) (node (lf 1288046537603203086) (lf 14832771277) (lf 3506487) (lf 1288046537603203086)) (node (lf 12550774955) (lf 1728667) (lf 3416479) (lf 12550774955))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 15906480301) (lf 786467)) (node (lf 47830836371463) (lf 1441187618913452080) (lf 139104664527069) (lf 15704342614)) (node (lf 53330676293657) (lf 14027432081) (lf 3227973) (lf 53330676293657)) (node (lf 4094009357) (lf 16980353181) (lf 9664503824) (lf 4094009357))) (node (node (lf 9961593089371192508422) (lf 35737953542169) (lf 64329148424243) (lf 126456051843126)) (node (lf 32437673631771) (lf 1630279) (lf 3514795) (lf 16644874360)) (node (lf 1417385) (lf 14564368595) (lf 3375457) (lf 1417385)) (node (lf 11409866894) (lf 893029) (lf 10201333784) (lf 11409866894)))) (node (node (node (lf 1543577607) (lf 133602945179827) (lf 15638257833) (lf 136349911810076)) (node (lf 5570224147) (lf 103916399648939) (lf 134706483601589) (lf 786496)) (node (lf 103914386186389) (lf 15638143177) (lf 3178789) (lf 103914386186389)) (node (lf 3288670217) (lf 66526963769429) (lf 3342709) (lf 3288670217))) (node (node (lf 9740205152083120300038) (lf 12416622771) (lf 129758144315562) (lf 16643981342)) (node (lf 117108525703317) (lf 68723839311901) (lf 136905641107641) (lf 786510)) (node (lf 35736342749213) (lf 5436465223) (lf 3506491) (lf 35736342749213)) (node (lf 129204227498123) (lf 68725987057749) (lf 83572547584016) (lf 129204227498123))) (node (node (lf 7453250302387237781643) (lf 101717107957911) (lf 876623) (lf 16241279011)) (node (lf 83573018345606) (lf 581699) (lf 139104597409980) (lf 827488)) (node (lf 319523) (lf 12470386349580669698066) (lf 3211591) (lf 319523)) (node (lf 12685025453) (lf 1585320401323098192) (lf 133050571571216) (lf 12685025453))) (node (node (lf 1187857) (lf 66524816023577) (lf 134706483716307) (lf 138550679928886)) (node (lf 32437673615371) (lf 56630687883271) (lf 3260681) (lf 136354877866086)) (node (lf 1876141) (lf 14564368533) (lf 3514795) (lf 1876141)) (node (lf 1369121227708629008) (lf 1941733) (lf 133051108442136) (lf 1369121227708629008)))) (node (node (node (lf 2617368583) (lf 102816619585683) (lf 16712016041) (lf 12214255646)) (node (lf 10403094675) (lf 103366643826842) (lf 139104664330421) (lf 16241279040)) (node (lf 8117414157133615939732) (lf 128656552321162) (lf 3309863) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 136903761928345) (lf 3424633) (lf 12416524455))) (node (node (lf 110511187435657) (lf 12685090997) (lf 13429720636300764741676) (lf 12482723875)) (node (lf 1237015) (lf 139100906021037) (lf 136904768684216) (lf 15704342606)) (node (lf 53328528793625) (lf 12322785372643846045710) (lf 3408193) (lf 53328528793625)) (node (lf 129205167022219) (lf 68725987057693) (lf 10939924496) (lf 129205167022219))) (node (node (lf 1171471) (lf 101167352037526) (lf 15906709681) (lf 102266795671606)) (node (lf 84628054252200188107210760) (lf 11953940565911115726914) (lf 3162371) (lf 16241279072)) (node (lf 1368227) (lf 16309182611) (lf 3277139) (lf 1368227)) (node (lf 15906349229) (lf 1859683) (lf 10200793112) (lf 15906349229))) (node (node (lf 82209907356971112272592904) (lf 136901614297257) (lf 134156727894226) (lf 12482953274)) (node (lf 102814874558603) (lf 1646665) (lf 3277077) (lf 138554169589866)) (node (lf 10847144904496058220550) (lf 9003002018649834406036) (lf 3342691) (lf 10847144904496058220550)) (node (lf 1450153) (lf 7047274567) (lf 10469269532) (lf 1450153))))) (node (node (node (node (lf 1204359) (lf 63225878454323) (lf 127558852821158) (lf 10469621788)) (node (lf 6493974569610265067656) (lf 1116994424628740264) (lf 68727597867123) (lf 128655343566906)) (node (lf 51129237069845) (lf 5973286921) (lf 3490077) (lf 51129237069845)) (node (lf 127004935774343) (lf 1540278906820018198) (lf 3162479) (lf 127004935774343))) (node (node (lf 10134610055) (lf 8929061901273753084066) (lf 7315742819) (lf 704542)) (node (lf 12013756563) (lf 35738222026797) (lf 2039929) (lf 786499)) (node (lf 1288047087694594070) (lf 14027432139) (lf 3326259) (lf 1288047087694594070)) (node (lf 15637881001) (lf 1810587) (lf 3219847) (lf 15637881001))) (node (node (lf 10403029131) (lf 9002857885867424759956) (lf 139104127639725) (lf 1335374)) (node (lf 30238650327059) (lf 1135011022027194524) (lf 1711436585663037500) (lf 827478)) (node (lf 35736342732817) (lf 53331750412305) (lf 3547567) (lf 35736342732817)) (node (lf 4094042157) (lf 14832803997) (lf 9664315408) (lf 4094042157))) (node (node (lf 43432789811215) (lf 35737953558553) (lf 15839396016) (lf 12214599734)) (node (lf 1269787) (lf 1876173) (lf 3326211) (lf 16241279077)) (node (lf 10773348927599370633250) (lf 6241853525) (lf 3539287) (lf 10773348927599370633250)) (node (lf 11812552870) (lf 1089999767986790562) (lf 10201096216) (lf 11812552870)))) (node (node (node (lf 1335443) (lf 92487031301390908245950482) (lf 13282128667113555558440) (lf 126454307012636)) (node (lf 5570207763) (lf 1414163272303001626) (lf 136905641320629) (lf 548928)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 3473695) (lf 85837127663781805736280084)) (node (lf 127005875298439) (lf 66526963769431) (lf 3506547) (lf 127005875298439))) (node (node (lf 13355901063) (lf 1482805) (lf 129207851638955) (lf 15435874334)) (node (lf 10182981059645553156114) (lf 33539064438813) (lf 1693419987324829752) (lf 16643981379)) (node (lf 1318945) (lf 15906513101) (lf 3522871) (lf 1318945)) (node (lf 11611234443) (lf 1663131) (lf 3506557) (lf 11611234443))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 139104127393965) (lf 1335392)) (node (lf 47832447049751) (lf 1441187618913452064) (lf 139104664527037) (lf 16241279062)) (node (lf 53330676293649) (lf 14027399313) (lf 3260741) (lf 53330676293649)) (node (lf 11879686315) (lf 139103053717661) (lf 15369109520) (lf 11879686315))) (node (node (lf 9731956875) (lf 66524816023605) (lf 1666395641519816786) (lf 128655075131446)) (node (lf 32437539397651) (lf 47834058006599) (lf 3547567) (lf 16913309820)) (node (lf 1482921) (lf 16443416787) (lf 3408225) (lf 1482921)) (node (lf 1450033) (lf 958565) (lf 15369175064) (lf 1450033)))) (node (node (node (lf 2617319431) (lf 102816485367955) (lf 136904835915977) (lf 138548935098396)) (node (lf 3422773267) (lf 103916399648923) (lf 139104933028053) (lf 1876032)) (node (lf 121508719730837) (lf 1663051) (lf 3227941) (lf 121508719730837)) (node (lf 3825541129) (lf 66526963769417) (lf 3252619) (lf 3825541129))) (node (node (lf 9740205152083657170950) (lf 12685058227) (lf 1062978719843958954) (lf 16912449566)) (node (lf 117110136316053) (lf 103916399665309) (lf 136905574121688) (lf 827470)) (node (lf 53328528793629) (lf 44535523106831) (lf 3522875) (lf 53328528793629)) (node (lf 12550758539) (lf 53332555767837) (lf 85771570872336) (lf 12550758539))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 843855) (lf 16241680498)) (node (lf 100065692762246) (lf 614467) (lf 139104597278908) (lf 1876064)) (node (lf 352291) (lf 12470512450370236071954) (lf 3359055) (lf 352291)) (node (lf 11879686285) (lf 1585320401323098144) (lf 136349106503696) (lf 11879686285))) (node (node (lf 44533509398543) (lf 101717107974297) (lf 134706483716275) (lf 12482773050)) (node (lf 10404224881745549475850) (lf 98531217785703672605851654) (lf 3244303) (lf 138553901154406)) (node (lf 1876149) (lf 16443482325) (lf 3539297) (lf 1876149)) (node (lf 11879686289) (lf 2007269) (lf 136349643374616) (lf 11879686289)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 15638012073) (lf 12482723870)) (node (lf 12013707411) (lf 103366643761306) (lf 9298276040563618513076) (lf 16643981376)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 3244331) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 136354006204616) (lf 3449251) (lf 11342766217))) (node (node (lf 1006739467) (lf 16443187381) (lf 16980484331) (lf 12483584058)) (node (lf 17044108140563) (lf 139100906021021) (lf 1121530463204868280) (lf 16241279054)) (node (lf 35736342749201) (lf 1712209) (lf 3440961) (lf 35736342749201)) (node (lf 8633913990596238000266) (lf 68725718556701) (lf 100065222246416) (lf 8633913990596238000266))) (node (node (lf 17043571204107) (lf 100617260679318) (lf 15906513073) (lf 12214337590)) (node (lf 6789122479188201341064) (lf 1679561) (lf 3187075) (lf 16643981408)) (node (lf 1400995) (lf 1744981) (lf 3342675) (lf 1400995)) (node (lf 15906218125) (lf 106993846205060452603936802) (lf 10939990040) (lf 15906218125))) (node (node (lf 82209907429036952849072140) (lf 136901614297241) (lf 134156727894194) (lf 12483035194)) (node (lf 10537361547) (lf 5436416071) (lf 3490073) (lf 136355683172466)) (node (lf 12282306727) (lf 47834326425623) (lf 3211625) (lf 12282306727)) (node (lf 1450129) (lf 6912794663) (lf 100066027552796) (lf 1450129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1422381c31105d5 0x1c1629d85098b66 0x1c141684707824e 0x151627785448e13) (w 0x13b42a1470b85a6 0xa72386c51105a6 0x167c2ce470f81ce 0x1012389c53f0e23)) (q (w 0x167c2b8471587c2 0x1c5e1ed859d8b3a 0x50c1ed4719895a 0x1c76284856c8e37) (w 0x16cc2cc471f8256 0x14c62d985308e43 0x59c2a8856b0a31 0x1c84294472385ba))) (q (q (w 0x1c96130825a8e43 0x7b2289c4ef0a25 0x62412e47278372 0x11d4218472981a6) (w 0x1cb60dc861e8e57 0x1cbe0a1813f0b95 0x1cc60b082230021 0x108a399c2690495)) (q (w 0xb3239ac30d0806 0x8fc25247378556 0x7a402784348e73 0x6c40fc84430e77) (w 0x1c3e151870e8e7b 0x1cfe09e80c10255 0x14ea3a0c2350449 0xb3c14687438a62)))) (q (q (q (w 0x118a3a2c1430556 0x62c2034747887e 0x4aa3a5c4110e93 0x15ba3a6c2d10e0a) (w 0x12da3a7c5ab0b5a 0x192c00847518836 0x1d5627885a88ea7 0x150c3abc5750ae5)) (q (w 0x15662c585588eb3 0xf62275c4eb0a55 0x16b429e452b8e3a 0x16b4299475b8b56) (w 0x423aec50b0a67 0x1904008475f8cb6 0x193e32780108c83 0x79a31fc63f0021))) (q (q (w 0x1d6416847618316 0x14a62d985288ec7 0x14ea3b2c7130959 0x13b429647678a52) (w 0xfd41fb84d28ed3 0x158e2cf85628ed7 0x1db61c2859f8a1a 0x14322b0c5b30ac1)) (q (w 0x1da4128476f89d6 0x18ec00847718a22 0x199413486d08c77 0x62c12f47738d26) (w 0x1dde1e482ea8eeb 0x199c332838f0ce5 0x1dee2b0856c8ef3 0x14422d5c5ad0b55))))) (q (q (q (q (w 0x6840bc44ed89da 0x1a5413486de8a23 0x192c0bc477d8cce 0x152416e464b8d92) (w 0xfd41fb84d48eff 0x1bbc32d81788f03 0x59c274851a8cb7 0x146e24584ba89d3)) (q (w 0x12f41fb848f0a21 0x11fa288c15d0976 0x6e40f346ef87ee 0x1e160dc84348f07) (w 0x10ca3c3c48b08fd 0x16cc2ab478987c2 0x1e2e20886f68aaf 0x143a3c6c48b096d))) (q (q (w 0x104436545598ab2 0x60c20a84088f1f 0xde408b80ba8f23 0x1db409540bb8482) (w 0xde60c58408822f 0x18923c9c18b03d9 0x18c23cac62f08ae 0x185a3cbc62508aa)) (q (w 0x1bf23ccc2ab0552 0x4aa3cdc611056a 0x10443ca470d8e1a 0x1a4422b86988f3b) (w 0x1acc22b86ca8f3f 0x191e32380108f43 0x1e8e1f883f708f9 0x108a3d2c1b703d1)))) (q (q (q (w 0x108e23384650626 0x1a1431780ed0c1d 0xfcc1fb84b88f4f 0x34410e825a8f53) (w 0xc4418a84688f57 0x7440ee84348f5b 0x12402680868f5f 0x16ce2d9858c8093)) (q (w 0xb3a3d8c43b08c9 0x16323d9c4c90eb6 0xfd422847558eaa 0x8d411e829c88a3) (w 0x166e2d5859a8f6b 0xa3a3dbc5290b51 0x1ee616787438e86 0x14543ddc5a509b9))) (q (q (w 0x12aa3dec1670006 0xe6425647bf881a 0x1f0e24386348f83 0x814278858d08e1) (w 0x1f0c31b44f18a76 0x137c26e80028b1b 0x93c39084ae89bb 0x7ac0e781be89bf)) (q (w 0x57c0f647c383da 0x17da3e1c7c302ba 0x14da3e2c26704d2 0x121c26444ef89de) (w 0x1f0613587c08a6f 0xf960b183f107c9 0x1194233831306a1 0x13402784388f8f)))))) (q (q (q (q (q (w 0x1f2e15486908f93 0x7aa3e6c43f0865 0x6e40f447cf8062 0x1f4e21f84d28fa3) (w 0x1dda3eac2690c41 0x1d9c1264777878a 0x134a3ecc2cf0faf 0x7a23edc4d90486)) (q (w 0x7a23eec1d303b2 0x118a3efc1d103aa 0x10ec23147e18826 0xdde1bb84d88fc7) (w 0x15242adc5a50ab5 0x1f9e16e83550fcb 0x1a7a3f4c4870d85 0xac430147eb84d6))) (q (q (w 0x1fbe0b682888fdb 0x12dc25e823f0945 0x1fc61c984ac8947 0x81415047f3890e) (w 0x177e2ef80108feb 0xb7400187bb0a91 0x12dc1fb84a28a93 0x1fde10f82a08f77)) (q (w 0xf8a3fcc37309a5 0xc2c17d43e387e2 0x1ff63b183d68ff7 0x1ffe25b81a70975) (w 0x49a400c59f0705 0x87c24148038186 0x201e109825a900b 0x4fc147875d0251)))) (q (q (q (w 0xc2420448098556 0x1d74148480b8626 0x203e0768803101b 0x4aa408c1dd09a5) (w 0xb3a409c24d0ede 0x1d941674815856a 0x205e20884688ecb 0x20661c2877b07b5)) (q (w 0x12bc0f7840d08d1 0xbaa40dc27505a6 0x20763d68465089a 0x207e11d82430535) (w 0x4a438ec71d07b5 0x208e03383471043 0x1592412c0ed024d 0x81412647698ed2))) (q (q (w 0x49c3b7824c904f 0x1c7638e81268edf 0x33c3b6c76d024d 0x20ae0de87f69053) (w 0x614416c415080d 0x20c61a183da905f 0x20b22a9c55305b9 0x132a0c3c179030e)) (q (w 0x1d3c262475b8eb6 0x1592419c3d5105b 0x6f439845658aea 0x15dc2a28814837b) (w 0x14be2a3852e902b 0x15cc2ba85af0995 0x20d622082ea8ae7 0x97241bc0cf024d))))) (q (q (q (q (w 0xbc12f48398346 0x67425e483b8816 0x101a41ec419080e 0x11fa41fc419030a) (w 0xb72420c48f042a 0xc417d454d8a9a 0x21162028843880e 0x134a423c411096d)) (q (w 0x85424048498916 0x154416e484b891e 0x120c11d84a48aa3 0x1674254484d88fa) (w 0x21461a68466909f 0x9323f2c7e505b9 0xf142694853819e 0x205640a83d690ab))) (q (q (w 0x12a242bc4111089 0xcfc1ed4859881a 0x2176208846290b7 0x96242fc0670251) (w 0xf8a430c25b005a 0x58411543e382c6 0x12861fb84a08457 0x8a21f3c16307cd)) (q (w 0x57c0df422982c2 0x6460ae8190837f 0x1cd2116c1610459 0xfdc24f473587e6) (w 0x89e0b08226893f 0x1ce2112c1610449 0xfdc252473987ee 0x1d060b08740894b)))) (q (q (q (w 0x103a0d5c1570355 0xfbc24443eb87d6 0x5660ac820e881f 0xd5a107c3ed0879) (w 0xb641aa435785b2 0x5f60aa817c86ab 0xf7a17bc2d505ed 0x240c3415b82b6)) (q (w 0xf7e2728002830f 0xa1f6c4e70005 0x138c001443d89c2 0x122628a81668007) (w 0x59a270c51702cd 0x152c16e41678a32 0xb762a782dc89c7 0x141222cc58708b1))) (q (q (w 0x162c27c44e58b5a 0x13e62ba84fe89cf 0x13ea27fc5750a0d 0x151c28044fb8a8e) (w 0x14162d285788a03 0x10f222cc5a508b1 0x169c271443d8b4e 0xe2cb800289c7)) (q (w 0x1532270c59709c1 0x162427a45078b2e 0xb762c482dc89eb 0x15421efc56b07bd) (w 0x14e429145158ad6 0x146629c85268a2f 0x421f6c53907d9 0x5ac008415d82ba))))))) (q (q (q (q (q (q (w 0x58e0b1801082d7 0x420afc15f0021 0x5a4008416182c2 0x148e321801082d3) (w 0x42293c61b0021 0x195c00845398ca2 0x152e32c80108a8f 0x422a6c6530021)) (q (w 0x240bc40118b7a 0x3600681788013 0x56a007c00f02f1 0xf9a0adc3e905b6) (w 0x68439a417987e2 0xfa6098880e87cf 0x61a2a7c1411045 0x240b0418787ea))) (q (q (w 0xaa41674551801a 0x11fc1b784828ad7 0x11a40ec845086df 0x3241f6457588c6) (w 0x211a2bcc12b019a 0x1d6c1684587891a 0x162e0f782d08b13 0x10341698713095d)) (q (w 0x165e233846303de 0x169625c840104b1 0x16222d3c2050e49 0x118c234843b03de) (w 0x151416745898822 0x16f606283828b5b 0xe0a30dc02902b9 0x14542c246438186)))) (q (q (q (w 0x19c0954585841e 0x1c4429d881a8ca3 0x1d92329c50d0a12 0x125c26946578556) (w 0x1c4e22184648cb3 0x128239ac24309b1 0x81414e480f8486 0x47c04e80b89047)) (q (w 0x203c26c409d8246 0x52c3fe40b989a6 0x6660cc83ea823f 0xf3e1e783d105d5) (w 0xb3a1f5c3710ff1 0x160c10747f9829a 0x160e2098404841f 0x12a4262840d0fc5))) (q (q (w 0xc341848462898b 0x119c18984648fc7 0x218e1f0884c901f 0x972432c3e10861) (w 0x2541ab4867830a 0xc7204ac381070a 0x664256431d8656 0x138c2bf81998952)) (q (w 0x141c2b483c28aff 0x11bc04d83548787 0xc64218409b88e2 0x1d641eb45078882) (w 0x16b42bb4569859e 0x26e3f2809a8b5b 0x1d66082831b0761 0x101a3f2c42b0809))))) (q (q (q (q (w 0x47a186c40b061a 0x1cac3e9411f8552 0x8dc114472b887e 0x1d1a434c2a1053e) (w 0x15d2435c311062a 0x13122bac2df0826 0x2e2262c5ab0e22 0x104c3a340b98892)) (q (w 0x132c0f787b090db 0x15bc2a285ab05a2 0x162419f83d90aee 0xf2c1e382ea8b13) (w 0x138428f81aa8f63 0x162620885888a3f 0xef4158857307b1 0x21c622484d290df))) (q (q (w 0x97c12e82350455 0x21d61c484ba90e7 0xbaa43bc2610971 0xc2c42248798836) (w 0xe6c175487b880a 0xcb4381487d873a 0x106c251470386e2 0x1ebc26c487f85c2)) (q (w 0xaac16747af888e 0x220e15582d09103 0x221624c82790971 0x221e24c82b909ad) (w 0xa6c14f80a70451 0x4f406188188453 0xb8418984a29113 0x222e20684048947)))) (q (q (q (w 0x126c446c2790975 0xadc108829c911f 0x224e16184d89123 0x9f425e4895888e) (w 0x68c25e48978832 0x226621f841d08ca 0x223244dc02f0ff5 0xd74241488d891e)) (q (w 0x227e3bb8848913b 0x49a450c2ab0b11 0x1d5c1ed48a38182 0x229e13f84ba914b) (w 0x1202454c21f0539 0x21a455c48f0432 0x112c26a408780b2 0x16f61c885bc915b))) (q (q (w 0x19663bb865905d5 0x22be09480eb0af1 0x13162b784c50ae1 0x10fc43583eb073d) (w 0x22c605e812a8adf 0xf5a3a7c74f0991 0x11b4126459d8b3a 0x22d6067812a9167)) (q (w 0x11f2415c1051055 0xfac17548b7891a 0x15da1f5c43f10d6 0x68c234470b8e16) (w 0xb7c172839e9173 0x88e11182a09177 0x1f6245ec38f07b5 0xf6a3ecc2ab0412)))))) (q (q (q (q (q (w 0xb9405c484f909e 0x106414184bc8173 0x23062438764917f 0x118a461c0c11025) (w 0x118a462c2eb0662 0x231e22484d30962 0x232633784550cc5 0x232e13a870b07b5)) (q (w 0x19ca40ac3bd1029 0x6e415048cd84ea 0x23461f08438919f 0x132a469c1ff03d5) (w 0x6a40f444cb8562 0x235e22b866c91ab 0x1d6c44148d98cc6 0x236e0ff85be8eb7))) (q (q (w 0x237607980f507d9 0xb3a46fc1430cbd 0xa82136c2a504da 0x18ea152c29f046e) (w 0x2386335800f001a 0x7fc1ea83470b7d 0x199c1c487ad098a 0xc443a38675090e)) (q (w 0x115433787150ce2 0xc5418584570cda 0x17fc080829e87ab 0x228415182b50cba) (w 0x78c32f814d0b12 0x21f420485e10f5a 0x19ac33383d50ce6 0x115c336830b05be)))) (q (q (q (w 0x115433787470cea 0x1c7a1eac3150622 0x18741ed80c300ce 0x197c2df814d068e) (w 0x199c33287ad03fe 0xe24335887d0bc2 0x1c5c2bf44c585be 0xee41da814f068e)) (q (w 0x197c2df866708ae 0xe24334866103fe 0x19cc24383d505fa 0xc443a38675098a) (w 0x115433787150ce2 0xc5418584570cda 0x198c188831508d2 0xf5600488e085fb))) (q (q (w 0x11bc25483dd1115 0xdc41b683b0898b 0x10a42a782eb01ce 0x118c20285bf0882) (w 0x19ac40b841103fe 0x199c46482fd0712 0x198c22b866d0c3a 0xec4073854e8aff)) (q (w 0x10140ff84290b7e 0x1874333846908c6 0x1c5e33184570cda 0x11c432e842d0fe9) (w 0x56c07a83b108ce 0x14142bc80e703fe 0x1dfc2a981290b7e 0xee41a18339068e))))) (q (q (q (q (w 0x16cc3ab83d707b6 0x168c2cc85a10a26 0xdb438b840d0952 0xe7c243835f06e2) (w 0x115c46f857f0ce6 0x198c33386650c3a 0xe2433486390cc2 0x19c4464842505fa)) (q (w 0x23242bf856e8a0b 0x1c5e2a788da8aff 0x1416282857f0ce9 0x11f22bfc0670cc5) (w 0xbac3fac37306da 0x79a445c3e10a0e 0x78c3c448db8342 0x1fd4175844108ce))) (q (q (w 0x141446c83e10816 0x141646482fd0cd6 0x152471c07103d5 0x78c23248e58376) (w 0x10441cf48e78812 0xcbc193843511ce 0x19b428282fd05ca 0x1c6c32f48e788ae)) (q (w 0x12a42d0861d0eae 0x1194338840d090e 0x115c336833f10ca 0x116c3f248e983fe) (w 0x116e22b866d11d2 0xef42ff80fb0761 0x18ec24388330fcb 0xf8403780710ce2)))) (q (q (q (w 0x10d421c81e90876 0x115c336833f08b6 0x1f94450445b83fe 0x18ec30e81430cba) (w 0x8d4037865f0536 0x10ac47081e9047a 0x11940c1818d0886 0x104425c84050812)) (q (w 0x19d40ff845b0ce6 0xe243e9866706a2 0x115c33685050e06 0x239c175836d06e6) (w 0xd4222dc66b05fa 0x121c42c47e583fe 0xe6c216867308ca 0x200c02e85e103d2))) (q (q (w 0x2062419c3890252 0x1312092c33b024a 0x17841cd8673090e 0x4ac19e80c306fe) (w 0x16cc3888833024a 0x15b42b885130aae 0x7fc18b83db0aee 0x199c1a8861d0cca)) (q (w 0x19c41b987d30cea 0x116c22b866d1116 0x1c0c17e88e705d6 0xe24282833f0cd6) (w 0x496333861d11be 0xa7a18bc1ff03d1 0x494331437f8372 0x116e1f087f4824b)))))))) (q (q (q (q (q (q (q (w 0x1192262c1f903d1 0x49446445058fba 0x1f7611b84d6824b 0x1d3a3bdc77b0e35) (w 0x30c08b474f890e 0xa8c26c8674822f 0x15dc2a282d11106 0x197c32e814f07b6)) (q (w 0xd340f787850b7e 0x119419f8703064e 0x199c1c4844110ba 0x19bc22b866d0822) (w 0x20ce335866308aa 0x7b242cc8d306a1 0xc442c885d0856 0x20cc17d88450056))) (q (q (w 0x19bc09282fd0822 0x198c22b866d08aa 0x39c2a7861c9067 0xa8c32e81b9053e) (w 0x15dc2a282d11106 0x16fc1a3814f07b6 0x21660f781ff0cbe 0xe243a3867508d2)) (q (w 0x222e33184550cde 0x49417d802b0f9d 0xbf41a881ff05fa 0x60c20347cf9116) (w 0x7ac01587fa9117 0x19d43e788590806 0xbac1b883730fa6 0x49417e83890cd6)))) (q (q (q (w 0x115c33684550cde 0x199c41988bb0cc6 0xbf633583d4824b 0xbaa1eac1a10321) (w 0x116c43d866f862a 0x1cc444e445b87c2 0x123c23f47cf8c76 0x60c0f347fb8432)) (q (w 0xa7c053829a9067 0x22860ea846690b3 0x11c245dc1490bf5 0x5ec26f48df8412) (w 0x2386202840b081a 0x239e0b681f90845 0xb1a474c32706a1 0x23b60ea88eb846e))) (q (q (w 0x892477c0a302c1 0x23c6241847d0476 0x7b2479c18b04b9 0xb4247ac15f02ba) (w 0x92a47bc2a9028e 0xac20548f98412 0x166c26348fb8052 0x23f620884068b37)) (q (w 0x12e241ac7ad1069 0x8943a081770cde 0x10dc14a82248cdf 0x134c26a8329046e) (w 0xa5421b48ff888a 0xea626984d50752 0x10e414a83a309ad 0xc5425c87410756))))) (q (q (q (q (w 0x11f405488ff05d6 0x10de3fa848b08fe 0x5dc1fa83a90449 0x11fc23e80a9086e) (w 0xaf426a43a98916 0x8d41f98551088e 0x12ec3ff84b70e82 0x11fc23e80a90752)) (q (w 0xcac21c43a98916 0x33c1c144378866 0x18840a085c291ff 0x3b430349018d2a) (w 0xf5a481c67b0c4a 0x68c25c4905877a 0x154417584210f5a 0x10e43fd81b307ea))) (q (q (w 0x141c1d5866f0862 0x11fc23e80a90fea 0x19be22184328843 0x11f23fac0cf1025) (w 0x1d040d984390756 0x1ffc25d82350aa2 0x2a421084b707e6 0x151a210c47f08fa)) (q (w 0x1d06374800d0012 0x1a0c00680090c7d 0x57c0ae81e68c7f 0x186a3fdc00d0012) (w 0x186e0f481e70096 0x186a31fc00f0c7d 0x3c3fd485990b2 0x216642c829e8ff7)))) (q (q (q (w 0x18b43fd8907835a 0x2400685269213 0x242e316800f0c5a 0x19022cdc59b0955) (w 0x1a5c004800d001e 0x624069825e921b 0x11fc1b78738921f 0x114619784508e73)) (q (w 0xf62488c46508d2 0x16742564913868e 0xa840e8829c8b3b 0x8d41298286922b) (w 0xc3417d4917833a 0x246e1f0840a9233 0xa6a48ec3e1080d 0x6740f3491f847a))) (q (q (w 0xddc25049218346 0x7b40d887c286ef 0x249622588e69247 0x249e0d884470865) (w 0x24a60d687df053d 0x127a48fc235123d 0x10fc232437786ee 0x24ae1a383da893f)) (q (w 0x10e2496c48b09a9 0xfcc422492f8372 0x6e4490493185c6 0x23ec0c681ea9267) (w 0x6060c088e2926b 0x6b40db815f1216 0x1c4037815c926f 0x24de49b81e903ce)))))) (q (q (q (q (q (w 0x24e6013802d03d5 0x23ba49dc1d31215 0x97412c893d9272 0x7f40fc890a927f) (w 0x5b40b989089283 0x19ba484c1dd03b2 0x3c1f289438362 0xd424a2c2210426)) (q (w 0x68c232494785ca 0x74c0ec81e69293 0x7ac02681be9297 0x6740b68921129b) (w 0x80c485494f8346 0x66c48549518402 0x254e23184690896 0x1cd621f87350fa5))) (q (q (w 0x11924aac77709b1 0x7e440749578822 0x10040f349598896 0x11940e8866f12b7) (w 0xcb43d7879692bb 0x1ebe4ac835111d2 0x189a4afc38f109d 0x1194206884f071e)) (q (w 0xf1426984850c6a 0x18a4175814b0cb2 0x17ec31087af069a 0x25644aa82c303aa) (w 0x1ebe225862d067e 0x1dda4b0c4530c5d 0x1c2c1eb49638836 0x9842ee8621029a)))) (q (q (q (w 0x12dc25c838910fa 0x1c2e1d984990c5a 0x1ffc25e84cd1291 0x107445c4965883a) (w 0x118a4b3c62d0e06 0x1c0c4b384b9099a 0x259620e862d12ca 0x1e524b3c4530c61)) (q (w 0x122c0ce8179080e 0x25a644c87ff097a 0x25a24b0c40712c1 0x126425b4969883a) (w 0x25b63e9896692d7 0x211c317862d0eee 0x13524b7c41b0932 0x25bc4b54971887e))) (q (q (w 0x25b24b4c9691216 0x1ddc208862f0962 0x12c64b4862d0836 0x18a423481ef0e15) (w 0x118c31687030892 0x242a385c62d0e06 0x12c44b4870b12ca 0x22e645c84b88e17)) (q (w 0x122c0bc895312c1 0x254e3a386311172 0x18a40a7876307b5 0xe2431689550546) (w 0x16e43108311067e 0x254c0f7895108be 0x151443b82ce88bf 0x18840a683db0aee))))) (q (q (q (q (w 0x18a424b84d70546 0x112443e82eb0bba 0xe24316845f08ca 0x242c4a98311067e) (w 0x117e38584b112d2 0x126426b823d0971 0x117e258870b08be 0x135a24bc34f05d5)) (q (w 0x60c48544b18582 0x1c2e1f0847d091e 0x222a3b1c419080d 0xf844858877882a) (w 0x9724a9c21b0362 0x6c44854961834e 0x1254112896112cb 0xc64175835908fa))) (q (q (w 0xbe4018802f108a 0xf8431689530a4e 0xa2c396403180a6 0xc6417540318062) (w 0xbe41ae852692a7 0xc4241836f12a6 0xc61f0862d00a6 0x25861ae831b0a4d)) (q (w 0xbe44b0843f1099 0xc4219862d05c2 0x1c17d496987c2 0x149c337818692d7) (w 0xd6423e849512d6 0x25a417584330636 0xf843168031086e 0x61e0dd84388063)))) (q (q (q (w 0x7aa4b4c3e10062 0xf8447d886508ba 0xf8442282fb0806 0x13341d844038062) (w 0x11f4241884d014e 0xbe44b4852706ba 0xc4432840305c2 0x242a018c3e10c5a)) (q (w 0x10e40e98403907a 0xc2c17c896110ca 0x1336018848f07c2 0x10dc43284191275) (w 0x13341758953108a 0x123c24683e10c5a 0x1c2c20344cd8062 0x21940e9890b0832))) (q (q (w 0x2172385c03107c2 0x10dc38583270656 0x123c246862d05d6 0x250a195c3e10062) (w 0xcac185840307c2 0xc41f0848f099a 0xbe43ce88448657 0x11f423f80a90a4e)) (q (w 0xbe601883e10656 0x20fc48581b50cdd 0xf8401882f9042a 0x20f4484890a8657) (w 0x10cc21b82eb0616 0x12342478225037a 0x2c00283e10c5a 0x1084195803105f2))))))) (q (q (q (q (q (q (w 0x6f601883e10656 0xbe400289610871 0xc2e1f081bd0906 0x110417587ad1079) (w 0x242c20c84070336 0xc2c02981b510ca 0x6f423f836f091e 0xf84316803105f2)) (q (w 0x110420982ea8063 0x2a40c68526836b 0x123c0dec47d08fe 0x6f424a81b485f3) (w 0x68431681d31216 0xc438a83e10816 0x6344b0430b8376 0x6f424a8493109a))) (q (q (w 0xf84205862d05f2 0xc2c43281bb0062 0xbe63d78466837b 0x102c0d081bd12c9) (w 0x6f6018871507c2 0x242c24a835908f9 0x684316866f036a 0x10cc01887150816)) (q (w 0x136a018c3e1037a 0x17b20dec3cf0586 0x1b7a185c38f0726 0xc2e18585f70722) (w 0xcae36283990bd5 0x8ec23c80a90455 0xc2c19586d08733 0x17a41c886b28617)))) (q (q (q (w 0x100e11d82588657 0x17ca21bc755098d 0x1b7223cc6db0722 0x79a266c5f50722) (w 0x28c115404d809a 0x1cea316c25d04b2 0x1340f5470b8376 0xcce199805a809b)) (q (w 0x244425c83731069 0x6840f5473b897a 0x4c44514755834a 0x85e10b829c8f5f) (w 0x20d60c189310ff5 0xfc41f181830ff5 0xfcc1d084b6907f 0xba617183f705d2))) (q (q (w 0x1cbc2dc814f0c51 0x21960dc881e8e5f 0xc9e193832f0869 0xbaa072c0b301c9) (w 0xb941d0449d893a 0x240216fc2df1147 0x124442a49018e5e 0x154600785508923)) (q (w 0x21fa42ac1751249 0xfd40da487f85c6 0x1e8e3d1884c836b 0x6f2426c3911111) (w 0x5d440e41bd82ea 0x22260ba88e6903b 0x1b600184f700d9 0x11fa27bc6830c7d))))) (q (q (q (q (w 0x21ca31fc36f094a 0xad43d946838312 0x1c541f0884291cf 0x1b0c1a385d89087) (w 0x16dc1a386069213 0x1340e981be924b 0x228c1a8493b83ce 0xfcc1fa84649147)) (q (w 0x1b0c17986f692a7 0x25961ed862892c3 0x7740e887611111 0x62c0bf842292d3) (w 0x24340d7816892d7 0x186a4b6c2150442 0x2b4391405180a2 0x25be20884b8815b))) (q (q (w 0x96a4b9c2430971 0x23d24bac4b90476 0x3c2a54977801e 0x25e63768009001a) (w 0x1b4a48cc9190815 0x21624bdc6cf090e 0x112c17c497d8372 0x25fe0d881e685f3)) (q (w 0x11924c0c35b0761 0x112c26c49838856 0x112c1bb88ac930b 0x34007816286ef) (w 0x1542456c3f10012 0x3c0ae49878422 0x3ac07483ec9313 0x814151829a81d3)))) (q (q (q (w 0xa4013825c81d7 0xc4c18884bc9317 0x263e0c481ec931b 0x261a4c8c18b04b1) (w 0x264e12d825d030a 0x186a3a7c74f07ad 0x31426f49958206 0x93226fc26b0726)) (q (w 0x10dc23849978412 0x247c49088ac886f 0x9e413e88ac9333 0x267615c829c9337) (w 0x17bc006800f0bbd 0x135a2efc5ef0012 0xe2c39145ef9022 0x34004854c8e47))) (q (q (w 0x9722a6c6e5001e 0x57a372c27b02fe 0x18fa408c00f0012 0x24323463f915a) (w 0x191e35c800f001a 0xbaa4cfc48b0971 0x6a40f349a1869a 0x3042f549a382f6)) (q (w 0x2432749a5819e 0x16a4d3c00d001e 0x11e091811d008e 0x1401481bf03d1) (w 0x187c061867c8247 0x30c33249a98bc6 0x172a4d2c9a50bc2 0x424d5c139027a)))))) (q (q (q (q (q (w 0x1b5c4d34011801a 0x3c00485388daf 0x1d0229cc6e3001a 0x33c1274741801e) (w 0x26b60678770934f 0x26be133813b059d 0xa3414780430355 0x103c28c85949363)) (q (w 0x21d20acc23102b2 0x146626483d7090a 0x16561fb83f3096d 0x21d614082830c8d) (w 0x1fba4d9c21f0901 0x62c4a547ef82e6 0x1b4418588ca936b 0x1aca465c5eb0d8a))) (q (q (w 0x26e636689b788aa 0x14524ddc3f90f41 0x9d43fc49bd876a 0x26fe0ee88588ff3) (w 0x27060fb81fb0c95 0x270e1dc83b50aa5 0x20c24e2c31b0871 0xee44de4831872e)) (q (w 0x271e10a864a937b 0x27260c780d304b9 0x5f24e5c46b0c59 0x23e401089b102ca) (w 0x14c429489970412 0x1b3c4bd88de82cb 0x237e0dd81e882fb 0xc6c037805711c9)))) (q (q (q (w 0x1bc3d248e581fe 0x26c647d89188f4b 0x1b2a4e6c3e10f41 0x274636689cf88a6) (w 0x7aa4e9c4530d99 0x26a4c5c98b0312 0xe541cb83b90b66 0xb3c46087b30a76)) (q (w 0x1b344e6847e8137 0x275607a84dc872b 0x1c6c19f844108cd 0x7bc25d838910fa) (w 0x50c3a282d10ee6 0x17ac29a87570d92 0xa34298853b135e 0x275e33286930556))) (q (q (w 0x199436782090d8a 0x7409549d98d9a 0xa4446e80cb049e 0x270c28485290a62) (w 0xb3c3d983970a76 0x1a9436887730eca 0xaac33286490d8e 0x1d8a4edc6930286)) (q (w 0x1e843b1c3e10306 0x12144ed848f0c96 0x1b340d881a9072a 0xee4270820e872b) (w 0x121426384c90396 0x14ec2d489d705a2 0x14c4130826504c6 0x1b3c104828d0e8a))))) (q (q (q (q (w 0x19243638143072a 0x6a434982ab0cca 0x83e31386c50d9a 0xe564ab81d31221) (w 0x83e33e89b7041d 0x13860fe81f90c95 0x151423481ef0e6d 0x131c38a85b10612)) (q (w 0xdbc24282eb036a 0xf8421d844108fe 0x1b243d082ab0f12 0x192a4ebc6930ee6) (w 0x1d8c210848f0886 0x275c3d0878907c2 0x23742be49d78d9a 0xa3c0be802102b6))) (q (q (w 0x14c42d98733132e 0x130432486a50a52 0x5f636782090556 0xd9c18283230b09) (w 0x12ac29b84c70396 0x16642d48737095a 0x1dcc4bd817d0a76 0x130436386a50da2)) (q (w 0x199436786930556 0x157c1aa847282fb 0x31c20388dd07ba 0x265c147817b0042) (w 0x14a429885b30496 0x162416783b50a76 0x104410482ab0286 0x1b3c32486a50d8a)))) (q (q (q (w 0x147429081648397 0x1e820b2c04307be 0xc6421a41cb8396 0x12f443e83238882) (w 0x99c2f586c90822 0xfe40be81cb04c2 0x199436686930f42 0x26dc4eb862702fb)) (q (w 0x12f20e5c67d041e 0x840b2420f90f6 0x23e4147828d0122 0x14ec2948531132e) (w 0x942010c209059e 0x115c010416582f6 0x61c3a9402188aa 0x17446a41878756))) (q (q (w 0x7aa148c1290522 0x1d74096435580ba 0xd9e229878e825b 0xed418388dd0aa5) (w 0xf6c04080cb0772 0x19c1a3874d07b2 0x54436285c90d66 0x199432486c70d4a)) (q (w 0x150c3ab854109ce 0x182434982ab05a2 0xc3c072430781da 0x21ec38a8843046a) (w 0x7e40fe845d0c96 0x1154366878907c2 0x6a418386b30f42 0xa3c0768609051a))))))))) (q (q (q (q (q (q (q (q (w 0x7bc168853b0a62 0x39610286930556 0x2694183c2670499 0x14ec29480e50bd6) (w 0xaac102866505a2 0x1722072c1ef0d26 0x394187c13f03fe 0x39633e81cb0d26)) (q (w 0x3940d489b702f9 0xb4429d8531051a 0x72c10281ef061e 0x189c33e86930556) (w 0x86c0c388f081cb 0x250c49a8919106a 0x1e8422a86cd07c2 0x1aca0c3c1cb0d66))) (q (q (w 0x1f5c4d7421b80ce 0x19942f589a504ce 0x14760a186c4861f 0x2762072c0e5030d) (w 0x8ec11a817d0352 0x72c0728227136e 0x1372072c6270cfa 0xc042a4417d8196)) (q (w 0xfc1b5808b0036 0xf5c1ec84c90642 0x4440878129024e 0x13fc27687570b52) (w 0xef414785350a62 0x192a00dc2b101da 0xa42045c2c10586 0x127a087c5090a62)))) (q (q (q (w 0x10fc4dc4187882a 0x1b4a148c4d50397 0xf3a0e5c0e50396 0x112c26c8301901e) (w 0x1b2a1b5c6c90643 0x1b3449d84530306 0x12143df4521887e 0x124c1e684d68a6f)) (q (w 0x7f404581f90c96 0x119420a87a08a83 0x72c26a45218a42 0x22c1b5864b0926) (w 0x1b4c2a0836b8a42 0x86c2e4452181ca 0x1424094862703fe 0x1a4c15482d10a76))) (q (q (w 0x7bc313860901da 0x14ea10dc67d0a42 0x203c3bb410f821e 0xf5601483d48a83) (w 0x10fc3e9832d08cd 0x104425d83e310fa 0x1dcc4cf848b0f0e 0xb3a196c6c904c2)) (q (w 0x394369832d021e 0x19f430480ed0552 0xe8c240410f8d26 0x148410d810e865b) (w 0x7f4045410f8c4e 0x1f04368421b8da6 0x86c26b84850916 0xb4c29f8711079a))))) (q (q (q (q (w 0x7bc13386d30d8a 0x14243d7421b8cca 0xaa407682cb0a76 0x189c0f7821b0c12) (w 0x1b4a10dc66504ce 0x17ac10d80e506d6 0x19f40728693021e 0x142429d89ae8437)) (q (w 0x182415480ed0f5e 0x19f408785eb0436 0x43e31386930cca 0x684365849f13a5) (w 0x1cd4325421b8306 0x7e422a86cd03fa 0x255a165c6d30d66 0x11543b986cd087e))) (q (q (w 0x1a9435987a10042 0x1a4c07286d30c92 0x8633e86cf0cca 0x13621b5c0b3048d) (w 0x39436981cb8396 0x12f2290c0210546 0x112420e857d90fa 0xb2c29045858506)) (q (w 0x1a4a290c10f01ca 0x112443e45898b16 0x112636484d30976 0x13622c5c0e50da6) (w 0x126432581d103a6 0x7ac10d81e90b16 0x192a10dc0e50da6 0x1b242c2858b8896)))) (q (q (q (w 0x1dcc02e821a8b0b 0x1624167812904c2 0x14d427685310a76 0x19943678209051e) (w 0x1a4c30482a901da 0x268c146421b8cfa 0x14ec29485310e66 0x19f43688773059e)) (q (w 0x162610286930cca 0x212426b82c10b09 0x1b4c01085890916 0x122c224402181ca) (w 0x14ec16782610ee6 0x86c076828f0a62 0x19f416580210c12 0x189c34980e50da6))) (q (q (w 0xcca010c521040a 0x47409084db02a2 0x29c04f81730476 0x86e11682270016) (w 0x4840a881df0665 0x2c053809f023a 0x136423b839911e2 0xaa4304821b09ae)) (q (w 0x19f429080210546 0x8634980e50da6 0x814104810f0d9d 0x189a087c6650cfa) (w 0xa8c0e5421b861e 0x39436980210436 0x1d0a010c10f0d26 0xfc26e41cb81da)))))) (q (q (q (q (q (w 0x209409480c70196 0x4440e4848901da 0xa3c29a84ff09da 0xb44167826504c6) (w 0x199432486c70d4a 0x72c07683b30d26 0xfe31383cd0c12 0xfc15483cd0c11)) (q (w 0x19f408780210d26 0x189c28e80e50da6 0x122c26b40218d26 0x69c24f894e807f) (w 0x2172087c58b01cb 0x131c38d843b067e 0x25bc25e84850712 0x211a088c6cb0f1e))) (q (q (w 0x131c38d84850712 0x255c234843b067e 0x20720e4c6cb0f1e 0x25bc39d84bd06e6) (w 0x1b2c364878f12ae 0x1eb419882ea8397 0x1c443df421b88ce 0xb2e07989d4845b)) (q (w 0xea2063c0c702f9 0x14dc203417d87c2 0x1f82187c3e108fe 0x2a411243339016) (w 0x89621f84668153 0x86a1ccc9a50c4d 0x62c187421b86e2 0x1e4a1d4c0210f42)))) (q (q (q (w 0x1e840c583e11362 0xea410287450352 0x50c167853f0e22 0x8433e86c50556) (w 0x1b4c31386d11372 0x109c1fd815a8753 0x26f426384ab0af6 0x14fc1cb85ab0e22)) (q (w 0x1ecc460809b0a7a 0x1b3c3138143059e 0x1b1c33e86c50556 0x1b4c1d4897b0d4a) (w 0xf8448c409b8da2 0x23cc36680d302b7 0x1acc3d084550316 0x9d42f582610042))) (q (q (w 0x10da1d4c09b0da2 0x6ec1ee84350876 0x814477831b1232 0x23cc4c886cd01a6) (w 0x1acc3d084550316 0x1b3c33e82ab0042 0x9d42f583a912f6 0x1b4c368809b04c2)) (q (w 0x9e413e864a8137 0xfee0d884348753 0x109e0e781d90869 0x119c234844d10f1) (w 0xd361a684968893 0x26ec08844498892 0x14f42a185ab0eae 0x7bc0fc82d10752))))) (q (q (q (q (w 0x19f436982ab0d8a 0x722088c0210136 0x150c2d587571376 0x72615586c50a7a) (w 0xb3c13089bb0395 0x1b4c15581110392 0x26e313809b0cfa 0x23cc12c804d1279)) (q (w 0x26c34941118316 0x7260a186268137 0x26e36286930136 0xc3c4a181a7138d) (w 0x1e840c583e10e92 0x984368853f0e22 0xc0430441cb8042 0xa8c15481ef09b2))) (q (q (w 0x10fc0e582cf05a6 0x26e4130867d0d92 0xddc0fc89688397 0xc0613b827b0c96) (w 0x12140f7854109a5 0x165c19f87191196 0x1b2421f83010616 0x98436880210d8a)) (q (w 0x24fa0e5c1cb1372 0xcb2180c96b0e16 0x1cd401082150926 0x1d5c48986b2861f) (w 0xcb636282d10a86 0x9641f281e30f99 0xa8c26a823b1322 0x1cd41d9830f065a)))) (q (q (q (w 0x7f40ff864b0b92 0x10fc18081ef03f2 0x72c4dc80210d92 0xc0611e84d48397) (w 0xc02072c1fd01c9 0x13449f4301847e 0x26c0e58692861f 0xf641d985ee8397)) (q (w 0xaa416785430eae 0x12cc19f81bd0c12 0x43c2328467101e 0x98413c83a909c2) (w 0x1822087c0210cfa 0xecc1e78389023e 0x126439a841b0976 0x1b240f784e1110a))) (q (q (w 0x196208fc0210cfa 0x146c1f281bd8a0e 0x96c05e871d0712 0x1d4c304894501da) (w 0x24fc4aa81890116 0x1c2c407833f083a 0x47c0888225093e 0x8433e86c9087e)) (q (w 0xd9c442408b821e 0x47e366802109c2 0x1b3408f8111139d 0x189c08780210116) (w 0x26c34986c50396 0x26e06887528117 0x11a2087c3b30fa5 0x22a08fc413069e))))))) (q (q (q (q (q (q (w 0x22e34986c50392 0x72e11b823d04b1 0x1192196c17f0c59 0x1154360434f8e76) (w 0x9a416743678df6 0x1be422a86be8753 0x1a4422a869a889b 0xb3c26184ac88ef)) (q (w 0x6b448844978b32 0x130e1a386c08967 0xf6a26dc0670d81 0x57412f44ff9212) (w 0x261c0078009001a 0xf641c784c28a3b 0x140c07b44c387ae 0x1bc18b40038006))) (q (q (w 0x7740e9829e81ef 0x140e3828128862f 0x15b428585ab0a31 0xb641c345198a12) (w 0x5ec0f5452185aa 0x12f2298c1ef00ba 0x7cc1694537883a 0x161615a86068af7)) (q (w 0x80e101841d069d 0xc63cb80310f29 0x6e414f88eb0541 0x162e19c83da8b13) (w 0x255a2d4c3bd0bf5 0x206232cc1dd03aa 0xbbe177838d0686 0x5921a1c1ff102d)))) (q (q (q (w 0x175a0b2c50d09d6 0x130e26183d7071e 0x1be630a89251179 0xef438089091179) (w 0x1022261c4c30df2 0xc541d046f98832 0x1c2e25d84b906e2 0x1cce0d681f703d1)) (q (w 0x178239bc06f03d1 0x179239dc7c5119a 0x17ca3a1c7c50fd6 0x3142ee474588aa) (w 0x6cc3374749934a 0x1e3e00688108cdf 0x1ebe24c82810975 0x147237dc43f0df5))) (q (q (w 0x1ece12d827b04ee 0x1d023dfc59f1169 0x1e3c21947c18dd2 0xaf44c247c5915a) (w 0x14c216831c8faf 0xc7618d843480a7 0x3421ac15d04b1 0xedc2a947e18012)) (q (w 0x261c3d947eb8776 0xe3c13485688f67 0x204610a83e48ad3 0x269a40ec4110979) (w 0x8043e247678ece 0xb4a41ac43f044a 0x10ca3b3c1430ece 0x4218bc3170366))))) (q (q (q (q (w 0x1542008c009001e 0xa8c0f048798476 0xf1c05a811a83c3 0xf4422784d8816b) (w 0x68431643c78586 0x1f821e8c4bd0a36 0x58421a444f8aa2 0x1f8607f80fb086b)) (q (w 0x264a442c41508d1 0x219a465c7b304f6 0xa0c29b486784f6 0xa0424784ba8a6f) (w 0x21462208850919b 0x2356134838f095d 0x89421f831312a9 0x1e063c08313893e))) (q (q (w 0x23ae15d82b71215 0x1b02477c2b70c95 0x80a478c66304d2 0x2a423f42038f52) (w 0x77421940a988fa 0x244e1a983b091f3 0x180a49dc3a509b1 0x3f4320493d826e)) (q (w 0x73e0e7878e927f 0x251609b81410b6d 0x11fe11b824308fd 0x113a31fc5510c7d) (w 0x22ec2dc444f801e 0x4dc41248bb928a 0x4ce099860a928b 0x96443080d102b9)))) (q (q (q (w 0x4f42f2494f84b6 0x5342ee49698286 0x173c008496b8286 0x17a448188028023) (w 0x26161de86148b9f 0x264e30383bd0d85 0x3524c2c9850e01 0x17c2430c25b10c2)) (q (w 0x18fc3a049a38722 0x1b444bd84c88c7f 0x15443c347418da6 0x3400489888f0f) (w 0x26ee11d822a9313 0x101a403c0d1100d 0xef449249c7834a 0x11e436649cf9212))) (q (q (w 0x1d26124874888f3 0x108a4bac27912e9 0xb8c251442392a6 0xdde0b983768947) (w 0x80a1e8c27d07a1 0x4dc00d420382da 0x11260ba84488037 0xd3a190c1750641)) (q (w 0xf8423e434f92a6 0xc4618884a293a7 0x86a1e8c16f07a1 0x804224421b92a6) (w 0x128e0a588148893 0x251a190c2c30641 0x584150481585c2 0x74e0e9878e928f)))))) (q (q (q (q (q (w 0x1ddc26b80b90939 0x30c412417782ee 0x275629086a4893b 0x34007815d1231) (w 0x8740b0400f8012 0x19f41c7867e93af 0x1b6422b86b48cfb 0x276e22b86c293b3)) (q (w 0x19c4eec4570ba1 0x172c099862893bf 0x127431741339176 0x1b2c34285f10c1e) (w 0x1b841c786d2893b 0x1d5c09589649177 0x16862d185a10a26 0xa3a196c16f0659))) (q (q (w 0x2786158896581da 0x1bda4f1c4550d75 0x25340f349db93b6 0x25e41c786d6929b) (w 0x17c1f649e58c96 0x173c312405f8fd6 0x19f633e868a8b9f 0x237a3f5c17f0099)) (q (w 0x25ac31048df80de 0x3e449f49e792d2 0x24fe31081370c06 0x27a6058815101bd) (w 0x271249ec93d0c41 0x87415049c58376 0x50c2fd49eb8372 0x18920a5c93d0296)))) (q (q (q (w 0x18ba49ec6910286 0x149a4f6c6990286 0x24fc07c89ef8286 0x27bc320493f8296) (w 0x27a601d89e893df 0x1af244ec2211139 0x1bc235ec45308ae 0x251a35ec6bd13c6)) (q (w 0x15ea4a3c9eb0372 0x114c4f1427384e6 0x1a1422b867a88a7 0x1fae0fe87ea8af7) (w 0x1afa4f1c4570bd1 0x79a4f8c6f308ae 0x22224f9c1fd02fe 0x13442a049f58886))) (q (q (w 0x8ee11d87dc8a83 0x1f7635083bd0c05 0x18ba3a7c2b10e9d 0x54c023496792ce) (w 0x52c07e893e93ef 0x22401e89a081fb 0x15c0378049016a 0x1b0201ec1ff01ee)) (q (w 0xa3a024c6f508ae 0x150c29a82cf0b4e 0x2260db82a080af 0x14d61f983f508c5) (w 0x1a1a1ccc7490731 0x197a2d3c67b08aa 0x115436146878e86 0x19c2db46fd8dfa))))) (q (q (q (q (w 0x1d2603385d88e87 0x1a6a49ec93d0d69 0x1a6e22a86db0286 0x1ad4348814f0b8d) (w 0x53e0a785d2927f 0x18822e9c4550db5 0x4c630185e50262 0x1cfa4d0c13b0bb5)) (q (w 0x9ac470473f80ce 0x53e0a786da93f3 0x217a36dc48f108d 0x26824fdc3470a56) (w 0x4d431449a1826a 0x27f60a586950c16 0x47a2e9c5d30d69 0x10fc407411f83fe))) (q (q (w 0x9be137848893ff 0x26842ee81450bf5 0x161436141318262 0x8640d68550828b) (w 0x4aa244c29f053a 0x14bc12782d30a62 0x238a298c5450a26 0x60c37c4585831a)) (q (w 0x238e0db815e8df3 0x21624d0c1a503cd 0x280616781ef0546 0xca619883290f09) (w 0x18d2198ca0105a5 0x1872500c6df0286 0x1e1a501c6670286 0x1c343124787915a)))) (q (q (q (w 0x8143dc4a058d22 0x62c479825f04c2 0x261c48f825a8f73 0x248412e451d8a3a) (w 0x263a28ec51d02fe 0xe6430e498f804e 0x167c1c34399934a 0x198c3fa8624934b)) (q (w 0x1fd43364a078d66 0x6423fac6cb0c5e 0x8243fa41918052 0x7a2342c66d0d0a) (w 0xa121eac1e707aa 0x100c25d47f5847e 0x6c40bc4a0984f2 0x7dc2c281e71232))) (q (q (w 0x3b428188f69417 0x28360a1869c8a07 0x4a20efc1df0241 0x68c1964a0f81da) (w 0x9e4201896e9423 0x1400580d48807 0xd8c04c854881ab 0xda404685488133)) (q (w 0x152622588a086d3 0x228642e81d9102d 0x49a509c44312ad 0x23605f80db011a) (w 0x1f02028c00b00a1 0x75449d40bf84ee 0x1cca223c447084e 0xd4c4d9493b80de)))))))) (q (q (q (q (q (q (q (w 0x87405082a09367 0x26ce24289b2843b 0x96a50ac18b0815 0x63c41d4a1784ee) (w 0xbcc20486d8831f 0x107445c483b85da 0x286643e85369173 0x286e04588870c95)) (q (w 0x25da50ec41110f5 0x13124bbc00d0012 0x1412262c9770362 0xa043c7450583f2) (w 0x247c1144a1f8506 0x288e18a84b89443 0x1902343c73b0d0d 0x106c234473b8142))) (q (q (w 0x6f621f81bc944b 0x5e2449c44b1125 0x10743c6883d1132 0x112c0fc89569133) (w 0x211c24c88990c8e 0x5ac1ad837c9133 0x15ac30542418482 0x12fa513c6950cfe)) (q (w 0x25524a4c41d1292 0x258c2694955887e 0x250c35e44d3896e 0x241e0fc890692c7) (w 0x1ae41f2848b09a5 0x134e44c86bd087e 0x6f4180841b097d 0x10fc35c89490c8e)))) (q (q (q (w 0x10740fe849e837b 0x258c0de84990c8e 0x6f644c86bd09a6 0x9f4187c17f061d) (w 0xcc60dc8330897f 0x101642283090809 0x232a269c1b10f1d 0x23c434846b981a2)) (q (w 0x190e1c98642908b 0x200a44cc2090cc5 0x144c167870f0276 0x2812387c13b0a8a) (w 0x79c061813b03de 0x62c34885e900ba 0x984312827f0f26 0xc3412984bc9197))) (q (q (w 0x8dc2404253882e 0x6c447c48f18486 0x176c061865091f3 0x97444d84bc9293) (w 0x1186230895a9137 0xf04182820b0fcd 0x12ac238846f077e 0x1b3c4bd87411182)) (q (w 0x1b4c36886a50d8e 0x14f42d5853b0b66 0xa8c166853f0e22 0x18240a389cd03de) (w 0x6e414d82b70572 0x7fc2e4869307ba 0xf64362414789c2 0x1004389864a8417))))) (q (q (q (q (w 0x6e427081e71066 0x1b140e48692859b 0xc1615d88ee8393 0x46a1dfc1b913a1) (w 0xb34219411b8162 0x11543668443035a 0xf0635981730f42 0x216a237c23d12e5)) (q (w 0x286c3c688b90712 0x12ae0e487d70916 0x12f22d9c02b05f5 0x241a389c4b70fea) (w 0x26744e047418cb2 0x39c102817b03d6 0x49c126824f00ba 0x72428485290256))) (q (q (w 0xa741d68482849b 0x20ca3ebc21908fe 0x79a3f3c183138e 0x1e120c8c1e90322) (w 0x13523fac4450632 0x1f3226ac2b9103e 0x844dc885b8372 0x104443d884691df)) (q (w 0x21fc42b495b8da2 0x256c10786d1096a 0x83e368841111de 0x16ac12580eb098d) (w 0xb4c29d853d0a52 0x5ec0f786930ee6 0x19940e4840708d2 0x840dc84330876)))) (q (q (q (w 0xa8c3b9859a81d7 0x84206845d10b2 0x3aa125c43b094e 0x6e4219824b080a) (w 0x2442075c4a70042 0x11a2125c465137e 0x3ac4dc44b5880a 0x23bc107897b0da6)) (q (w 0x13c40a340eb8f42 0x7bc349877305a6 0x841ee86650392 0x8dc4ca88ce841f) (w 0x1b3c4bd820f10b2 0x247c40f896f0da2 0x5e40dc83e5059a 0x1352107c02101d6))) (q (q (w 0xb340dc820f087e 0x84075817907ca 0x83e08083b081d7 0x26e2116c22d0a7d) (w 0x135642c82cd8372 0x3ac148849309c2 0x1c0c45c42918042 0x16b425544f18ffe)) (q (w 0x267c27882610d8a 0x1a4c36481c9083a 0x4ac06580e88957 0x31c12640cb8252) (w 0x32c03380690b92 0x154c3bf86270d66 0xf6c1dd83b7072e 0x1a9432486c707b2)))))) (q (q (q (q (q (w 0xdba063c5090392 0xf541f182eb052a 0x32e2348885083e 0x32c19f80c70d89) (w 0x182407586c90cca 0x8415c84e1057e 0x150c3ab853b0da2 0x7241518773059e)) (q (w 0x12ac3e988710d26 0x31e151802101d6 0x1344233833f0415 0x150c3ab80c70766) (w 0x7242558773059e 0x1384151869301d6 0xb3a063c0210572 0x1b443b98465045a))) (q (q (w 0x31c242848b099e 0xa8c15c864b09c2 0x3ac0e480210522 0xaf448340c78d26) (w 0x1b12063c021018e 0x1dcc25d8389120a 0x32e06386d30392 0x1e1401083af119d)) (q (w 0x31c0c8845d11da 0xc144db86cd0372 0x11fc16340e98042 0xc1407483e111f2) (w 0x1b3401080c701d6 0x7f446d40e9936e 0x26dc36681b901d2 0x135401040e98042)))) (q (q (q (w 0xb3414d420b81d2 0x3a410584e10432 0x26e2074c02101d6 0x13843eb80eb07c2) (w 0x51a105c02101d6 0x3a4332847f08de 0x3ac4db86cd0432 0xb442a187570196)) (q (w 0x72434981ef0546 0x8415b86090486 0xa6a065c4e1047a 0x86410580cb077e) (w 0x32e01080eb09c2 0x92a0a3c3e10809 0x51c3d0420b8966 0x3a406584690416))) (q (q (w 0x8601080eb018e 0x1e440f5880b0b65 0x1fea063c7fb107e 0x154a065c2bb056e) (w 0x206a074c38b071a 0xf6a075c53b0b32 0x8cc3de41478722 0x36c0ca8013038e)) (q (w 0x4ac06e82d3011a 0x7c40f9826e838f 0x1dfa105c2d1059e 0xb3a116c3490696) (w 0x1c1c16741c7838e 0x1a7c09a86148467 0x9364b486948497 0x9be0b6844b0845))))) (q (q (q (q (w 0xd2148c1fd1065 0x1da44cb4035832a 0xc1606282cd870a 0x4b64f080ed0259) (w 0xd5a1cbc3eb0379 0xd861c2838706c2 0x20721c3c33b0709 0x9a42fa86ff10fa)) (q (w 0xefe374826104ce 0xfae11281a50e8d 0x6e40f4819b0e4d 0x26e069809a883f) (w 0x12ae133813b1185 0x20e071808301c1 0x22d2259c5610b79 0x86a267c0cf134a))) (q (q (w 0x7e42a8421b8e06 0x8444f981e709a3 0x263c0fe81ce89ab 0x1ea44eb82111316) (w 0x4ec12644f184aa 0x279c2f686290a7b 0x16ae1c885b48b37 0x13522d6c3ed01d1)) (q (w 0x9543d485b3836e 0x1af212ac25709e2 0x13c61f282578f9a 0xb8c17383510a69) (w 0x62c39e86bc86a3 0x3dc1a885b30a3a 0xba20dbc255036e 0x10ca174c7a904fe)))) (q (q (q (w 0x85450b43518372 0x185c50786368a6b 0xe6c14245b38d1a 0x1124246858712de) (w 0x1e3a224c16d02e6 0x248a2c3c19d0f6a 0x62c48c800511f6 0xdcc3d683a08b93)) (q (w 0xe121b9c96f103a 0x2532062c391018a 0x972304c7fb02fe 0x22b4377425584aa) (w 0x87c3fb81d10b0e 0x97c454823d033a 0x265212ec21f04b6 0x634186425f8532))) (q (q (w 0xc361c783d68533 0x9622c3c1ff08d1 0x1074234425584aa 0x74e1fa81d2883b) (w 0x201a29ec0d90a79 0xf2405c461784ee 0x5c60b88a188173 0x20d210dc9530435)) (q (w 0x5044fd43c987d6 0x55e0ab851e8c93 0x90209ac1350a05 0xb6404c42418486) (w 0x3fc0a8803c8133 0x3fe3848128807b 0x90e00180411169 0x1142281c411069d))))))) (q (q (q (q (q (q (w 0x11264ab88170892 0x22b2228c38f0b39 0x22228fc2bd0572 0x1f5430e4089820a) (w 0x147e28f84d68c97 0x242a1aac1ef06a9 0x18da332c01100ce 0x196428146c78e92)) (q (w 0x8ee11d85508a07 0x642364c9ed0db1 0x66c41c46cd8362 0x1f0c0d781ec8337) (w 0x1c00580728ddf 0x1c26500869e8e0f 0x1cca325c64b0c69 0x245407e890100e2))) (q (q (w 0xfc0ee884881fb 0x1d2613488808e8f 0x6023b4c1f711bd 0x14ec198477383f6) (w 0x26ac32885ca8f0b 0x180415a868c8f23 0x124c258468d8f32 0x13460fe84d08963)) (q (w 0x10e23adc2ab0eb5 0x137a0e9c43103a6 0x10d21fec3fd07fe 0xffe13b86170e52) (w 0x10c633680cf0c5d 0x10d61b887031189 0x74a21cc68d0ced 0x107226fc3e1107a)))) (q (q (q (w 0x2104210441d83fa 0x70c0ab4617891e 0x10e147828d0086 0x1e5a0abc1fd061d) (w 0x248406f430f92fa 0x37e051809f052a 0xc3a14ac8cf0f2d 0xafe4a889fd057e)) (q (w 0xc3a07cc0f90529 0x37c07c429592a2 0xec0b68295058e 0xafc0978951126e) (w 0x1cb441987948077 0x23ac4a887970516 0x25f206fc131056e 0x37c07cc79703fe))) (q (q (w 0x37c0b7803a81bf 0x27f447580f88077 0xe4043403b8076 0xc4319403980e2) (w 0x21e0fb890c8063 0x37e2a684550c8d 0x3e622581f908cd 0x181a098c48b0ffd)) (q (w 0x1740f442958f96 0x7f40638468857f 0x5bc35e84151116 0xe4c07540c782da) (w 0xc3e13f89c8858f 0x158c1c283350e35 0x1536284856d0a1a 0x119423384610865))))) (q (q (q (q (w 0x18be37287b288c3 0x205a38dc46b10fd 0x19fa197c957065e 0x182c3148695026a) (w 0x165411e8786826b 0xfe01f851b0262 0xc8a098c30306d1 0x1cc446743698376)) (q (w 0x15e62bc80e88b2b 0x1cc201fc747007d 0xad430741818302 0x1dac11d42b58dee) (w 0x1bde1c783808477 0x1b623b5c5450661 0x1e1e36586f5117a 0x782003c0070d05))) (q (q (w 0x78616982cf03de 0x159c2b08545092d 0x1e0698006892f 0x1a0e4c488ad11f9) (w 0xb2a3ccc9a30db1 0xb2e095812700c6 0x1c9a3d4c8d50ce1 0xc9a016c02d004e)) (q (w 0x1104197885d03c6 0x15f6140857c864f 0x6e448f881f0971 0x96e13f825a8f67) (w 0x118205fc27b017d 0x6c437987bd8886 0x1f0e35f844d08ae 0x8dc3e047cb83f2)))) (q (q (q (w 0x1f360dc88cf1066 0x4ac2a183391149 0xe3c134854d059e 0x1a7433886ff019e) (w 0x8f416081110a06 0x1f5615184570de6 0x1f543e081870589 0x1f3434480ed0c26)) (q (w 0x1b3c22687cb01ce 0x115c37986dd141a 0x10544c142c58d7e 0x1a7220ac8770522) (w 0x12bc13081110f52 0xe3c1ed85710e22 0x255c19f840d0dfe 0x26023d4c46708ca))) (q (q (w 0x12d420981b50f62 0x14c21589350a8e 0x1a72029c6e90376 0x1434275824f077e) (w 0x62c33880cf116a 0x14c0f382bf02f6 0x3b430987a90882 0x1bcc162897d0d12)) (q (w 0x1b743678457141a 0x14e07386bf089a 0x17d433880bf11e5 0x2fe05e80c3019e) (w 0x6d635f86cf0ca2 0x65c19281cd0e45 0xbbc3a6870d07b2 0x15b4040807f07b6)))))) (q (q (q (q (q (w 0x19c1a380bf09ce 0x1b74367850f0a12 0x4fc11781b50d7e 0x7f42ea869d0f82) (w 0x1b9c356865503fe 0x27c402981ef0f96 0x1bfc140881c80a7 0x2061c484cd071e)) (q (w 0x2043b683350e39 0x14c05f84150f82 0x1afc3e1844d13e2 0x2fe36e86cf141a) (w 0x14c2a780810d9d 0x1f040ff85d513e2 0x1b7405f81f903fa 0x104420240538d7e))) (q (q (w 0x7f420a40819142 0x65e11a8774817f 0xe52029c0530c65 0xdec0ef41b58822) (w 0xed411683da839b 0xaac2a187fd0eae 0x7544cc42c59106 0xdee202881685df)) (q (w 0xf521b0c55f06c1 0x247c486439588ba 0x135414881f91322 0xefe0c581e70d2e) (w 0x79c4c882ef0535 0x6e41df42ef8316 0xf56025873a877f 0x109c486827701a9)))) (q (q (q (w 0x24840c581e70eea 0x19043c9804f1322 0x11360ff80728857 0x1e4c0f3842b0016) (w 0x1c7c186400b8316 0xec41d986950b36 0x24644cd842f0d3e 0x1a4c0d880bd1322)) (q (w 0x34405080a50316 0x2c0dd86210c82 0x28602e800b8eea 0x1a4403381ff0b85) (w 0x188405081eb0016 0x4e4095400b8316 0xe140ff833b0b86 0x168c2cc85130ac2))) (q (q (w 0x1a4434f8393095e 0x1794349840d1336 0x248c204840b0c42 0x24e4017802701a6) (w 0x2f4130800b000a 0xefc0c587751322 0x12a419a85a0800b 0x19c09c8487022e)) (q (w 0x7fc4b885c30d42 0x1a44204840d0186 0x190411b8939005e 0x62c4dd822b10e6) (w 0x1a4c1df8053000a 0xbb429e81168017 0x69c0f5837900ba 0x28c31682890336))))) (q (q (q (q (w 0x141df818b0426 0x354005402f81b2 0xefc0c5802f10e6 0x188425380d90d26) (w 0x6c426881e68017 0x18b413e802f921a 0x140c586970426 0x286005869f077e)) (q (w 0x1a7c05084030455 0xefc002818b0016 0x282444b802e8017 0x2c1c483930d3e) (w 0x1a4c002818b0d2e 0x1a5c10984d08017 0x4bc328402f800a 0x180c2c881190a26))) (q (q (w 0xf74243812d08e2 0x1142e1869f0d42 0x1a4448c805d07aa 0x1e4c0ff840312e2) (w 0x8e405e81bb0c42 0x8ac4398161046e 0x19dc0c5802f1376 0x1c0298005040a)) (q (w 0xbe1df800b0bca 0x79c11a827b09a5 0x2c2f2802f0222 0x2e002818b0d2e) (w 0x79c49a81a712d9 0x1e22017c18b0222 0x6940e7890d03b2 0x24741f08215005e)))) (q (q (q (w 0x2c002818b0d2e 0x1fba005c477000b 0xbe0df816901a2 0x2644088821509a1) (w 0x2861218126808b 0x116a052c9e30be1 0x14a06ac3e10a0e 0x25ac2f641199236)) (q (w 0x16fa09cc5e5025b 0x136c2eb41a58afe 0x6fe1fb8878834f 0xa3a0ecc48300a5) (w 0x22d2115c2ad040e 0x24a44bc42438ee2 0xab60dc82a5083e 0x92c36889ad1169))) (q (q (w 0x5ec0c586730c6a 0x25e40ea82bb03ce 0x814152829f0092 0xab402e81b90542) (w 0x92e0dc80490522 0x1b7a148c6ed09a9 0x17dc07183890a9e 0x288411c869f0956)) (q (w 0x246c14886730452 0xb410281b90d82 0x9402485d70c6a 0x152c0f280710056) (w 0x17414b80a712fa 0x96125804b01ce 0x7bc34f813f01fd 0x2652015c7070c36)))))))))) (q (q (q (w 0x12e12581b903fe 0x174025802b0bad 0x9414d82a301ce 0xd9c12586350372) (w 0xae0fd890c804b 0x185c45f89431219 0xe3c1c8869f0bca 0x22d2025c3e10d26)) (q (w 0x15b42898561070e 0x170a053c0cf0aee 0xcfc1a387350792 0xf5c1ed83b30fba) (w 0x3fe34b8691014e 0x3fc1c4804b0f3d 0x12e34a86930cbe 0x11dc02580050f3d))) (q (q (w 0x22d2002c62113fa 0x33c02e89b102ca 0xae01589008097 0x240448687a50301) (w 0x1cc2015c2190056 0x52c49d81f70072 0x4bc015824d1202 0xec480402b8286)) (q (w 0xa0c101402b8056 0x3f401d8143121a 0xdaa07ec02b1202 0xa04247814b056e) (w 0xae2cd802b01fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(2,16308731968),(3,1089973376687218823),(4,1026919682631073927),(5,15503646784),(6,1026919682631073931),(7,8523422707025748263080),(8,810742502202146832),(13,2535548817783202240660741470543901),(16,1491030),(18,136351992373368),(21,9298280543060042194977),(22,129205166858375),(23,5030616993865876554747850454548614),(24,933918),(26,9740205157030922625030),(28,53199119357155449502834823),(29,102814068252702),(30,1026907036972097675),(31,1139547611231650008),(33,6368939089060312379133258705018920),(34,1094501718346367159),(35,544755279439118145865691332752),(36,16644882552),(37,571996607734814562040204754975),(38,11812520075),(40,11812429963),(41,1982578),(43,1059731987518848873676346228762),(47,1115169304938632429110081844723050369817632774),(54,193138594659002634868287946758),(64,136904701657261),(65,65288783350142316842197135),(67,810745250981224512),(68,12550815883),(69,1523798),(70,708186330525489717430808944659),(74,103375628089503363965288518),(76,2028471242300489109506482273075206),(77,824242854582894678),(78,544757697290793403921059741836),(80,3189124992620875076991142087282901425968005126),(82,15436283928),(83,106690950599804599530684447),(84,9003105606937009897652),(86,136125575894832257351907518491613175422997),(90,7859033637662647066764),(92,139104865894605),(93,121508719665298),(95,15772475561),(98,12618009843414642122777),(99,15705342121),(101,8412566580757278294173),(106,1094503917571309785),(111,128654941454504),(114,139100704678057),(116,123314123386405015691821122),(117,124527033810825405953998873),(123,11409694859),(124,16980246701),(135,139104597401693),(136,127005942538416),(139,26599578080260235488075790),(140,1058472919313989746),(141,66496823744058005826723980),(143,15503794321),(145,8633913992795328405639),(146,14564114486),(150,83567246057496),(152,136128400686889749762659555718424179056646),(153,10470162465),(154,6862891409741602496526),(156,10200817688),(162,1134992873239355453),(163,12986944724889504055321),(165,10469777441),(167,1053921484755968033),(171,12349530281),(172,36272091640008663909163026),(173,1094503917570801798),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(179,14905419600110310195234),(180,95117554827398),(181,99515601338502),(184,136902889250969),(187,9335169527058951274677),(188,16242262243),(190,9335174031210683621558),(195,1139539913844588713),(199,1040455771018903687),(200,1035927981665894568),(203,1040433231030558870),(204,113652309244507546731610184),(205,100617193595030),(210,819734300642762767),(211,1116971880478400527),(213,1342130966025822218),(218,9298280538115193307307),(219,1121499123834839179),(222,139104932790350),(223,134702188298408),(227,239478555724302879372056982676053456799775627191435274),(228,704545),(229,103916131229862),(230,606662256222175263997708968090),(231,1026919682966642856),(233,1058470170803470504),(236,124258908258418),(239,71636972226331059042861204),(240,792352958149339777467081490464),(261,7870367244415686452791706793541649),(263,990907380299948189),(267,846779546430816403),(269,14832836784),(270,842273747041968275),(273,1094477525197996179),(274,139103993200816),(275,1089973376620331187),(276,8929070911221921120426),(277,11585073224685896048666),(278,117269494288329120636485649),(281,19647258430245742634549270),(285,1139531664017686696),(288,66498890031615083761713286),(289,215418191410521430734661664782),(293,1117021912754765944),(297,75264155684704996470218931),(298,1121499123901980838),(299,139103657803946),(301,1121496924475826326),(302,1094477526070411414),(303,103916399624347),(310,11806208973589042167833),(311,1139547060603060397),(313,11806461178465904492561),(330,85767141957691),(332,127008761258119),(338,102816485294234),(346,9298194926832661831741),(351,11812552719),(354,528139004677211781937263213393462801203217),(355,124527033810824856198184985),(357,7890565457472423925014783756255249),(358,284752808613717738307371589654),(366,14794739153262386675778),(367,14564303000),(372,16711983287),(375,8523418181985845526698),(379,12027736546106405347334),(380,139100033490974),(382,819754099772031030),(384,139104060121269),(386,284752808613717738307371589657),(387,11437274089915626496022),(389,16644243545),(390,12987052816778924843040),(391,1121523313090437255),(392,1135044011537080521),(393,1139539913643360432),(395,1058470169796780186),(398,129758144053387),(400,139100033491101),(401,15772262570),(403,1121525515335344295),(404,129207449002171),(405,83569393999950),(406,1089973376754573481),(407,136904701485232),(408,11806974655895244832800),(409,129757875871910),(417,136904701509777),(422,125358554357905),(423,9298280537012527562924),(424,129758144512187),(426,11140472847),(427,1522279351851835410),(432,123323051687096784127180818),(435,16644915320),(436,15772262539),(439,133605831123122),(441,1121523313157734552),(443,1139547061408465069),(445,1121523866068074672),(447,129205234262170),(458,1067481220227973290),(459,9335174026812167127118),(460,12215058455),(468,11806461178467179749408),(480,12550774870),(481,307039356319737415769300418588),(483,139101979648157),(487,1139536064882999453),(488,9335174016363987919017),(495,14942159955973048975366),(497,15705358563),(498,16242229475),(499,136355079839911),(500,26296350451642499535708185),(501,139103993200809),(502,15089733908562725388294),(509,129758144315565),(510,4464575984432851640345),(511,100617461899402),(513,1121523313090666662),(514,127558852821201),(519,13724918087124272185396),(522,129208119853225),(526,16711811241),(527,129205167005838),(528,9187577560622870315190),(529,1117022465396441256),(531,129206173704365),(536,1035927976699158551),(538,1044960472708358344),(539,37783212025555599678210098),(540,1135009371148230714),(542,14499438098204019736582),(547,139103992946861),(548,623997044398274258356739113105),(550,97316376756358),(551,8412544060560386654376),(552,36574286124867380379582496),(553,1884267),(556,213862125977678),(557,8966176092744169758924),(559,139104932429854),(560,1062978720179290282),(567,136904768463029),(571,1916992),(572,128653061865561),(575,133605830926517),(580,8966144543904526303386),(584,139104530301141),(587,849264650346164774728439889952),(590,86446682442475195184496672),(591,139103993397424),(592,1117027414004367540),(593,4612122915974116999197),(594,1135043461982617780),(597,2398324455051618361358),(600,1139544311152943261),(601,15237447501882203758617),(607,136901480022185),(609,871585959133831136440144814112),(610,1058471268838604942),(613,14020088505352482938909),(615,26297162157928485549760526),(616,125356406628529),(618,8412557571359201640614),(622,14351864145614343323654),(623,75264598447103409489789108),(624,12081045590),(625,14499591248083033849922),(626,3416349),(628,15089887040847405711394),(629,3449143),(630,3514655),(631,3547451),(632,139104463143082),(634,3285257),(635,837768498281513018),(636,3514649),(637,3547409),(639,106394769933687039560712224),(640,3547417),(641,9298280536463107358896),(642,15570673806),(643,15772434637),(644,3383583),(648,9187573042176412975271),(649,3547423),(650,14942313105852063088706),(651,3350827),(652,710652844971044110869247524896),(653,1139547611231617208),(654,8412557571358731878550),(655,9335151504415446753448),(656,188022327369750),(657,80273610948675),(659,80273610948638),(660,3383607),(661,1292586425543950368),(663,3547447),(664,130868618302245008253902870),(665,3416379),(666,1094475326912929942),(667,136903694557337),(668,1035926881885814886),(672,1139536064882909360),(674,3547457),(676,139102181105837),(678,710606902247952746125117874198),(679,3579064710499651502097),(680,1026919683100868776),(681,15052993570294320398402),(683,3383631),(684,2744607),(685,3187027),(688,3383639),(689,3449175),(690,3514711),(692,299610809352780439751368302624),(693,11806208973589243494429),(695,139104865837273),(697,1589839395187032124),(698,1135035764461666505),(700,3189142692455342283396361881810283811928391690),(701,15436562490),(702,9187523509178923917465),(705,127008761258182),(706,127005405356167),(707,15570960529),(708,9298217461877927280794),(709,12986944725439192760335),(710,1135043453391888414),(714,8966176068549947244678),(715,71334297747781722267123744),(717,1245217),(718,36574286124867380446691360),(719,2810143),(722,75264635322574957228515506),(723,15704997946),(724,702630267856855070),(725,5608458770086332391440),(726,16617317561422626556905373725637033990),(729,86447494099214436525146126),(734,12618009843415447429145),(740,1040455771220271277),(743,86445058993886516537311264),(745,1917024),(751,810742502202212376),(759,139104597278893),(772,70730573000523566361739436),(779,1121529913650462901),(781,96768433021074),(791,8412557571358731739286),(797,819735405792378934),(799,76171477247701880575164530),(800,80273610948672),(801,12618117929806504124441),(803,98967590600782),(804,3579082724898160984081),(805,136351656124446),(807,80273610948704),(808,10551893412126692392977),(809,86748101947868244244430873),(811,309521584107429388863228280864),(812,136904701354157),(813,1135006073687965820),(818,6641602578039987363855),(823,129207784399021),(830,136351924822074),(833,9187519005577685860520),(834,569508639837019819576496750606),(835,136351656902713),(838,1135009371148263485),(845,128648162320415),(860,69823878640316193571020947),(862,1917158),(867,1134986279256711183),(868,15435874337),(870,8671005642625155178664),(875,98967590600800),(877,1121529913381945525),(882,100616656593046),(887,1053944578997272718),(891,12618117935304398225478),(892,136904701427881),(893,1139547061072363626),(894,16913350780),(897,125359158403281),(898,2629919),(899,9866182799),(900,16643981345),(901,1121530462466408600),(902,19647110820264355939139598),(903,1072112597870639041122626953241),(904,3449209),(905,9187523502580377649304),(906,1094503917638443206),(907,450663672846461077905457012762),(908,36574286124865180886564896),(909,1135044009792184435),(910,29319698112917294823981078),(912,3088695),(914,100617260548153),(915,129205166981262),(916,101167351931015),(917,9335147005213866090698),(918,129204092354590),(919,9664208929),(920,1094477525801844870),(921,102815948218510),(922,139103993299125),(923,96768432939147),(924,9298276039463032791218),(926,15772000395),(927,86441775126610894857117713),(928,136904701337773),(929,5756032712776511356943),(930,128653061644312),(931,1139547611231649965),(932,96718677800160054364004384),(933,136904701657271),(934,19647258394216945615552526),(935,2535600816706162261670368614023197),(936,136905573990601),(937,80273610948694),(938,15637749902),(939,3514721),(940,1058466872805515403),(941,37782916774043986778521632),(942,2580767),(943,1134987379708313724),(944,127005875372202),(945,1121529913650503849),(946,36574286084320138514333728),(947,240186664156269352916145717279),(948,129204227285131),(949,15975938816553603498016),(950,26599578080260235488083990),(951,16926990841650492131721238),(953,11342585991),(954,127005875388566),(955,139103523545288),(956,136351656386614),(957,12654903332112488210463),(958,136351656443961),(959,14315123807345938333762),(960,139103993036976),(961,129205167063206),(962,15201175565457802330144),(963,12987624847049795174432),(964,1094504467595583658),(965,1135044010932404326),(966,1139547611231748312),(967,1026919682631098536),(968,86443509197128211359801366),(969,127005875323022),(970,1884190),(971,1916958),(972,1035911484024758359),(973,9298212941231439749181),(974,16712015902),(975,1884224),(976,1884246),(977,9298276039463033012434),(979,1035930179346415643),(981,842274297670213779),(982,14564270256),(983,1139547609419391129),(984,125359158263965),(985,1121525515402305717),(986,102816753819802),(987,3121463),(988,571983612040409045366091284506),(989,9298280542513307254996),(990,1058472917837652138),(991,12654858277971051143182),(994,8707921674059747000488),(995,129756063727760),(996,129207784038539),(999,73450582312183234219262006),(1000,129205167063182),(1001,139104597401820),(1003,133605830910133),(1004,309519768837001462063827255318),(1005,139104060407989),(1007,12684992654),(1008,828762947287474310),(1009,15839338695),(1010,114912656949425),(1011,127008761004201),(1012,1134973634403524686),(1013,12282306699),(1014,702630265642000443),(1016,13872496542762007986201),(1017,113643639274792352479641625),(1018,139103993176251),(1019,1094477526070542490),(1020,11806461196059701379097),(1021,1026919682899542184),(1022,29319845722916825407553568),(1024,1292581477406097430),(1025,10551929440923711389721),(1026,1094498968359362743),(1028,309504657042854804172140847118),(1030,1292566082363932698),(1031,15839338672),(1032,1035952721147371699),(1033,16926990841650492131688462),(1034,14295900304),(1035,136904701509808),(1036,29319698144468883111936022),(1038,136904701575352),(1040,29319698112917294823981070),(1041,103366643630131),(1042,10551803340134145040406),(1043,1396214294534086678),(1044,26599578080272879938953242),(1045,1094503914618151051),(1046,1589839395724034140),(1047,127008761110697),(1048,12987052816778052313120),(1051,10551929453568162258970),(1053,8560036900521772703815),(1056,1121529913046130869),(1057,1094503917638443208),(1058,136351656296505),(1059,136905574113496),(1061,1121529911972389045),(1062,3579060207452397232153),(1063,36574286156395326617550880),(1064,129206375022737),(1065,11437373169657520209951),(1066,139104865796269),(1067,136904701657288),(1069,139103993348283),(1070,136905037242576),(1071,10551893412126692425745),(1072,828762948696735890),(1073,623996742166823858302160109778),(1074,134705946517685),(1075,1040432130579177622),(1076,8929066404872709161106),(1077,139103993274569),(1078,1139539913844850889),(1079,37782916796570231252451357),(1082,1121498023584800846),(1083,15503999145),(1085,127558852821209),(1086,1121521666105114777),(1088,11806479192865622130720),(1089,11806479192865622065184),(1091,1139547609687875765),(1092,136355281420461),(1094,1121529912375042229),(1095,1121515068766740661),(1096,842273747780214938),(1097,139102986281117),(1098,1139539913106366621),(1100,819718359335002163),(1101,9187523493234663153830),(1102,133605830877331),(1103,9335174031210750705864),(1104,136904701509805),(1105,977396031527518352),(1106,1932097572362125344),(1107,1121530462130856089),(1109,1121529911972421813),(1110,124806650757288),(1111,8296213655892576140887563882962958),(1112,1288112508703596558),(1113,93696068076206599713513494),(1114,10551929453568162258958),(1115,1121529913046376658),(1117,138546787590233),(1118,12987052816778589241376),(1120,309521584070535900715876286496),(1123,9335174018565091754189),(1124,15704965174),(1125,75264155500039267725008974),(1126,1121529912375025817),(1127,129205167079578),(1128,1094503917571096746),(1129,11141259406),(1131,126456051654710),(1132,15436529718),(1134,123615100291544634567647238),(1135,129204428611723),(1136,571996609764109550677930729494),(1137,102815814008966),(1138,129203153543307),(1139,37783211921949165929889821),(1140,114912589840528),(1144,133604757184693),(1145,127005942538390),(1146,80273879416966),(1147,11806208973588706598929),(1148,129207784415405),(1150,136904701657254),(1151,12617969311018801094687),(1152,1179681),(1153,102265051004955),(1154,12987070831177165439005),(1155,12617998509),(1156,1134986279256858705),(1157,98967590600734),(1159,100617260572807),(1160,1135035764528513196),(1161,120959836307539),(1162,102816283992218),(1163,136351858450599),(1164,127008760971398),(1168,12416532649),(1170,702640713217220636),(1171,139103993348269),(1172,102815948292238),(1173,12986944725439192760337),(1174,1139547611231781052),(1175,129207784521915),(1176,15504023778),(1177,129205167136937),(1178,127008761053319),(1181,102815948218507),(1182,639009),(1183,9664315425),(1184,12081045534),(1185,15772434605),(1186,10551974491763392094230),(1187,8670811988389457379462),(1188,5801155429879026014521381324292113),(1189,15906218150),(1190,1053944579198648486),(1191,828762948696744074),(1192,98967925956638),(1193,1876144),(1194,1139539913643458748),(1196,16980189357),(1198,8707921675709618454701),(1199,36574286156395326550442016),(1200,1135033558256771143),(1201,15436890285),(1202,11584825526706189361181),(1203,15705358366),(1206,73448995856158052878172224),(1207,136905574113464),(1208,139104597401788),(1210,1121523862846480534),(1211,1026919682631073934),(1214,129205234262192),(1215,129204428841126),(1218,9298275991627162722397),(1219,8412557571359201657000),(1220,1026919682631073959),(1221,101167352119431),(1222,136903225057464),(1223,100616723685511),(1224,127005942538418),(1225,1134992874514653262),(1226,102816149749915),(1227,11437499272096421175318),(1228,1022419932166848682),(1229,1121521114201645228),(1232,128104514527398),(1235,11437373169657520111647),(1236,102264782405655),(1239,11806208974138932191257),(1240,127008760971407),(1241,1094477526070108243),(1242,130307631538349),(1244,1917014),(1246,122408351372412926619615298),(1249,123315045737123898500644930),(1250,15772434571),(1253,6863017558368784269427),(1255,9297861653862831333457),(1257,1099011915513651410),(1258,22951780374),(1260,1884256),(1261,16913318012),(1262,126453501517840),(1263,1035907084434268175),(1266,1116991675178483801),(1268,55616823408919120069157009),(1269,1058448729051447443),(1270,126450683093025),(1271,657601420891791393),(1273,12282314921),(1274,136355214311597),(1275,544755279439118144216088346768),(1276,571996609764109550677863374870),(1278,1277985),(1279,139103993143472),(1281,100059920646177),(1283,6714966154390892969998),(1285,1089998115027861649),(1287,10551803340134145040398),(1288,1089973376687415465),(1289,1121525515335106733),(1290,127008761233591),(1294,136904701657305),(1295,9187505471138766872729),(1297,1121530462198112440),(1298,136903157948592),(1299,11806753962473153822752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082233,get4 s2082233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f609c814d08ed 0x2644088821512a1 0x1441d5805481ff 0x120c4a781af00de) (w 0x9fc07f896680a3 0x1cdc4f7405581fa 0x164028822112da 0x1ca41748609097e)) (q (w 0xf8c420814b04fe 0x7ec04340518016 0x2c1f1884100a2 0x3f401580550286) (w 0x115449f402b9202 0x1af2028c477029e 0x7fc02840558892 0xae015805100aa))) (q (q (w 0x1460fd81f712ed 0x1560eb81d50139 0x55a037c5090f09 0x26cc3f8408784f6) (w 0x1c3c2b385a30c86 0x1e7a04ec053043e 0xadc45640fd8016 0x218c24a89d281ff)) (q (w 0x25c408082b48297 0xa6c1bf81fd037e 0x6e4151890712fa 0x11743d98538829b) (w 0x10c4128414f83fa 0x27ac3d082050cda 0x5ec0ae825f119e 0x1f440f380290f92)))) (q (q (q (w 0x121c024814f12fa 0xd444ed843b098e 0x14c1f284f10cde 0x5340dc85af0a5a) (w 0x53e22b84550de2 0x25f43e4825f0b29 0x6e40f387d10052 0x2ec07185f082af)) (q (w 0x67c25580d70436 0x11ec3fd866d0eb2 0xa943fb8595040a 0x1b8c12f88cf0446) (w 0x1f44014805d12fa 0x6e40ab899903ce 0x2ee22a84570de2 0x58c398821d0e49))) (q (q (w 0x1cf40c889fd03c2 0x5b40ee82bb03b6 0x79c01481570176 0x6e42a1897d0fa2) (w 0x53c22a84570de2 0xb4409f85d08177 0x53405d81ef03fe 0x150c22a84570de2)) (q (w 0x82413180428177 0xce440c40438326 0x35e2a6812b0676 0x96a09fc0c30722) (w 0x110c44483e50442 0x3441ff85391286 0x1e844ec813f0be2 0x5fc34c84550de2))))) (q (q (q (q (w 0x53622b818902ba 0x14e20a7c1f912fd 0x5340a783ff010e 0x4fc2f884550de2) (w 0x53622b87a113b2 0x7b43e4881104b1 0x1fac29c82770376 0x1154378814d0e7a)) (q (w 0x1e844ec813f0be2 0x14443c3415788ae 0x14242a6856d0712 0xf9429a80bd0256) (w 0x14e413b89df138a 0x4fc2f8873d0fd6 0x3dc2e883470f42 0x53422a86f10376))) (q (q (w 0x3de0ab89d908ae 0x5361a3852b0ca1 0x185a0abc78900a5 0x854029416587c2) (w 0x64e10c80528303 0x14a0cfc48f00a5 0x11f402941af8926 0x76e240805283af)) (q (w 0x12820eec3e100a5 0x1cc402941e188d6 0x5e6235817883cb 0x14a101c47b00a5) (w 0x122c029421588ea 0x86e1ac80528433 0x14a10ec35d00a5 0x11ac113421f843e)))) (q (q (q (w 0x89e24680528447 0x14a110c22100a5 0x11ac1f242398a22 0x97e23587ba849b) (w 0x14a148c80500a5 0x212c02942978f46 0xa8638a80528537 0x14a156c36f00a5)) (q (w 0x1cac02942b58922 0xc46235831085d3 0x14a1acc88d00a5 0x1f3c029435d8842) (w 0xdbe39c805286d7 0xdda1bcc84300a5 0x24b4029437788d6 0xe4e4558052870f))) (q (q (w 0x14a1dfc89f00a5 0x210402943c98a36 0x5f60be805287ab 0x14a1f0c8d100a5) (w 0x11ac11443e58ec6 0x2a605480528453 0x14a1fbc47f00a5 0x11ac0bb440b93a6)) (q (w 0xcb6235832c82ef 0x2e2210c89d00a5 0x122402940b988d6 0x11c636d80528857) (w 0x284223ac7f700a5 0x1e34029447b88d6 0x11fe2358a0a88fb 0x14a240c7d700a5)))))) (q (q (q (q (q (w 0x1124029448391e2 0x97612e80528893 0x14a244c46b10d1 0x1d1c029448b916e) (w 0x123e26f8052891b 0x14a248c4b100a5 0x116c02944938c2e 0x1e235800688b7)) (q (w 0x14a01fc03f00a5 0x20ac029446b8b2a 0x1160228052892b 0x14a0adc15b00a5) (w 0x233402940d581aa 0x12ae29a80528943 0x14a002c00500a5 0x52c029402b8056))) (q (q (w 0x14e0b280528297 0x5bc11f81bf04b1 0xfcc203416582e6 0x11aa203c551115a) (w 0x1af2235c1b90912 0x7dc00644b18822 0x5e448c44b583f6 0x1c443f944cd8376)) (q (w 0xa1e11e828689a7 0x75a26dca030cbd 0x7fc51241d786a6 0xe1c0ea854089bf) (w 0x112c0ba8387891a 0x5d44ac877689cf 0x9be0ea826e89e3 0x842e9895f06cd)))) (q (q (q (w 0xcfc1a6840d0266 0x21540ab854908ca 0x17bc0ea81d1090a 0x92427884d91126) (w 0xe1c22582b502ea 0x244a0abc44b02ea 0x93412b417581ce 0x13c426c865903a2)) (q (w 0xdda0e8c1570896 0x95e0ab81d104de 0xbe43ef804b0041 0x754161824913fa) (w 0x5e40e8837704ae 0xaf42d381570412 0x12e0ab81d106ee 0x12c12b844b12b9))) (q (q (w 0x55c0e8837703aa 0x7463f185828097 0x7562d184af06cd 0x1e5a12bc77d144d) (w 0x27f2137c93d0d36 0x105c23e42bd879a 0x20740ce82fc8587 0x67623888fd0102)) (q (w 0x1a404a859f0251 0x1dfc46e83ed0ab6 0x25606480cd0aa6 0xed4175886d0ce9) (w 0xc7c19f809506be 0x19a4186883107b6 0x19ac26d86610c72 0x2560ee85070042))))) (q (q (q (q (w 0x10fc15a81d105d5 0xde20e8c1dd0a0e 0x12a414b840d05c2 0xd4c205848503a2) (w 0x15c42b087110702 0x19cc3bc80950ada 0x19ac0ee80d5033a 0x25632e88d70042)) (q (w 0xefc10c886b0ea1 0x25433340d5887e 0x102c4a181be812b 0x104c175821b055a) (w 0x46415081a10a0e 0xbb4179866d03ba 0x256010866b012a 0x25da08cc1ff065d))) (q (q (w 0x8dc111419d8eaa 0x24240a483d88343 0x10120a4c6e10bb2 0x1044189881702f2) (w 0x26c40d881788433 0x1a0a111c1eb03ce 0x8664a982190cb2 0x8de0c582230ff5)) (q (w 0x1e2c2c3429784f6 0x5e2150c33f1212 0x5e443b42ad8f66 0x133447a42f3817e) (w 0xc4e1f8893085f3 0xd7e2e9838f06cd 0xcbe1cf832f05d5 0x172a195c32b0d69)))) (q (q (q (w 0xc4c11b43798b56 0x6e40bc89b0846f 0xcba0f3c1e703d6 0xc4c3d68817102a) (w 0x211c11f8682870f 0xe7e0fe81f9103a 0x3a100c20106e5 0xc4c13e82791336)) (q (w 0x37e0fe80de801f 0x5163cd84550289 0xc4e42b8a1d0e35 0xfc634687ed0d41) (w 0xb8c23187e512a5 0xb8e1fa83f305ce 0x10e2173c8bb0e01 0x1dec1c143f187e2))) (q (q (w 0xfd613387d887e7 0x1dda175c2e305d5 0xb8c006440585c6 0x261718008801b) (w 0x1ec2209c2e30e05 0xb8c43e443985c6 0xf3e17183ce88e3 0x1fea23ec2e30aa1)) (q (w 0xb8c4c344cd85c6 0xefe17183be89e3 0x1e3a287c2e30f89 0xb8c31f451185c6) (w 0x113e171844e8a37 0x10aa01ec2e30079 0xb8c262442b85c6 0x14ae1718a1e898b))))))) (q (q (q (q (q (q (w 0x14721a6c2e30699 0xb8c4bb451d85c6 0x32e17180ca8a6b 0x73a29ec2e30d71) (w 0xb8c1cb41cf85c6 0x15061718608872f 0x13522a3c2e31311 0xb8c31744d585c6)) (q (w 0x10d617184348a97 0x31a268c2e309a1 0xb8c22d40c785c6 0x1546171895488b7) (w 0x15f22a9c2e30d05 0xb8c028455b85c6 0x52e171814a80a3 0x12d2022c2e30089))) (q (q (w 0xb8c0e844b585c6 0x35617180d483a3 0xa5a0cec2e30339 0xb8c197429785c6) (w 0xb8e171839e865f 0x1c441b3835f095d 0x4c406e439f8ae2 0x472098c31f01b6)) (q (w 0x120e07d821d0906 0x1a8a01dc03b0e5d 0x50c347457d88aa 0x1cfc2ac833c8aff) (w 0xb5c16a8067068e 0x32e065897c8ab3 0x26bc29d856113a9 0x1e0435845838182)))) (q (q (q (w 0x19e42c182a30556 0x17140ff84150196 0x1a8c2be86ab0ab2 0xf3426c40cb8d1e) (w 0x155c19e4415887e 0x171429d8067068e 0xb540f781ff05a2 0x133c35242d785ae)) (q (w 0x47219ec2d905aa 0x2c408ec43901f6 0x6340a8811f0a46 0xafc0f585c50376) (w 0xb5c19e805d00ce 0x1a3c2bf86a30556 0x105435880cb0bce 0xdfa065c57d0d56))) (q (q (w 0x1aac06586790202 0x140c35740cb8afa 0xb0411e81ff0752 0x159c26285c50a8a) (w 0x133c290805d00ce 0xa8c35280bf019e 0xb542bf868f0196 0x1a8c2be86ab05b2)) (q (w 0x1f4433c40cb8d4e 0x171428981ff104a 0x148402e80670ace 0xb6416a80cf099e) (w 0x32c30281370d4a 0x1a9c351857d0d56 0x7bc15187808197 0x4de13482d30752))))) (q (q (q (q (w 0x1a8a065c0cb0c45 0x32c11ec6a908ae 0x7bc169868e8197 0x12bc19f840d08d2) (w 0x15142b6859907b6 0xe3c1c085670ac2 0xb1a160c2d905aa 0x115c35442d78ac2)) (q (w 0xb6416a86f6867b 0xfee22183fa8753 0x1a8c19e81dd0e95 0x1aaa19ec0cb0cc2) (w 0x8f219ec33d0afa 0x50c1608261008a 0x1a3c35386230d4a 0x1aba160c0cb0cc2))) (q (q (w 0x2072160c2c1067a 0xe4435785e704fe 0x1a941c083a90712 0x32c33082d905aa) (w 0xcf6154896485ab 0x11cc2c7856505a9 0xb0416c82db040a 0x4aa160c23d0d4e)) (q (w 0x151428982d306aa 0x7bc02e870c85b3 0xb642b382d485b7 0x1dd44c880bd04c2) (w 0x1a3c31181430582 0x32c330818b0d4e 0x40c0ae40cb847a 0x8f60c489c5128e)))) (q (q (q (w 0x14ec14682d10ced 0xb0628585090a66 0x55404b83ed06c1 0x240c19d806900d6) (w 0x22d44d38853019e 0x1ae0658031106e 0x2094049838b02b1 0x6c48283bd11ce)) (q (w 0x19d432e86670bfe 0xc403586690c72 0x14a42b087570196 0xb3c29d85430a12) (w 0x22c1f8800513fa 0xafc152805080d7 0xadc10b405180ba 0x25e07f842a8127))) (q (q (w 0xbaa07fc34d08cd 0x50c35041598936 0x24a41528534842f 0x90a15bc1b9083e) (w 0x88c0f4817b00ba 0x5b436642238362 0xafe40681268487 0x9f40c2889b0811)) (q (w 0x268425e41858832 0x5b449981b90472 0x238c049847c8473 0x24e14e829f1252) (w 0x52e0a581af0815 0x24266800d0899 0x1aa006c2390a6a 0x98404f843303be)))))) (q (q (q (q (q (w 0x7940b481b111f2 0x105c14c81bf097a 0xebc11382eb03b2 0x271418c83a50756) (w 0x5f40ee848f06ba 0x5f63cc86ca80d7 0x884175822703b5 0x574211880f049a)) (q (w 0xc641d5818b0312 0xfec4a1814f03f2 0x626221816d0e7a 0x7bc13083870979) (w 0x27642088135144e 0x217c284853b00ce 0x18a4305867f01da 0x95a0dfc6b50b96))) (q (q (w 0x2764284853b0222 0x89e1308a2683bf 0x89c0ef81ef0269 0x217c284853b00ce) (w 0x18a4305867f01da 0x4cc2e581bf0d6a 0x1e9c1c78820837f 0xa5a0efc4570dea)) (q (w 0x89e0b7832d08f6 0x143c0f088150a91 0x1cd40e880bf09b2 0x11541af86fb0fa6) (w 0xecc4c281df03c3 0x3b41a386490a9e 0x18d430a85d7034e 0x6fc099808b0d16)))) (q (q (q (w 0x95e47b86208473 0x1634427429783de 0x11943e3840d0172 0x10fc43786368173) (w 0xc414b80b90876 0x187c2fd85b90c62 0x4cc1ed85770a8a 0xa660df808b071e)) (q (w 0x219c3ba8277080d 0xa7e0c5818911e6 0x1972168c5ff0c22 0xb4450785a7053e) (w 0x19c32881df017a 0x1ee20efc4550116 0xa7e00580bd0552 0x17442df894501da))) (q (q (w 0x29c0ef85c10b6e 0x144c22a84570532 0xe3c09983db0aee 0x77e0458239037e) (w 0x20a43b6829f0b7d 0x3b422b83350ba2 0x24941a385c10b72 0x8e41c781df0533)) (q (w 0x77e0df81330116 0x1d5c507805f0619 0x1a4414a805709da 0x33c06680c90cc6) (w 0x191435b808b017a 0x240c303867b0c4a 0x1cd4323405f8196 0x8e642a86bd07d6))))) (q (q (q (q (w 0x135c23682a3051d 0x664000848506ae 0x155411c83f905ee 0xb7427185810aba) (w 0xc341d983b70a2a 0x158c2b683830986 0x143428485330e22 0x17c093876d0a16)) (q (w 0x4cc19f83490696 0x181c33d86250d6e 0x1b041c785c71206 0x32c04581bf03be) (w 0x1a4414a80568003 0x1d5c05e80cf0cc6 0xe3c00083db0e3a 0x189433d89030d82))) (q (q (w 0x6fc099808b03be 0x81419e86908003 0x20dc05e866304b6 0x15e28984ef128a) (w 0xf641c481bd1325 0x2264207405f87b6 0x6c2428231114e 0x5242c982b10992)) (q (w 0xe2c1e981bd0a2a 0x191435b84a70712 0x32c2e3834b0692 0x6f446384708333) (w 0x24141eb86c30766 0x181c02f833f0332 0x240c02b85770b62 0x22c312867b0c0e)))) (q (q (q (w 0x15e00081bf0266 0x1b1c1de87430b51 0xa0450984cc80bf 0x276c0ccc81d05c6) (w 0x18420dec5370dfa 0x6f41de860f0332 0xf6c22a83890a6e 0x8620ccc9cf08ae)) (q (w 0x250c37841df85c6 0xfc0ef8539049a 0xf6a0efc5370f5e 0x115c0ef83890532) (w 0x6fc099808b08aa 0xecc0cc80570002 0x6fc00080570266 0x1ebc07c80108333))) (q (q (w 0x21744ee40118a6e 0x440a484cb0876 0xcfc49283470b82 0x6641eb83d90712) (w 0x40df81330b62 0x96c0d240f980ae 0x283c1028837017a 0x173400d80ed128a)) (q (w 0x24242e085b90b76 0x6e0658925068e 0x4a407a857907b5 0xee430686010bfa) (w 0x17c2d983bd0b52 0x4cc045801b07b2 0x144c02b8001037e 0xda00dc0cb01f2)))))))) (q (q (q (q (q (q (q (w 0x1f421e819509e6 0x24407a80cd00fe 0x19c42f8651064a 0x18042fe85b70786) (w 0x15c06c85fb0c1a 0x130407c84fb0a26 0xe2c1c683d90036 0x22c0df813307b6)) (q (w 0x17342d640378196 0x33406480690b76 0x3b44a28a0f10be 0x19c457405f8196) (w 0x1a042e0863d01d2 0x188202fc0cb00be 0x186410384e903e2 0x8dc22940698c56))) (q (q (w 0x18740e181ab07a2 0x5c0348251051a 0x1f40f780150066 0x42408583ed00fe) (w 0xfc3d780ef01e2 0x145c30c861f0766 0x71414940158196 0x186403484e9051e)) (q (w 0x7cc31040338c56 0x5411582570066 0x5630f83b3007e 0xa4c15784550355) (w 0xfb4077820d051e 0x145c00a806100ca 0x186431585b901d2 0xdc1dd805f0c3e)))) (q (q (q (w 0xf641c483b3007e 0x6fc099808b07b6 0x144c2a280570002 0x3e4277852f09f6) (w 0x231a00ac0cb0036 0x441ce8471080a 0x6c00a833f068e 0x4602b8001037e)) (q (w 0x96c2e182050679 0x283c41b80bd034a 0x16e42db80ed128a 0x9fc47940158b82) (w 0x2f432e87a70037 0x194445a8a0f08ae 0x97a019c06710be 0x127c1c38817102a))) (q (q (w 0x1e5c3ce8031052e 0x15c019861f0f2a 0x144c27780150a8a 0x6fc00080110aee) (w 0x17fa019c08b0266 0x115c3d380bd0036 0x19c42f8651116a 0x13bc00a80330bf6)) (q (w 0x15c00885770a26 0x4cc04581bf0002 0x464a485fa8003 0x19c3288a0f1351) (w 0x7bc1308372802b 0x188447b856b0037 0x15dc2a28457093a 0x17741a3839107b6))))) (q (q (q (q (w 0x4400a86290c3e 0x4099808b0b9e 0x17741a381468067 0x289a01bc6290c4a) (w 0x51c36c81350036 0x6e045806708ae 0x7c40f980ad0219 0xaa447b826d00f2)) (q (w 0x142429d850b09ca 0x3b434a803f8196 0xd0432686d50cfe 0x14ec00d8347068a) (w 0xa1200dc5090ada 0x2fc5098499001e 0x211c40e82e30bf2 0xe240be83bd0be6))) (q (q (w 0xf6c1ec845708aa 0xdc00d85ed068e 0x401985090ada 0x1a4200dc08b0266) (w 0xd241a5803f807e 0x191433d8903028e 0x6c35a85e90d6e 0x15b400081330116)) (q (w 0x176a00dc0330a12 0x6c3058925028e 0x22c01985090ada 0x289a00dc0010266) (w 0x142429d869504ea 0x51c35a87910dbe 0x401b80c30036 0x1db2019c08b0266)))) (q (q (q (w 0x182c0768057866a 0x22c06186b50cfe 0x240c01f85ce80bf 0xd2c35b86450cf6) (w 0x17c1a389250692 0x4cc04580370066 0xce000801b0616 0xc421f82970171)) (q (w 0x18a41a386350f2e 0xfe1de874e806f 0xc401f80370c6d 0x5430f86350c52) (w 0x151428985cf0022 0xc2c099808b0aee 0x17a2008c0010036 0x4401985ed1256))) (q (q (w 0x4099801b0616 0x1c7402b808a8023 0x16e42db80ed0186 0x171c1bc85b50b82) (w 0x4cc00080110b96 0x10843a940118116 0x39c15b401586d6 0x6e45a883700ba)) (q (w 0xce15d81b30451 0xde06582cb0459 0x99c060813b0fb1 0x25143ae833c80af) (w 0xce43df838480bf 0x32c1ef4061866a 0x1a606583ec80cb 0x237203cc0cb09b9)))))) (q (q (q (q (q (w 0x32c4de407d8196 0x24606589c280ff 0x71a001c0cb0005 0x32c07440ad8196) (w 0x1b6065806c8173 0x282064c0cb0589 0x32c09840a18196 0x3a6145808a8197)) (q (w 0x532076c3c10115 0x5cc02a40ef8282 0x3c609e813e80ab 0x2532019c1730065) (w 0xcdc1c240f98246 0x194c163812b0ac2 0x42619f80c30e02 0x3440e782f90301))) (q (q (w 0xc3c47981111322 0x9fc3c9818b030a 0x1b4c0538674821b 0x23cc02e88b08247) (w 0x48c4ed827f021a 0x1b0c1ed85770a26 0x222086c6e10c6e 0x9543d5815d036e)) (q (w 0x432094c27f0e52 0x3c42fc81bd0712 0x18dc36982a10d42 0x276c1fc86e10d86) (w 0x43631b86e1042e 0x6e40ff85370321 0x15dc0c582d88263 0x50c426814712c2)))) (q (q (q (w 0x9d408480c30d42 0x1c0436186d30bf2 0x132084c6a10286 0x19443af85d903fe) (w 0x4ce05e80d101a6 0x1342b681ff09fd 0x34c099875f0a12 0x1a840a186c301a2)) (q (w 0x196c0a786fc8267 0x1dd447986e5046a 0x4244ed818b0266 0x43417386e10c6e) (w 0x153419c88b48213 0x1b4c067812307b6 0x1b8436186750286 0x18dc084810d05ce))) (q (q (w 0x85c31b41098d42 0x9ac065410d8dc2 0x4ce0c584028247 0x4d613488b30959) (w 0x3b401681b90a39 0x1c4469402d9372 0x4ee24281d681db 0x2341c280190141)) (q (w 0x13e4276856501ba 0x28606088530a5a 0x37404680130005 0x1ec01a40038082) (w 0x7741b740138606 0x10606c859a806b 0x1ee33b81430c3d 0x22b2046c2bd0e69))))) (q (q (q (q (w 0x211c42b86f90936 0x36617282e108e2 0x24f209fc8ad03a5 0x1c84254414188ae) (w 0x6ec18e414984a2 0x53e0ff85b8829b 0x1dba0cac43f0f2d 0x23ca060c26b0182)) (q (w 0x62c48c4197832e 0x30610480c08333 0x6ae11f823503b5 0x73a03dc07b0cfd) (w 0x68e0f581ed0346 0x6ce49e84570d91 0x2e41c282ff07b5 0x51a05cc3b90122))) (q (q (w 0x6f619f81b78eae 0x1214297882703b5 0x6fe1eb84510aee 0x51c19a8339022d) (w 0x1edc26341c5814e 0x33c0f287e904a2 0x198c0bd80290092 0xe543c1834f0d86)) (q (w 0x1f9c0fe885b13e6 0x10ec151847d1242 0xd441bf82a5040a 0xc5c0dc82b7119e) (w 0x28408088228053 0x1f64251867b0c0e 0x1ad409e864504ce 0x97a050c6b30186)))) (q (q (q (w 0x1d6a09ec4b70936 0x19ec00880470766 0x137c3d9869102a6 0x5cc36185e90082) (w 0x118c21d81ef08de 0x1ed425d40478622 0x71e1c9819f075a 0xb8c509823f0999)) (q (w 0x73e42380bf103a 0x115c22a817d08f2 0x5f618583890656 0x1e840cc81b905dd) (w 0x24620ccc2111372 0xb40dc84d505de 0x22c4dc87a10316 0x144c28080ac83af))) (q (q (w 0x1c742bb80f50a8a 0x3c431a40ad828e 0x28520efc69f0d82 0xe140bc86bd05da) (w 0xb1c2cb8561087e 0xd3400841eb84ea 0xa8c26b83c5079a 0x15dc24285450ff2)) (q (w 0x7ac19f81470e32 0x3c433d41f184ea 0x42446082ab0c3e 0xa720f8c27503e2) (w 0x25c41d380c709e2 0x1fe4151837709ae 0x1c642bb84850a8a 0x9d40f5833f028e))))))) (q (q (q (q (q (q (w 0x13f20f5c1df03e2 0x2bc00c801309ea 0x3741c18385011e 0x15841da82d301b6) (w 0x1c6415985450a02 0x128c2d185990b3a 0x4243f984871182 0x4e0ef827503d6)) (q (w 0x62417981971215 0x2f406187970f2a 0x4e0be81d70026 0xe14257840d1075) (w 0x62c16c85670b46 0x1ad44ec80c304ea 0x3f400986290dbe 0xb1a009c17d03ae))) (q (q (w 0x265c0568529067e 0x18d40e286c08033 0x4c343408f8ce6 0x198c00c867a815f) (w 0x5f407886b70c8a 0x19ea00cc3990042 0xf5a0ebc65d038a 0x1d5c00f81470196)) (q (w 0x14b440980f509f2 0x82406086b70c8a 0x197c0e28305132e 0x23c1cc801903ae) (w 0x2bc0be80130042 0x165c0de85428033 0x312060c43f026e 0x32e176830905ae)))) (q (q (q (w 0x5dc06589f90d79 0x31c0bc86470572 0x282025c04b0182 0x12c08488c10546) (w 0x23c1cc80f10cc6 0x2bc0be80130042 0x71434840198032 0x840be80190cbe)) (q (w 0x6dc29640198026 0x12e1828997066a 0xcc408484d30a7d 0x12c30f86210182) (w 0x6430e86250f2e 0x840be808f015e 0x204a00cc0130732 0x2be18282090676))) (q (q (w 0x142429d83310d29 0x9ac057867f0036 0x1b7c33385d30d6a 0x841cc80190c52) (w 0x4e2cd817d0026 0xd200cc2750139 0x624022851b0302 0x5201ac1dd105e)) (q (w 0x87c12481dd031e 0x1b4200ac08b092a 0x543d0409d83be 0xd9422840159372) (w 0x1a42af835706c6 0x3cc3218385003e 0x200c095856101ea 0x2b419f8653058e))))) (q (q (q (q (w 0x6435b86450cf6 0x9d400a80c301e2 0x5f407e8031013a 0x74401a40158026) (w 0x4c00a85d313b2 0x77447040158b36 0x15b41a984b28033 0x48a034c3d7037e)) (q (w 0x37412783d7002e 0x3d4280852f0ada 0x20a442685670ac2 0x1c1400d4017818a) (w 0x3c432f409d8662 0x2be01880210cc6 0xbb400c83fd0d75 0x41c1eb40c184d6))) (q (q (w 0x14042b680db0006 0x5c2b385610a26 0x9ac0628829022e 0x7c04c85bc8007) (w 0x20dc45a856101ea 0xbfc18f865301d6 0x11dc13580ad067e 0xc060806903ae)) (q (w 0xc40e286b70c8a 0xe64057808f04d6 0x5f400980150042 0x147c0d78646802f) (w 0xaec21540c582ae 0x264c0808097812e 0x23841d98017018a 0x30435e80c700d2)))) (q (q (q (w 0x1adc322800305da 0x23c05781c504d6 0x84009817d0062 0xbaa001c0150732) (w 0x52c2e5821b023e 0x250c08b86d700ce 0x6443b82ed0a0e 0x9ac2e989d903ba)) (q (w 0x1b7c33386b50c52 0x4c0be83990006 0xe02080150042 0x16d2009c4570be1) (w 0x19440c5805d11a6 0x5f407b854d0256 0xc09685ed0bd6 0x29c2c5812a802b))) (q (q (w 0x4d41c140178a9a 0x6638884eb0ac6 0x5f400b80150bc1 0x17b42f485dd0bd6) (w 0x5600185e5025a 0x2f42ee88f301ed 0xc2f4812d0732 0x3dc0cd81868083)) (q (w 0x10fc02083010512 0x179409685e90bba 0x541cc80bd0006 0x3dc13088f28083) (w 0x168c3b585e280d3 0x1a446084ad0556 0x4b42fb817d090e 0xd407b40698006)))))) (q (q (q (q (q (w 0xe64020810900d2 0x17a40968015017a 0x5600185e50bba 0x165c2a1833f1149) (w 0x543a24035826e 0xe00185e90006 0x12641d387b50e15 0x169200ac003110e)) (q (w 0x113c0cf83d50302 0xc54175400f801e 0x9e416f84b90436 0x14e41ac819f0536) (w 0xbaa007c003001e 0x104c02a404184a6 0x20740088153102a 0xc10088a106e6))) (q (q (w 0x20744c688a280ab 0x1a600188a10402 0xeb41d087b51445 0x67c0e3839306da) (w 0xbd403e408f8006 0x158c2b683850172 0x5f428685090a32 0x9f419640af8006)) (q (w 0x31643585508183 0x12ec10283070249 0xe0c1a981ab03b6 0x67c0be84eb0ac6) (w 0x4cc00140cb8006 0x286050869081b7 0x71434a83f50cfd 0x31409281090142)))) (q (q (q (w 0x5f4208846f0e26 0x5bc04580c30006 0x1c4c0bc8a1c8143 0x5bc06d84110142) (w 0xb6c0d140a18006 0x6144e5823704c2 0x152062c00b0316 0x3141798553050a)) (q (w 0x22c06180030142 0x1044156831280ab 0x5600180150143 0xbcc062c7410aa5) (w 0x5602a80150006 0x84c0b081ff1315 0x126c13c824713ee 0xc447837506e2))) (q (q (w 0x213417a806c80ab 0x119c3e3833f00ea 0x10b402a81cb03c6 0x3d407983b10256) (w 0xafc30380e7015e 0x258c06181a907d2 0x271435d86450d6e 0x141c1cb81090556)) (q (w 0x276407886bd049a 0x9e400a879f0f42 0xc447836d06e2 0x70c13881f480ab) (w 0x1fc15f82330a4a 0x1d417880af0a32 0x1cc08b812b0e9a 0x11744c581e900ba))))) (q (q (q (q (w 0x106c17580550866 0x191435b80c302fa 0x42415589c50d76 0x1af41268507072e) (w 0x1e7c3d089d901e2 0x1560018279002a 0x91424d80470741 0x15409e834f0972)) (q (w 0x141c1cb896304f2 0x3c435e8003049a 0x543cf87a113b2 0x15c33180c10c8e) (w 0xe5c08489630af6 0x1af4001824d0a0e 0x1e7c3d089d901e2 0xebc4974047802a))) (q (q (w 0x3c44e280470052 0x276412686bd0f3e 0x42200ac0150f42 0xe8c44085cf0922) (w 0x99c0d5853f0a1a 0x232425c80cb01e2 0x12c423b85a70ba6 0x5cc0cf8053001e)) (q (w 0xfe400a800302de 0x1aa007c08b0186 0x116c24581d90082 0x7740e983190756) (w 0x232a014c4a707ca 0x1a40fc8285036a 0x31c078855309ce 0xc01484770ba6)))) (q (q (q (w 0x54045800f0083 0xa402089b8801f 0x54007808f0006 0x266c10e8860801f) (w 0x5cc001829b0302 0x32c29f89ae8083 0xc24980410cc6 0x7f425f40418186)) (q (w 0x11e35e81890c8e 0x1074095805d0989 0x2b429d833f0a12 0x11c3318267135e) (w 0x30c0be82ab0082 0x35408486450d6e 0xc3d089d901e2 0x99c04e40418d7a))) (q (q (w 0x19ec04780470cc6 0x1af43cf80f10082 0x5400787a113b2 0x99c025400f8006) (w 0x18a430f861d0732 0x5cc22f80a10266 0x1894313800302fa 0x2504509890a802b)) (q (w 0xc00a879705e6 0x1e5200ac00f0c42 0xc200ac015001e 0x90a007c015001e) (w 0x166c007401583f2 0x1061f280c6801f 0xc05e89750731 0x5c06d85e08097))))))))) (q (q (q (q (q (q (q (w 0xc0be84110096 0x17a42ee85eb0bca 0x7e4509404b801e 0x11542f982f30bbe) (w 0x12c00785e90006 0x29400781390bda 0x14c3a2404b801e 0x4c00785e90006)) (q (w 0x17ca02ac00f0bd2 0x17a400184550052 0x4c007804b00aa 0x572001c00f0bd2) (w 0x1c9c0818105031a 0x692007c0250496 0x4ac00d80e700a2 0xdea009c1b9024e))) (q (q (w 0x10a012c41105c6 0x53c40b40438592 0x12e312833f068e 0x1461ff88e502f1) (w 0x89c00386d71232 0x156001818b08fe 0x12d406981631231 0x79c2a5853d1122)) (q (w 0x62c23f80550202 0x14448540558006 0x89c003847f1232 0x152028c0030316) (w 0x170202ac00b0286 0x1342a681ff0ca2 0x13dc0cb83ff017a 0x19f433d82270312)))) (q (q (q (w 0x62c005808b0b4e 0x66427040578006 0xe3c007402d805a 0x1a6016800f86be) (w 0xc10882771321 0xbcc0fc866480d7 0x37a03ac54d0256 0x7e403fc647017e)) (q (w 0xb4034800b00ea 0x15c035818b03ce 0x62c0ff81e6805b 0x2f4268877480d3) (w 0x79c0358069005a 0x1d32016c18b00ae 0x7b4084805d0556 0x1340dd897103de))) (q (q (w 0xffc0b281cb017a 0x15e0c58003032e 0x26d40fb814d00e5 0x272c11b88ad0346) (w 0x1c48c817900ae 0x62c001828b044e 0x26c426a82ee80af 0x174c33f87270372)) (q (w 0x2c0c58057005a 0x39c38b8994805b 0xa1c041870680d3 0xdfc24480a3013e) (w 0x6e403482b7119e 0x1a633181250006 0x1e40b382a70415 0x9cc09580cd00ca))))) (q (q (q (q (w 0x3d42bb85450a26 0xd1c2a783db01e6 0x18e433481a50b7e 0xe9c05540658cc6) (w 0x2dc11f823506fa 0x42203ac35b0006 0x2142ff8225007e 0x1d407080e302a2)) (q (w 0x2144175863b016e 0x7fc08f858511be 0x84001822f00ca 0x6c43de403f824a) (w 0x2f401f82fd03f2 0xbcc034865d01ae 0x1de4464865f0cc6 0xb401086730cce))) (q (q (w 0x19ec00b8676807f 0x181a034c0cf0cfa 0x17408589350126 0x5e40f782a301ce) (w 0x49c095830d05e6 0x15c419882d3059e 0x211400c853f0a1a 0x8406780170d82)) (q (w 0x158c19a838480eb 0x4c053850d117a 0x1d434f869108ee 0x8401f80cf001e) (w 0x220c0844075805a 0x14ec0f080430107 0x142c28483b30a66 0x175c45a881301de)))) (q (q (q (w 0x1bac10480cf034e 0x472021c38f0d82 0x10e4059816b0482 0x21411189e4810b) (w 0x214401e815105d6 0x10c0ff811f0b0a 0x1a7c02f861505e6 0xe241af838f084a)) (q (w 0x1a410480cf0006 0xfc016802100ea 0x22f403b806c8087 0x7c07980f505a6) (w 0xb343b7853f0ae2 0x1b044228a070032 0x8406780170c8a 0x18445e401f8412))) (q (q (w 0x7c34f8691014e 0x33c03a80690086 0x10e0168021007e 0x4e010806f0025) (w 0x424294853b026d 0x4c33f87d9132e 0x1b7c34a877d0ba6 0x8401f80cf0086)) (q (w 0x4cc4e54013805a 0xc13f818b04aa 0x35c1c481ce805b 0x169c33d8677019e) (w 0x232201fc0210cba 0x5e40124043839e 0xd4c1074025839e 0x15b448283830c0e)))))) (q (q (q (q (q (w 0x143428481090ac6 0x6c3fa83290632 0x1a60bc885680c3 0x49400b847100c2) (w 0xc0128389073a 0x494012406d8042 0x11c40dc832280df 0x33c012806d08ee)) (q (w 0xb4010803f00de 0x15c005402d8006 0x15e1c48024807f 0x170a021c1250085) (w 0xf6c19f83470686 0x10c0678017014e 0x10e01680e900ae 0x1b638e817507e5))) (q (q (w 0x171c3ed80c90211 0xfec22c81ef00fe 0xfe419781190882 0x10941cd839d0d6e) (w 0x15c00184710632 0x17c303839d0872 0x9407480cf0412 0x941ce80690006)) (q (w 0xfc02186910cc6 0x960098003005a 0x22d415582090581 0x19c33f81090cce) (w 0x14443ed852b1136 0x10242e581a90372 0xc8c22081ef084e 0xcbc18c83270232)))) (q (q (q (w 0xe741cd8471086a 0x174c20882f3039e 0x9436286950d6a 0x242a009c0030026) (w 0x1632012c18900d6 0x12b41868485021e 0x14fc2a187110eae 0x1884012864b0662)) (q (w 0x963138635071e 0x163408482ab086d 0x26444b8843b040a 0x9dc0b281cb029a) (w 0x246448583dd07fe 0xc0c580070312 0x422016c61f05e6 0x643ec853f026e))) (q (q (w 0x1e5c0ca80348033 0x42201ac627071e 0x187401a858d0cae 0x9430f802d0c96) (w 0x1e5c3108635071e 0x20a012c2f30c4e 0x250439685450e6a 0xcbc191857703de)) (q (w 0xe6c23883db086a 0x1e740e78389073a 0x1e5c31480250096 0x4e00180130c42) (w 0xc045809b0a95 0x272c13d84f6804b 0xbcc23e402d8006 0x40401988cf054a))))) (q (q (q (q (w 0x4c48089fd00aa 0x10bc23040338372 0x10340a440358852 0xd448c887b02f6) (w 0x234042810d090e 0x2d41d88059099a 0x190417580fb06b6 0xf42c288510872)) (q (w 0xe3c0ff82f3023e 0x33c09780030286 0x15426d82090392 0xcc03d890113fa) (w 0xe2404240338026 0x16401a84cd11c2 0x3ec1ad80b50762 0xbec21c864f05d6))) (q (q (w 0x47c01e858510a2 0xcc3be82f303fe 0xc02a84db019e 0x24044fe81c9025e) (w 0x4c13780130e12 0x73c08c84708067 0xcc00989010006 0x2382019c01304de)) (q (w 0x1c2432580bd071e 0x68401a80d90156 0x2d408e83b100b2 0xbac05880fb06b6) (w 0x214417d84390a4e 0x47c01e84db0b0a 0x724097805103fe 0xec314890113fa)))) (q (q (q (w 0xc01986210026 0x82009c0330f2e 0x5fc0164025804a 0x1cc393402d89ee) (w 0x6e411e854b131e 0x271400183ff005a 0xadc3838488805b 0xce0dc892f075e)) (q (w 0x934016824d0af6 0x131406886e4805b 0x1cc00183ff11ea 0x1e4e28003000e) (w 0x1241c7801f11b1 0xb414580070f3e 0x9344e289f5004a 0x7e00989d90026))) (q (q (w 0x644051891713d1 0x8f4467858908d6 0x1f443c1899500e2 0x271400181b910b6) (w 0x1332016c9f503fe 0xd600183ff010e 0x10c406b403b938a 0x1e7c0248457071e)) (q (w 0x33c00c403f8026 0x1b043318845071e 0x2714012803f0d22 0x27d4016803b0af6) (w 0x4c126801f03fe 0xea00cc01313b2 0x56200fc1ff1286 0x156c25d80258836))))))) (q (q (q (q (q (q (w 0x4a40988032805b 0x934283800308e2 0x1e00f80068067 0x12f425d80250a71) (w 0x1a14130817108e2 0x7e00189df08ae 0x12ec38d81590c8d 0x21d41cb817108e2)) (q (w 0x14ac01640258006 0x5c42388191099a 0x7fc00f402d8006 0xcc0038025005a) (w 0x93400c89430a0e 0x1e00987950026 0x1e00380130d79 0x1c009814113d9))) (q (q (w 0x2462003c01313b2 0x962004c0090a8e 0xc0c582770302 0x67c4b74013800e) (w 0x6600380030502 0x26200fc0870005 0x93c1ed82ff0046 0x14a43ab838511fe)) (q (w 0x150c24b83b901ea 0x1d242b482330a76 0xb0a011c2690556 0x12341e383cf08e2) (w 0x3fa012c0070006 0x5142b4403383fe 0xee23b83671192 0x1c0b780970901)))) (q (q (q (w 0x57c0ff8934807f 0x27141d5821d07c2 0x10e00381dd0296 0xd3411d821b03b5) (w 0x24442348405035e 0x2382025c173000e 0x2324067805184d2 0x1004018835f06ce)) (q (w 0x253407c82fb0096 0x14045811f03fe 0x10c003801302e6 0x12e00c80030002) (w 0x1c0ee89430011 0xbc110877480ab 0x1504026876102d2 0x1c02281ff01da))) (q (q (w 0xad4019402f8316 0x15e003844b0067 0xec06780171325 0x27f4018835f1192) (w 0xee0458007000a 0x17e0ff80570999 0xea033c8ad0011 0x402a802f00be)) (q (w 0x44201dc04b0006 0x15c224405f84fe 0xc0fb805f000e 0x19c01d802900af) (w 0x1c00180010096 0x1dcc0ad894c8077 0x1c0b6818303f6 0xc000804b00bf))))) (q (q (q (q (w 0xec02a85d28097 0x12c001800100be 0x484283805a8077 0xfdc4e283ad0746) (w 0x1c0ee814b0086 0x10e00180b302e6 0x12e00383cd0921 0x19743bc80650ce5)) (q (w 0x2e202ac08b0cbe 0x7403e85670aee 0x14c43fe83ef02aa 0x1d9438687670466) (w 0x169c13480cf0556 0xd7c23b83671192 0x42404580070062 0x1441b3401d9202))) (q (q (w 0x154067835f08ee 0x2404009822f0116 0x24441f384010062 0x1c00e81ef129a) (w 0xec025801302e6 0x3e4241816a8027 0xf408f81ff0872 0x2cc0b9801302a2)) (q (w 0x10c00380030076 0x174a009c0190076 0x76009803b0086 0x4c00e80530ba5) (w 0x7342524013800e 0x249c21983af074a 0x6c42e480a911f2 0x19c00381dd03a6)))) (q (q (q (w 0x18d440485d6803b 0xe7c45e40438d16 0x80c1d880e70086 0x424039890f040a) (w 0xf2c206833f11d2 0xccc1308321009a 0x7e43e3846508ce 0x2c0458007008a)) (q (w 0x1bbc02e89b50b92 0xbc48080030316 0xec009801d00ce 0xbe1e688928017) (w 0x10e41ec833f0ae9 0x191401140438766 0x169c06780170d6e 0xd7c23b83671192))) (q (q (w 0x3ec08d40458062 0x22c00380448097 0x10e402540458212 0x16401e811f13de) (w 0x11409789010072 0xbc01d800303f2 0x4c00e80670016 0xec00e85d30076)) (q (w 0x20b4021400b8026 0x1cc02783b10766 0x186c0c68485042a 0x1c1c21d894b108e) (w 0x14142328387036a 0x424040841103f2 0xa401280070056 0x4c033803b000e)))))) (q (q (q (q (q (w 0x1c01480570016 0x174c005801300ce 0x1c009800b0052 0x2c05f80c68017) (w 0x10fc0ff84228017 0x4fc1d581d88027 0x7600388ad08fa 0x2c00180130001)) (q (w 0x124444a801c8027 0x7c0038013079a 0x7fc46f80348027 0xc000802593ea) (w 0x15cc18640018016 0xd4c40080368053 0xecc1da83b100da 0x19142e3838f0052))) (q (q (w 0x3dc02482ab0d6e 0xc2014c08b0af6 0xa43cf402b800e 0x424480800b0056) (w 0xc6c0a6843b13b2 0xffc39487e1017a 0x2c00182770956 0x72009c0070026)) (q (w 0x4005801313ea 0x600f800b004a 0x9c089811501c1 0x67417480730762) (w 0x127c3c0814d11d2 0x39421f83eb13fe 0x74001856f03fa 0x441e68491112a)))) (q (q (q (w 0x2543314013800e 0x10fc019401f819e 0x111c1214025800e 0x4e0128012804f) (w 0x19ec360838f0045 0x35a011c6b70c8a 0x8c0458049071e 0x23643cf81090116)) (q (w 0x2c0458007003e 0x1c01880130002 0x2c4ec800b0366 0x11c422283be8003) (w 0x1c00183c9073a 0xffc1b484708027 0x3dc023802386b2 0x2c07e8003000e))) (q (q (w 0x1c01140258002 0x8844a740238006 0x1ca4003876902d2 0x7ec25f40298006) (w 0x9fc0118029003a 0x9401540238006 0x8e00080231202 0x4c14182810039)) (q (w 0x1e2009c003004e 0x7bc3a680c900c6 0xafc23380f301ea 0x19142e381a9067e) (w 0xc8c03682ab0d6e 0x15ec09280170882 0x11c421c83190f3e 0x4240018389073a))))) (q (q (q (q (w 0x7c00580010026 0x44003808b0046 0x14dc00a801c8023 0x5600180070942) (w 0x2c00080230022 0x90c428802c8023 0x2c000801103fe 0xc400581b30046)) (q (w 0x1af400589d9000e 0xeb423a40018016 0x1c0b1815f0522 0x344081825c8017) (w 0x87c044890f0016 0x72005c003000e 0xfc0ee80bf0cde 0x1c00284770202))) (q (q (w 0x120400440058002 0x1c0ee80bf0cde 0x76c0c984d08013 0xd4c19f848508d2) (w 0xe0c1ed84ad081a 0x159c2bb85a303aa 0xd9c06782690a62 0x1c00780051192)) (q (w 0x4004800b0042 0x400485d30056 0x26540f28914800b 0x24ec39981f700e2) (w 0x312004c007035a 0x1400380410032 0xeb40ed40058002 0x1c0c98865054a)))) (q (q (q (w 0x2c46b400f8372 0x1e7a008c0050002 0x1400d84ed0176 0x400580210022) (w 0x12b2008c0050d7a 0x159c2d183830276 0x33c04e853107c6 0x1b043318845071e)) (q (w 0x8400380110d22 0xac000800b000a 0x5200bc00513b2 0x14000800b0712) (w 0x7040064015802e 0xbc4048847109d2 0x541c283d700c2 0x99413185630ada))) (q (q (w 0x274084850d0a12 0x1c009801b001e 0x1adc34880170006 0x33c00286bb0c8a) (w 0x2c01080110cc6 0xc400286bd0002 0xe00289d9000e 0x60c0fd8783018d)) (w 0xfc480800900ce 0x400189fd0202 0x30366 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h87 h95 h96 h97 h103 h109 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082233 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1224 120),Z2624,Z3945⟩,⟨Z378,Z1436,(R (R Z2961 u123 123) u125 125),Z4057⟩,⟨(R u109 Z654 109),(R u34 Z1810 34),Z3439,Z4167⟩,⟨(R u87 Z949 87),(R (R Z2191 u47 47) u59 59),Z3799,(R u87 Z949 87)⟩⟩,⟨⟨(R u1 Z102 1),Z1277,Z2693,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z3015,(R Z4078 u96 96)⟩,⟨Z722,(R u34 Z1918 34),Z3524,Z722⟩,⟨(R u82 Z1000 82),(R (R Z2271 u107 107) u112 112),Z3863,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1331 82),(R u120 Z2782 120),(R Z3988 u96 96)⟩,⟨Z518,Z1545,Z3177,(R Z4112 u103 103)⟩,⟨Z786,Z2015,Z3617,Z786⟩,⟨Z1076,Z2349,Z3902,Z1076⟩⟩,⟨⟨Z304,Z1394,(R u120 Z2904 120),Z4036⟩,⟨Z614,(R u98 Z1736 98),Z3319,(R Z4140 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3716,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,Z2525,Z3923,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1248,(R (R Z2645 u119 119) u123 123),(R Z3950 u107 107)⟩,⟨Z403,(R Z1446 u96 96),Z2989,Z4062⟩,⟨Z680,(R u98 Z1826 98),Z3460,Z680⟩,⟨(R u87 Z960 87),Z2223,Z3823,(R u87 Z960 87)⟩⟩,⟨⟨(R u65 Z126 65),Z1285,Z2732,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u65 Z452 65),Z1503,(R (R Z3092 u59 59) u64 64),Z4091⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),Z3572,(R (R Z748 u31 31) u47 47)⟩,⟨Z1023,(R u109 Z2307 109),Z3873,Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1341,(R u120 Z2793 120),(R Z3995 u107 107)⟩,⟨Z525,Z1617,(R (R Z3200 u61 61) u64 64),(R Z4117 u107 107)⟩,⟨Z792,Z2026,Z3632,Z792⟩,⟨(R u18 Z1088 18),(R u109 Z2363 109),(R Z3907 u107 107),(R u18 Z1088 18)⟩⟩,⟨⟨Z315,Z1401,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4042⟩,⟨Z619,(R u98 Z1742 98),Z3328,Z4148⟩,⟨(R u82 Z902 82),(R u34 Z2135 34),Z3745,(R u82 Z902 82)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z3928 u103 103),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1262,(R u120 Z2678 120),Z3956⟩,⟨(R u1 Z417 1),(R (R Z1471 u31 31) u61 61),Z2997,(R (R Z4067 u96 96) u103 103)⟩,⟨Z695,(R u98 Z1836 98),Z3465,Z695⟩,⟨Z967,Z2230,Z3841,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),(R (R Z2747 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨Z486,Z1510,Z3111,Z4101⟩,⟨Z778,(R u98 Z1948 98),Z3589,Z778⟩,⟨(R u87 Z1053 87),(R (R u109 Z2327 109) u125 125),Z3879,(R u87 Z1053 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),Z2804,Z4006⟩,⟨Z541,(R (R Z1630 u31 31) u64 64),Z3223,(R Z4122 u107 107)⟩,⟨Z814,(R (R Z2059 u103 103) u112 112),Z3639,Z814⟩,⟨(R u82 Z1107 82),Z2375,Z3912,(R u82 Z1107 82)⟩⟩,⟨⟨(R u87 Z332 87),Z1411,(R (R Z2934 u59 59) u61 61),Z4047⟩,⟨Z626,Z1754,Z3341,Z4153⟩,⟨(R u82 Z909 82),(R u98 Z2154 98),Z3760,(R u82 Z909 82)⟩,⟨Z1196,(R u98 (R u82 Z2577 82) 98),Z3934,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1268,Z2682,(R Z3961 u79 79)⟩,⟨(R u1 Z424 1),Z1481,Z3004,(R Z4073 u96 96)⟩,⟨Z718,(R u109 Z1886 109),Z3495,Z718⟩,⟨(R u18 Z985 18),Z2242,Z3858,(R u18 Z985 18)⟩⟩,⟨⟨Z172,(R u82 Z1322 82),(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨(R Z509 u66 66),Z1533,(R (R Z3119 u123 123) u128 128),(R Z4107 u103 103)⟩,⟨Z782,(R u55 Z1968 55),Z3613,Z782⟩,⟨(R u87 Z1064 87),Z2343,(R Z3897 u79 79),(R u87 Z1064 87)⟩⟩,⟨⟨Z287,(R (R Z1389 u95 95) u123 123),(R (R u55 (R Z2829 u23 23) 55) u56 56),Z4014⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),(R Z4135 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2096 109),Z3684,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2459 u47 47) u64 64),Z3917,(R u82 Z1115 82)⟩⟩,⟨⟨Z369,Z1424,Z2948,Z4051⟩,⟨Z650,Z1782,Z3395,Z4159⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2161 98),Z3765,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2594,Z3939,(R u120 (R u87 Z1212 87) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u120 Z1227 120),Z2630,(R Z3946 u96 96)⟩,⟨Z384,Z1440,(R (R Z2964 u123 123) u125 125),Z4058⟩,⟨(R u109 Z663 109),(R u34 Z1812 34),Z3445,(R u109 Z663 109)⟩,⟨(R u87 Z950 87),(R (R Z2193 u47 47) u59 59),Z3813,(R u87 Z950 87)⟩⟩,⟨⟨(R u1 Z104 1),Z1280,Z2697,(R Z3967 u79 79)⟩,⟨(R u65 Z446 65),Z1500,Z3016,(R Z4079 u103 103)⟩,⟨Z723,(R u34 Z1922 34),Z3525,Z723⟩,⟨(R u82 Z1007 82),(R u111 (R u109 Z2303 109) 111),Z3864,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R u120 Z2783 120),Z3991⟩,⟨Z519,Z1546,Z3196,(R Z4113 u103 103)⟩,⟨Z787,Z2016,Z3618,Z787⟩,⟨(R u18 Z1077 18),(R Z2354 u45 45),(R Z3903 u96 96),(R u18 Z1077 18)⟩⟩,⟨⟨Z305,Z1395,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z4038 u103 103)⟩,⟨Z615,(R u98 Z1737 98),Z3321,Z4142⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3719,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u87 Z1156 87),(R Z2537 u97 97),Z3924,(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,(R (R Z2646 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R u1 Z408 1),Z1447,Z2992,Z4063⟩,⟨Z681,(R u98 Z1827 98),Z3462,Z681⟩,⟨(R u87 Z961 87),Z2224,Z3830,(R u87 Z961 87)⟩⟩,⟨⟨(R u65 Z127 65),Z1286,Z2733,(R Z3973 u79 79)⟩,⟨Z455,Z1504,(R (R Z3093 u59 59) u64 64),Z4093⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),Z3575,(R (R Z749 u31 31) u47 47)⟩,⟨(R Z1046 u23 23),(R u111 (R u109 Z2313 109) 111),Z3874,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),(R u120 Z2794 120),(R Z3996 u107 107)⟩,⟨Z529,(R Z1627 u31 31),(R (R Z3201 u61 61) u64 64),(R Z4118 u107 107)⟩,⟨Z793,Z2029,Z3633,Z793⟩,⟨(R u18 Z1089 18),(R u109 Z2364 109),(R Z3909 u112 112),(R u18 Z1089 18)⟩⟩,⟨⟨Z318,Z1404,Z2912,Z4043⟩,⟨Z620,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3333,Z4149⟩,⟨(R u82 Z903 82),(R u34 Z2137 34),Z3756,(R u82 Z903 82)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),(R Z3929 u107 107),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1264,(R u120 Z2679 120),Z3958⟩,⟨(R u1 Z420 1),(R (R Z1473 u31 31) u61 61),Z2998,(R (R Z4068 u96 96) u107 107)⟩,⟨Z700,(R u98 Z1837 98),Z3467,Z700⟩,⟨(R u18 Z981 18),Z2233,Z3848,(R u18 Z981 18)⟩⟩,⟨⟨Z147,(R u18 Z1305 18),(R (R Z2748 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨Z497,Z1513,Z3112,(R (R Z4103 u103 103) u107 107)⟩,⟨Z779,(R u98 Z1950 98),Z3591,Z779⟩,⟨Z1058,Z2329,Z3881,Z1058⟩⟩,⟨⟨(R u65 Z239 65),Z1369,(R u63 (R u55 Z2817 55) 63),Z4008⟩,⟨Z546,(R (R Z1631 u31 31) u64 64),(R (R Z3224 u125 125) u128 128),(R Z4123 u107 107)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2064,Z3641,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1109 82),Z2446,Z3913,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1412,(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨Z630,Z1763,Z3352,Z4155⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3762,(R u82 Z910 82)⟩,⟨Z1199,(R u98 (R u82 Z2583 82) 98),Z3935,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1271,(R u120 Z2690 120),(R Z3962 u79 79)⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),Z3007,(R Z4074 u96 96)⟩,⟨Z719,(R u109 Z1898 109),Z3496,Z719⟩,⟨(R u82 Z997 82),Z2265,Z3859,(R u82 Z997 82)⟩⟩,⟨⟨Z184,(R u82 Z1323 82),Z2753,Z3984⟩,⟨(R Z510 u66 66),Z1534,(R (R Z3120 u123 123) u128 128),(R Z4108 u103 103)⟩,⟨Z783,(R u55 Z1977 55),Z3614,Z783⟩,⟨(R u87 Z1065 87),Z2344,Z3898,(R u87 Z1065 87)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1390 u95 95) u123 123),(R u120 Z2897 120),Z4016⟩,⟨Z588,(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),(R Z4136 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2097 109),Z3697,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),(R (R Z2460 u47 47) u64 64),Z3918,(R u82 Z1119 82)⟩⟩,⟨⟨Z372,Z1428,Z2958,(R Z4053 u103 103)⟩,⟨(R u109 Z651 109),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3399,Z4160⟩,⟨Z917,(R u98 Z2163 98),Z3773,Z917⟩,⟨(R u87 Z1214 87),(R u55 Z2595 55),(R Z3940 u79 79),(R u87 Z1214 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨Z397,(R Z1441 u96 96),Z2965,Z4059⟩,⟨(R u109 Z664 109),(R u34 Z1813 34),Z3452,(R u109 Z664 109)⟩,⟨Z952,(R (R Z2195 u47 47) u59 59),Z3816,Z952⟩⟩,⟨⟨(R u65 Z115 65),Z1282,Z2700,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u65 Z447 65),Z1501,Z3017,(R Z4081 u107 107)⟩,⟨Z735,(R u34 Z1923 34),Z3550,Z735⟩,⟨(R u82 Z1009 82),(R u111 (R u109 Z2304 109) 111),Z3866,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1334 82),Z2787,(R Z3993 u103 103)⟩,⟨Z522,(R Z1548 u96 96),(R (R Z3198 u61 61) u64 64),(R (R Z4115 u107 107) u112 112)⟩,⟨Z789,Z2018,Z3619,Z789⟩,⟨(R u18 Z1081 18),(R u109 Z2361 109),Z3904,(R u18 Z1081 18)⟩⟩,⟨⟨Z307,Z1399,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4039 u107 107)⟩,⟨Z617,(R u98 Z1739 98),Z3325,Z4144⟩,⟨(R u18 Z890 18),(R u34 Z2125 34),Z3722,(R u18 Z890 18)⟩,⟨(R u87 Z1161 87),(R Z2538 u97 97),(R Z3925 u96 96),(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1254,Z2647,Z3953⟩,⟨(R u1 Z411 1),(R (R Z1469 u31 31) u61 61),Z2994,Z4064⟩,⟨Z692,(R u98 Z1828 98),Z3463,Z692⟩,⟨(R u87 Z962 87),Z2228,Z3833,(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1287,Z2736,(R Z3974 u79 79)⟩,⟨Z472,Z1506,(R (R Z3094 u59 59) u64 64),Z4097⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1942 98),Z3578,(R (R Z750 u31 31) u47 47)⟩,⟨(R u87 Z1051 87),(R u111 (R u109 Z2315 109) 111),Z3875,(R u87 Z1051 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),(R u120 Z2795 120),(R Z3999 u112 112)⟩,⟨Z530,(R (R Z1628 u31 31) u64 64),Z3220,(R Z4119 u107 107)⟩,⟨Z796,(R u120 Z2053 120),Z3635,Z796⟩,⟨(R u18 Z1093 18),(R u109 Z2365 109),Z3910,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z323 u23 23),Z1406,Z2922,Z4044⟩,⟨Z621,Z1746,Z3337,Z4150⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3758,(R u82 Z906 82)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1265,(R u120 Z2680 120),Z3959⟩,⟨(R u1 Z421 1),Z1478,Z3001,(R (R Z4070 u96 96) u112 112)⟩,⟨Z703,(R u98 Z1839 98),Z3488,Z703⟩,⟨(R u18 Z982 18),Z2235,Z3849,(R u18 Z982 18)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1316 82),(R (R Z2750 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨Z498,Z1516,Z3113,(R (R Z4105 u103 103) u112 112)⟩,⟨Z780,(R u55 Z1964 55),Z3595,Z780⟩,⟨Z1059,Z2341,Z3895,Z1059⟩⟩,⟨⟨Z244,Z1370,(R u63 (R u55 Z2820 55) 63),Z4011⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2086 u45 45),Z3644,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2456 u47 47) u64 64),Z3915,(R u82 Z1113 82)⟩⟩,⟨⟨Z353,Z1413,Z2946,Z4049⟩,⟨Z632,Z1766,Z3355,Z4156⟩,⟨(R u82 Z912 82),(R u98 Z2158 98),Z3763,(R u82 Z912 82)⟩,⟨(R (R Z1205 u23 23) u56 56),(R u98 (R u82 Z2586 82) 98),Z3937,(R (R Z1205 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1273,(R u120 Z2691 120),(R Z3964 u79 79)⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),Z3010,(R Z4076 u96 96)⟩,⟨Z720,(R (R Z1901 u97 97) u103 103),Z3505,Z720⟩,⟨(R u82 Z998 82),Z2269,Z3860,(R u82 Z998 82)⟩⟩,⟨⟨Z185,(R u82 Z1325 82),(R Z2776 u56 56),Z3985⟩,⟨Z512,Z1535,(R (R Z3122 u123 123) u128 128),(R Z4109 u103 103)⟩,⟨Z784,(R Z1980 u47 47),Z3615,Z784⟩,⟨Z1069,Z2345,Z3899,Z1069⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R u120 Z2898 120),Z4034⟩,⟨Z590,(R u34 (R Z1729 u2 2) 34),Z3317,(R Z4138 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2109 109),Z3703,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2488,(R Z3919 u79 79),(R u82 Z1120 82)⟩⟩,⟨⟨Z375,Z1429,(R (R Z2959 u123 123) u125 125),(R Z4054 u107 107)⟩,⟨Z652,Z1799,Z3417,Z4161⟩,⟨(R Z940 u23 23),Z2166,Z3774,(R Z940 u23 23)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R u55 Z2600 55),Z3941,(R u120 (R u87 Z1215 87) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1242,(R (R Z2642 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z400,(R Z1442 u96 96),Z2966,Z4060⟩,⟨Z678,(R u34 Z1814 34),Z3456,Z678⟩,⟨Z953,(R (R Z2196 u47 47) u59 59),Z3818,Z953⟩⟩,⟨⟨(R u65 Z125 65),Z1283,(R u55 Z2701 55),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u65 Z449 65),Z1502,Z3071,(R Z4085 u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),Z3561,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R u111 (R u109 Z2306 109) 111),Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1337,Z2788,(R Z3994 u103 103)⟩,⟨Z524,(R Z1552 u96 96),(R (R Z3199 u61 61) u64 64),(R Z4116 u107 107)⟩,⟨Z791,Z2020,Z3620,Z791⟩,⟨(R u18 Z1087 18),(R u109 Z2362 109),(R Z3906 u103 103),(R u18 Z1087 18)⟩⟩,⟨⟨Z309,Z1400,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z4041 u112 112)⟩,⟨Z618,(R u98 Z1740 98),Z3327,Z4147⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2128 34),Z3724,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2539 u97 97),Z3926,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1259,(R Z2670 u56 56),Z3955⟩,⟨(R u1 Z415 1),(R (R Z1470 u31 31) u61 61),Z2995,(R Z4065 u96 96)⟩,⟨Z694,(R u98 Z1829 98),Z3464,Z694⟩,⟨Z963,Z2229,Z3840,Z963⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2745,(R Z3975 u79 79)⟩,⟨(R Z484 u2 2),Z1508,(R (R Z3096 u59 59) u64 64),Z4099⟩,⟨Z777,(R u98 Z1943 98),Z3579,Z777⟩,⟨(R u87 Z1052 87),(R u111 (R u109 Z2317 109) 111),Z3878,(R u87 Z1052 87)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),Z2799,(R Z4000 u112 112)⟩,⟨Z531,(R (R Z1629 u31 31) u64 64),Z3221,(R Z4121 u107 107)⟩,⟨Z797,(R u120 Z2056 120),Z3637,Z797⟩,⟨(R u82 Z1103 82),Z2374,Z3911,(R u82 Z1103 82)⟩⟩,⟨⟨(R u87 Z329 87),Z1407,(R (R Z2933 u59 59) u61 61),Z4045⟩,⟨Z624,Z1751,Z3339,Z4152⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3759,(R u82 Z907 82)⟩,⟨Z1182,(R u34 (R u18 Z2561 18) 34),Z3933,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1267,Z2681,Z3960⟩,⟨(R u1 Z423 1),Z1479,Z3003,(R Z4072 u96 96)⟩,⟨Z716,Z1852,Z3491,Z716⟩,⟨(R u18 Z984 18),Z2240,Z3854,(R u18 Z984 18)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1319 82),(R Z2751 u125 125),(R Z3980 u79 79)⟩,⟨Z501,Z1532,(R (R Z3118 u123 123) u128 128),(R Z4106 u103 103)⟩,⟨Z781,Z1965,Z3596,Z781⟩,⟨(R u87 Z1063 87),Z2342,Z3896,(R u87 Z1063 87)⟩⟩,⟨⟨Z275,Z1381,(R u63 (R u55 Z2823 55) 63),Z4012⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),(R Z4134 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2089 u45 45),Z3680,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),(R (R Z2458 u47 47) u64 64),Z3916,(R u82 Z1114 82)⟩⟩,⟨⟨Z363,Z1423,Z2947,(R Z4050 u96 96)⟩,⟨(R Z643 u45 45),Z1769,Z3385,Z4157⟩,⟨(R u82 Z914 82),(R u98 Z2160 98),Z3764,(R u82 Z914 82)⟩,⟨(R u87 Z1211 87),(R u98 (R u82 Z2587 82) 98),Z3938,(R u87 Z1211 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,(R u120 Z2692 120),(R Z3965 u79 79)⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),Z3013,(R Z4077 u96 96)⟩,⟨Z721,(R u34 Z1916 34),Z3521,Z721⟩,⟨(R u82 Z999 82),(R (R Z2270 u107 107) u112 112),Z3861,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1329 82),(R u120 Z2781 120),Z3986⟩,⟨Z513,Z1536,(R Z3123 u128 128),(R Z4111 u103 103)⟩,⟨Z785,Z2011,Z3616,Z785⟩,⟨Z1074,Z2348,Z3901,Z1074⟩⟩,⟨⟨Z302,(R (R Z1393 u95 95) u123 123),(R u120 Z2901 120),(R Z4035 u96 96)⟩,⟨Z612,(R u98 Z1735 98),Z3318,(R Z4139 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3706,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),Z2511,Z3921,(R u82 Z1121 82)⟩⟩,⟨⟨Z377,Z1430,(R (R Z2960 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨(R u109 Z653 109),(R u34 Z1800 34),Z3437,Z4165⟩,⟨(R u87 Z948 87),Z2185,Z3794,(R u87 Z948 87)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R u55 Z2613 55),Z3944,(R u120 (R u87 Z1218 87) 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
