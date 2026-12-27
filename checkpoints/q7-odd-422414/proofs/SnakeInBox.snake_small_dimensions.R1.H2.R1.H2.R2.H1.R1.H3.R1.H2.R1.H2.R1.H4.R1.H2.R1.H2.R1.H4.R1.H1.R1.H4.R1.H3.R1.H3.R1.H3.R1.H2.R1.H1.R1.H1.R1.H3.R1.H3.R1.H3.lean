import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2499601 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 1712333) (lf 16980549869)) (node (node (lf 5301723143) (lf 16912449637) (lf 5301723143) (lf 5301723143)) (lf 401449) (lf 2007253) (lf 3375425)) (node (lf 118209782145159) (lf 101717107875993) (lf 778331) (lf 3375473)) (node (lf 6509830161) (lf 47834058006599) (lf 129207784521898) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 128655343566906) (lf 9597689991) (lf 9597689991)) (lf 129204361732267) (lf 114363102478534) (lf 3547567)) (node (lf 88520417992841) (lf 102816485367955) (lf 118211594469526) (lf 3342663)) (node (lf 1269787) (lf 12685107371) (lf 1876069) (lf 3342709)) (node (lf 811043) (lf 127007486173319) (lf 7315726385) (lf 123155772080156))) (node (node (node (lf 1006739467) (lf 15369617486) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 123709085573325) (lf 3178789)) (node (lf 14161191059) (lf 16443187381) (lf 1794139) (lf 3490135)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 128108608643271) (lf 3408255)) (node (lf 1368103) (lf 14027399305) (lf 8121131093) (lf 14362632278))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 6107586579) (lf 3522863)) (node (lf 5838675991) (lf 828762948696850582) (lf 14698520733) (lf 3342691)) (node (lf 2214780943) (lf 175925887434784) (lf 136904835915977) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 1693419988130267224) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 126456051843126) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 15906480269) (lf 3162371)) (node (node (lf 96216999387275) (lf 138553901154406) (lf 96216999387275) (lf 96216999387275)) (lf 97318457409704) (lf 48934106587159) (lf 3506497)) (node (lf 1253401) (lf 136901614182553) (lf 1843297) (lf 3506545)) (node (lf 2214797329) (lf 47834057990151) (lf 7315742765) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 113813011087502) (lf 3375377)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 66526963769431) (lf 3342667)) (node (lf 6107144219) (lf 1548349) (lf 958565) (lf 3424633)) (node (lf 1859747) (lf 1646665) (lf 202317388120112) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 123709085573265) (lf 3309861)) (node (lf 14161240211) (lf 31339772796967) (lf 1558297154224209946) (lf 3359067)) (node (lf 120409073868939) (lf 139100906021021) (lf 127558852821158) (lf 3539327)) (node (lf 30239724199943) (lf 50033081294923) (lf 68727597867093) (lf 15033720928))) (node (node (node (lf 95118293082253) (lf 15033213024) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 120410953375891) (lf 3408183)) (node (lf 47832446984211) (lf 3825655833) (lf 16980385997) (lf 3457383)) (node (lf 1288081172622163982) (lf 614467) (lf 1117020815994978472) (lf 136349106503696)) (node (lf 3288670247) (lf 129206509461643) (lf 16712106216) (lf 119858445107246)))) (node (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 44535523106831) (lf 3260675)) (node (lf 113811198713999) (lf 32439284441139) (lf 12617996333166656897046) (lf 3195205)) (node (lf 101715094462601) (lf 33539064487963) (lf 1585320401457250336) (lf 3424627)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 7315497005) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 53331750412361) (lf 3244315)) (node (lf 1812127763) (lf 3825639445) (lf 66526963769429) (lf 3244369)) (node (lf 3959644171) (lf 8389107771) (lf 2007269) (lf 3219847)) (node (lf 1417379) (lf 5973352521) (lf 7852417075) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 1433647) (lf 941365585509941392) (lf 3309863)) (node (lf 117108257235091) (lf 11437233557518980268054) (lf 120410617757850) (lf 3375457)) (node (lf 10478020867438799962124) (lf 1532079) (lf 1908841) (lf 10939924496)) (node (lf 88858040197222780681601030) (lf 58829979607051) (lf 139104933028021) (lf 15436374118))) (node (node (node (lf 1140973579) (lf 136354475212896) (lf 1140973579) (lf 1140973579)) (lf 3288719405) (lf 1744981) (lf 3309881)) (node (lf 47832446984199) (lf 3825639449) (lf 16980222109) (lf 3359083)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 10939990040)) (node (lf 7046832169) (lf 1679437) (lf 16712007864) (lf 126455514972206)))) (node (node (node (node (lf 4764852231) (lf 123157785346106) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 3416479)) (node (lf 1187857) (lf 3959873587) (lf 14430126278) (lf 3342661)) (node (lf 828750302635278484) (lf 1414163272303001642) (lf 7181492323) (lf 3178869)) (node (lf 88521156264080) (lf 127008023060679) (lf 130307900154029) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 117661569302606) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 6510223437) (lf 3440927)) (node (lf 5570256915) (lf 12148170901) (lf 53332287234073) (lf 3342675)) (node (lf 50031738707979) (lf 8389107765) (lf 1612345848116297798) (lf 3441021)) (node (lf 1482925) (lf 14027399367) (lf 203417436438578) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (lf 25841409253391) (lf 6107603027) (lf 3359023)) (node (lf 1237015) (lf 1396146124410372118) (lf 15101288605) (lf 3514795)) (node (lf 12684861589) (lf 4094107681) (lf 66527500754985) (lf 9664225296)) (node (lf 100616656707719) (lf 120410416455883) (lf 2039929) (lf 16644333688))) (node (node (node (lf 3154239499) (lf 15704342629) (lf 3154239499) (lf 3154239499)) (lf 401455) (lf 5973385237) (lf 3506491)) (node (lf 100615582834823) (lf 8120639513) (lf 6510338127) (lf 3244397)) (node (lf 2214797329) (lf 1745101) (lf 129758144512202) (lf 10201096216)) (node (lf 12416524455) (lf 5436448781) (lf 208915598835820) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 15906513101) (lf 16980549821)) (node (node (lf 43433863536647) (lf 16913309820) (lf 43433863536647) (lf 43433863536647)) (lf 401425) (lf 1745045) (lf 3408193)) (node (lf 819738705199775878) (lf 136901614297257) (lf 6376054863) (lf 3408241)) (node (lf 794657) (lf 56630151028807) (lf 1941613) (lf 10201374744))) (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 936862535504150670) (lf 3383707)) (node (lf 6493974569610265067656) (lf 819754100241744018) (lf 53332287348821) (lf 3162443)) (node (lf 1946378259) (lf 12685107355) (lf 827491) (lf 3252619)) (node (lf 1368227) (lf 963883583378350214) (lf 7315529777) (lf 10469810204))) (node (node (node (lf 1812045835) (lf 126457662455886) (lf 1812045835) (lf 1812045835)) (lf 11879686315) (lf 114912858316945) (lf 3195173)) (node (lf 10403111059) (lf 12685058197) (lf 50033349713947) (lf 3211609)) (node (lf 120407060603019) (lf 103916399665309) (lf 128108608413863) (lf 3441023)) (node (lf 30239724216359) (lf 15638012041) (lf 8121131061) (lf 14630469667))) (node (node (node (lf 7453250302387237781643) (lf 128657491050586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702699) (lf 102157552558725185994768402) (lf 3277107)) (node (lf 47832447000599) (lf 1515577) (lf 16980336797) (lf 3359079)) (node (lf 1812127759) (lf 175925887369248) (lf 136904835915945) (lf 9664503824)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 1693419988130267192) (lf 11677491246)))) (node (node (node (node (lf 1335435) (lf 128655075131446) (lf 1335435) (lf 1335435)) (lf 58827026571307) (lf 1695823) (lf 3187075)) (node (node (lf 113809185431691) (lf 136355146301546) (lf 113809185431691) (lf 113809185431691)) (lf 97318457376912) (lf 48934106488855) (lf 3522881)) (node (lf 48932092846103) (lf 833265998702641304) (lf 53332287299617) (lf 3539313)) (node (lf 53328528744465) (lf 56630151012359) (lf 68726792478765) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 14630469699) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 1712209) (lf 3490065)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 53332287348761) (lf 3457359)) (node (lf 50031738724379) (lf 4094124085) (lf 1876195) (lf 3449251)) (node (lf 368681) (lf 5436416071) (lf 202317387923504) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 123709085556881) (lf 3326245)) (node (lf 14161436819) (lf 31339772796951) (lf 12765570287405265141786) (lf 3391835)) (node (lf 1286173) (lf 139100905971869) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 56628540203047) (lf 58829979623499) (lf 68727597867061) (lf 1876003))) (node (node (node (lf 112710479126669) (lf 15369764960) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 117661972979858) (lf 3424567)) (node (lf 3691175943) (lf 8120639543) (lf 15101173917) (lf 3539303)) (node (lf 1288081172622131214) (lf 680003) (lf 1925227) (lf 138548129792016)) (node (lf 3825541159) (lf 129207314768011) (lf 136905574121656) (lf 123156980039726)))) (node (node (node (node (lf 1543577607) (lf 113262180548666) (lf 1543577607) (lf 1543577607)) (lf 58827026554891) (lf 43435743043599) (lf 3293443)) (node (lf 113811198697611) (lf 3691421747) (lf 12617996333166656798742) (lf 3227973)) (node (lf 101715631349897) (lf 33539064422427) (lf 12986944728738332016672) (lf 3473779)) (node (lf 123705863938201) (lf 118211393167559) (lf 110016824868412175078228012) (lf 95667980976156))) (node (node (node (lf 84122371432583) (lf 15704342595) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 5436465225) (lf 3490077)) (node (lf 3422740499) (lf 7852204085) (lf 53332287332377) (lf 3342673)) (node (lf 6107127819) (lf 33539064504349) (lf 1892455) (lf 3375485)) (node (lf 1417385) (lf 7047094345) (lf 6644457523) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 26941189349415) (lf 1008921229187940496) (lf 3162411)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 15101288661) (lf 3408225)) (node (lf 86322065875085) (lf 1499311) (lf 8121032807) (lf 95667175669776)) (node (lf 88859811084653856798556166) (lf 99739700883462732043010058) (lf 136905641074869) (lf 15704342563))) (node (node (node (lf 1140973575) (lf 138553498501216) (lf 1140973575) (lf 1140973575)) (lf 3288719401) (lf 5973385299) (lf 3359035)) (node (lf 84023517546404981246148614) (lf 8120639541) (lf 1135026967093543068) (lf 3391851)) (node (lf 2214830097) (lf 1679561) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 3825541129) (lf 5436448843) (lf 136905574121656) (lf 128654538260526)))) (node (node (node (node (lf 2617434119) (lf 12483076154) (lf 2617434119) (lf 2617434119)) (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 3449251)) (node (lf 82209907429036952849072140) (lf 3691405331) (lf 118211594469526) (lf 3162439)) (node (lf 828746454143238280) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3228021)) (node (lf 319523) (lf 118210990497927) (lf 1067481769849749676) (lf 113260167282716))) (node (node (node (lf 110511187435657) (lf 119860592590926) (lf 110511187435657) (lf 110511187435657)) (lf 3288702989) (lf 6510223433) (lf 3473695)) (node (lf 5570453523) (lf 16443154611) (lf 66526963769369) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 1612345848116297766) (lf 3539325)) (node (lf 1876141) (lf 15638012103) (lf 203416228479026) (lf 13825064995))) (node (node (node (lf 13624270987) (lf 123159932829786) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 6107619411) (lf 3408175)) (node (lf 1677910035) (lf 12416639143) (lf 16980336853) (lf 3539297)) (node (lf 6936696433977169445004) (lf 4094042145) (lf 8121032777) (lf 113259361976336)) (node (lf 127005875364007) (lf 129206509478091) (lf 66528306077785) (lf 16912449571))) (node (node (node (lf 5301723147) (lf 15705350250) (lf 5301723147) (lf 5301723147)) (lf 3288719377) (lf 1745107) (lf 3522875)) (node (lf 118207768879239) (lf 94300641405253634983526424) (lf 794719) (lf 3309933)) (node (lf 270361) (lf 1876181) (lf 129758144512170) (lf 113259898847256)) (node (lf 11342766217) (lf 14027432139) (lf 1711436585663037500) (lf 12214362166))))) (node (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 1941709) (lf 139104597409980)) (node (node (lf 5301985295) (lf 128658296356966) (lf 5301985295) (lf 5301985295)) (lf 97318524526737) (lf 16443416725) (lf 3440961)) (node (lf 963853893275631750) (lf 136901614297241) (lf 778327) (lf 3457393)) (node (lf 2214830097) (lf 56630687899719) (lf 8389501035) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 114363102478478) (lf 3211535)) (node (lf 7674566190327676371080) (lf 837768498751226002) (lf 66526426882133) (lf 3195211)) (node (lf 1946378251) (lf 12550758555) (lf 860261) (lf 3375481)) (node (lf 1400995) (lf 1035941177416278150) (lf 7047094321) (lf 15369207836))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 123709085573321) (lf 3227941)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 1558297154224275530) (lf 3293529)) (node (lf 120409073885339) (lf 139100906021045) (lf 127008828350631) (lf 3473791)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 8389566549) (lf 14631067738))) (node (node (node (lf 86321394720907) (lf 136354072559706) (lf 86321394720907) (lf 86321394720907)) (lf 11745452199) (lf 120410953392339) (lf 3309875)) (node (lf 3691175955) (lf 3825655861) (lf 16980386005) (lf 3408231)) (node (lf 6375563287) (lf 175925618933792) (lf 136904835670185) (lf 126453501706256)) (node (lf 8486322021408760414342) (lf 129207314800843) (lf 1693419988130136120) (lf 113261375242286)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 44535523139655) (lf 3195139)) (node (node (lf 96216999387271) (lf 138554169589866) (lf 96216999387271) (lf 96216999387271)) (lf 97318323159184) (lf 47834326425623) (lf 3547567)) (node (lf 101715094462613) (lf 1531963) (lf 1585320401457315920) (lf 3359091)) (node (lf 6509830169) (lf 56630687883271) (lf 8389501005) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 53331750412365) (lf 3211543)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 66526426882121) (lf 3490127)) (node (lf 3959644179) (lf 4094124077) (lf 1908965) (lf 3539321)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 202317119488048) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 123709085524113) (lf 3162407)) (node (lf 7748434236364146507923) (lf 31339772698647) (lf 14698569931) (lf 3490139)) (node (lf 33537319477275) (lf 139100905906333) (lf 127558852591782) (lf 85771570872336)) (node (lf 56628003266567) (lf 58829979639883) (lf 112434676557187076642734132) (lf 1876131))) (node (node (node (lf 918828892453707914) (lf 126458870415456) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 119860996235410) (lf 3473719)) (node (lf 5838659591) (lf 66524279136297) (lf 16980385949) (lf 3309929)) (node (lf 1288081172219478030) (lf 811075) (lf 59930565173323) (lf 85772107743256)) (node (lf 7046766631) (lf 981897982156300426) (lf 16712106168) (lf 11677769774)))) (node (node (node (node (lf 1543626759) (lf 117660227125306) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 12322848423588720623686) (lf 3326211)) (node (lf 113811198697607) (lf 3959857203) (lf 12617996332616565440534) (lf 3260741)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 15101198496) (lf 3506547)) (node (lf 123705863938193) (lf 127007486189767) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 16643981379) (lf 92919001325703) (lf 92919001325703)) (lf 4094009387) (lf 6510223439) (lf 3359007)) (node (lf 5570224147) (lf 7852236853) (lf 66526426865689) (lf 3162451)) (node (lf 6107389979) (lf 68723570860061) (lf 57731273482279) (lf 3391869)) (node (lf 1482921) (lf 7047159881) (lf 203417436569682) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 128657222615126) (lf 13624254603) (lf 13624254603)) (lf 26941189349391) (lf 1728595) (lf 3244331)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 15101288653) (lf 3440993)) (node (lf 10537361557) (lf 12483739822) (lf 7047274569) (lf 100065222246416)) (node (lf 88859811120682653817520134) (lf 99740291179273090748661770) (lf 1117027413064843444) (lf 15704809578))) (node (node (node (lf 3154255887) (lf 15435874405) (lf 3154255887) (lf 3154255887)) (lf 3288719401) (lf 7852433491) (lf 3391803)) (node (lf 100615582834835) (lf 3825541145) (lf 6510338139) (lf 3457387)) (node (lf 270365) (lf 1745097) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 7046897705) (lf 7315497035) (lf 2072701) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 15369453626) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 114912858300615) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 3959840787) (lf 14430126230) (lf 3211591)) (node (lf 828750302635278472) (lf 1414163272302936090) (lf 126459139874978) (lf 3277173)) (node (lf 352291) (lf 127008023109831) (lf 1135037413527748780) (lf 117658213859356))) (node (node (node (lf 756688309946753158) (lf 123159127523406) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315267629) (lf 6510223377) (lf 3490079)) (node (lf 10403094675) (lf 12685090997) (lf 103971162662587912732344344) (lf 3408215)) (node (lf 102814874558611) (lf 8389107757) (lf 1612345848116068390) (lf 3359103)) (node (lf 1876149) (lf 13490512009) (lf 2007157) (lf 13825761358))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 50033618214931) (lf 3457327)) (node (lf 1677910023) (lf 12416639127) (lf 14698586269) (lf 3162467)) (node (lf 2214813719) (lf 3825606689) (lf 8121032745) (lf 117657408552976)) (node (lf 127005338427527) (lf 113813212455051) (lf 66528305946681) (lf 16912769148))) (node (node (node (lf 43433863536651) (lf 16643981413) (lf 43433863536651) (lf 43433863536651)) (lf 401453) (lf 16443416787) (lf 3277117)) (node (lf 118209782161559) (lf 101717107974297) (lf 6376087639) (lf 3342701)) (node (lf 6509830169) (lf 125358554317000) (lf 129758144315562) (lf 117657945423896)) (node (lf 15637749927) (lf 1679563) (lf 208915598835772) (lf 113261912113206))))) (node (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1679501) (lf 3129438)) (node (node (lf 81605370723237347941498886) (lf 136354877866086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524493969) (lf 1761367) (lf 3473729)) (node (lf 963870385950048390) (lf 136901614280857) (lf 778319) (lf 3482023)) (node (lf 6509830173) (lf 56630687948871) (lf 7315742797) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 13825065027) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 114363102445710) (lf 3244303)) (node (lf 7674638247921714299016) (lf 1482805) (lf 53332287348809) (lf 3244363)) (node (lf 3959660571) (lf 846779546229620890) (lf 893029) (lf 3408249)) (node (lf 1466531) (lf 1035945575462789254) (lf 202317388120144) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 114912858284177) (lf 3260709)) (node (lf 12013756563) (lf 1499191) (lf 1558297154224275482) (lf 3342681)) (node (lf 120409073868947) (lf 103916399599773) (lf 127558852821190) (lf 3506559)) (node (lf 56628540153895) (lf 1663051) (lf 8389566517) (lf 15033172003))) (node (node (node (lf 95117487743115) (lf 138553095848026) (lf 95117487743115) (lf 95117487743115)) (lf 11745452175) (lf 118211795902611) (lf 3359031)) (node (lf 5838659603) (lf 3825655849) (lf 15101239453) (lf 3424615)) (node (lf 1288081172622163990) (lf 581699) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 1384489) (lf 120410416439435) (lf 1693419987324829752) (lf 117659421818926)))) (node (node (node (node (lf 89070240874630) (lf 138550679928886) (lf 89070240874630) (lf 89070240874630)) (lf 32438747488267) (lf 44535523139599) (lf 3227907)) (node (node (lf 113809185431687) (lf 138555109113976) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 12617996333166656897094) (lf 3178821)) (node (lf 101715631349911) (lf 33539064487979) (lf 1585320401457315872) (lf 3391859)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 8389500973) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 1876035) (lf 13356032135) (lf 13356032135)) (lf 8633859947400709554314) (lf 5436465229) (lf 3277079)) (node (lf 1204243) (lf 4094107701) (lf 66526426882073) (lf 3539279)) (node (lf 6107127827) (lf 4094124061) (lf 1941733) (lf 3187075)) (node (lf 1384611) (lf 7047028807) (lf 7852548179) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 1008921229322191048) (lf 3211559)) (node (lf 86321931657363) (lf 30239992635415) (lf 14698569883) (lf 3318163)) (node (lf 10478020867438799962132) (lf 1532087) (lf 127008761233574) (lf 9663963152)) (node (lf 56628540137479) (lf 50033081278475) (lf 139104933028053) (lf 15435874339))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 119861130453138) (lf 3522871)) (node (lf 5838921751) (lf 66524279136281) (lf 16980287645) (lf 3342697)) (node (lf 1318945) (lf 630857) (lf 1630362445917470794) (lf 10200834072)) (node (lf 3825606697) (lf 1053962173263995018) (lf 136905574121656) (lf 15369355310)))) (node (node (node (node (lf 2617368583) (lf 119859250413626) (lf 2617368583) (lf 2617368583)) (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 3350935)) (node (lf 783705509597364358) (lf 32439284424723) (lf 118211661586583) (lf 3293509)) (node (lf 720660063086346376) (lf 11584825526706189451290) (lf 1859683) (lf 3539315)) (node (lf 123705863905425) (lf 113812943986823) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 110511187370119) (lf 16912449603) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 5436465169) (lf 3408159)) (node (lf 3422773267) (lf 12685058227) (lf 66526963769417) (lf 3277139)) (node (lf 50031738707987) (lf 4094074909) (lf 57731273252903) (lf 3416479)) (node (lf 1876137) (lf 7047028745) (lf 203417436569650) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 26941189316623) (lf 5839167571) (lf 3309867)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 16980386011) (lf 3490145)) (node (lf 10537312397) (lf 4094107697) (lf 7047274537) (lf 102264245534736)) (node (lf 127005338443943) (lf 99740291233316286277107722) (lf 1135041811574325428) (lf 16643981347))) (node (node (node (lf 5301739535) (lf 15436914790) (lf 5301739535) (lf 5301739535)) (lf 3288719377) (lf 7852466261) (lf 3440955)) (node (lf 118207768879251) (lf 8120639529) (lf 6510338135) (lf 3178861)) (node (lf 6509830173) (lf 1876169) (lf 129207851638955) (lf 102264782405656)) (node (lf 11879653543) (lf 7315529805) (lf 68727329366077) (lf 138550143057966)))) (node (node (node (node (lf 4765048839) (lf 126456320278586) (lf 4765048839) (lf 4765048839)) (lf 96218878664843) (lf 114912858300559) (lf 3514795)) (node (lf 79724190736521) (lf 92484965266054652776169490) (lf 14430027926) (lf 3293511)) (node (lf 828750302635262088) (lf 1414162721943142426) (lf 128658163130530) (lf 3309941)) (node (lf 417827) (lf 118211393151111) (lf 7315726417) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 13825253454) (lf 1138699) (lf 1138699)) (lf 4094009357) (lf 101553310987325458780586000) (lf 3522847)) (node (lf 12013707411) (lf 12416622741) (lf 103972048106303450790821912) (lf 3424599)) (node (lf 120407060603027) (lf 8389107741) (lf 1612345298024710182) (lf 3383707)) (node (lf 1026919682631073954) (lf 15638077641) (lf 8389599349) (lf 14362001443))) (node (node (node (lf 13624369291) (lf 15369715802) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 5839151123) (lf 3506479)) (node (lf 3691192343) (lf 12282290327) (lf 16980336845) (lf 3309923)) (node (lf 2214813711) (lf 175925887434800) (lf 108807751456828358694338600) (lf 119856431841296)) (node (lf 127005875298439) (lf 129207314784459) (lf 66527500640313) (lf 100067235512366))) (node (node (node (lf 3154239495) (lf 16644874360) (lf 3154239495) (lf 3154239495)) (lf 3288670225) (lf 14295916693) (lf 3350935)) (node (lf 118209782145171) (lf 136901614297269) (lf 6376087631) (lf 3285391)) (node (lf 270353) (lf 1630279) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 12416589993) (lf 15906480331) (lf 208915598770236) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22463b0827b0fd5 0x1d4a449c5270b25 0x105244ac28304f2 0x14e244bc43509f2) (w 0x14ea44cc36706da 0x109244dc19b0342 0xee4212489d8856 0x1d412e489f8852)) (q (w 0x1b8e39f86e29143 0x1a0431ac73f0c69 0x21b42a988709147 0x229e25d8786914b) (w 0x59a454c73f0d01 0x13d40c188ab826a 0x25a456c8651046 0x110c21248af80b2))) (q (q (w 0x1a2a459c0911163 0x229c436468b8c42 0x187c34448a7910e 0x1ca245ac63d06ca) (w 0x1a1634288b78e56 0x196245cc1351031 0x1cac36a48bb8e7e 0x13ec28946d58e52)) (q (w 0x178245ec1830e53 0x4d440f48bf8aa6 0x18d436848c190c2 0x181a462c16b1187) (w 0x1b42463c6230e7a 0x1cfc39e48c98e7e 0x181c466c6d11197 0x19ca468c513119f)))) (q (q (q (w 0x10f43b248d38e7e 0x235e30e86e891ab 0x232c39248d98a7e 0x196246dc6071197) (w 0x7f42b446599152 0x237e012842691bb 0x238639e873f0e01 0x238e221844706f9)) (q (w 0x1be2472c6210c7d 0x164e2c986450e46 0x96a315c6d90c55 0x9e41b248e78396) (w 0x23ae3a3860691d3 0x18fc30386210e91 0x1974383863a8c7f 0x23b61bf84288c77))) (q (q (w 0x23be1b0832f0f3d 0x62e21e818b0a25 0x5a2478c0fb093d 0x23d60c188f3826a) (w 0x22c028828b049d 0x2c0df80590126 0x13ec280885a80a3 0x23de108825c8517)) (q (w 0x23e60c1817f0ec1 0x144c47dc5df0b59 0x1a04368870106ca 0x23fe17582d291fb) (w 0x16a2480c33106bd 0x127a481c2750aba 0x18ec0b449058772 0x5f406f816a920f))))) (q (q (q (q (w 0x242e46986809213 0x3a486c7230d25 0x188c399490f8f82 0x244e36c86d69223) (w 0x245e28889158d12 0x1ab2355c7070d55 0x186c33546ad8db2 0x19ae46185108c37)) (q (w 0x230e39a87370d05 0x1cfc364491986c6 0x246e30f86788d93 0x18dc48ec7370ce9) (w 0x246e48d86cc923f 0x248640c834910e5 0x1cca3e2c7c5001d 0x138c43949238d92))) (q (q (w 0x249e3ee800e924b 0x3a494c7c9001d 0x185c34c47b98f72 0xdf2495c64b06e2) (w 0x13a4272892d888a 0xe74210492f8a2a 0x24b626a892c9263 0xdf23a1c7430c0d)) (q (w 0xd8a499c4e909ca 0x24bc41d4935922a 0x187432e493790be 0x24ee343825f1273) (w 0xdf249ec2e305ad 0x141442c493f8882 0x141c28288389283 0x1f363e6800e9287)))) (q (q (q (w 0x1a044a2c73f0ccd 0x1cac35f494785ae 0x124c4a4c6390d7f 0x1aee39f86ba9297) (w 0x3a4a6c61b0c71 0x1c1c3a247b58f6a 0x1976303865d129f 0x1884330495184be)) (q (w 0x1ffc17588568cc3 0x255626f837c92a7 0x20324abc29905b1 0x256640187ff0952) (w 0x18f24adc7370e69 0xbac438461f8c3e 0x1f040df463d9006 0x1a3c1b847c190a2))) (q (q (w 0x14bc298860492bb 0x220c3ee81be92bf 0x6b430b864a8fbb 0xdc415886990c2f) (w 0x186438785b88563 0x2586234849c8c97 0x19a22c9c5930359 0xa6418d4963923a)) (q (w 0x186436584c692cb 0x259e49d83628c33 0x1af44b4c7370d95 0x25ae1c984268d7b) (w 0xb0c241815901ad 0xb0e28287e682b3 0x109c210805b012d 0x25be282885092db)))))) (q (q (q (q (q (w 0x212a4b8c5070fc9 0x1eb24b9c5050a02 0x1cf24bac331065e 0x22a630383631152) (w 0xcbc3d34977867e 0xcfc3fb4979903e 0x1404432497b8f26 0x25fe2a9853c92fb)) (q (w 0x215a4c0c507108d 0x22d40b549838a0a 0x261e3d8800e930b 0x2f4241815501ad) (w 0x120e3de800e817b 0x1ef628284fb1099 0x21ba4c4c4fb10d9 0x263627d898b8a32))) (q (q (w 0x1f224c7c4fb10d5 0x18ec0b547c989f6 0x119c24e499184be 0x78e0d181e29327) (w 0x1d1a4cac2bb0549 0x18fc0b547478db2 0x14b429885ea932f 0x266e30e87049333)) (q (w 0x26763f384a90fe9 0x267e29784030b39 0x109a378c73f0de1 0x84418e49a18742) (w 0x9dc1b249a3866a 0x1c463958710934b 0xfec1f746778cee 0x14c02c80a2934f)))) (q (q (q (w 0x1cfe39f870c80a7 0xd824d4c5bf0bf9 0x21824d5c5fd1186 0x1cca4d6c8010396) (w 0x19a24d7c56f0de2 0x1c32334c70f0e6e 0x80c1e2470d9222 0x26c639285e69223)) (q (w 0x17e44d9c95b0e4d 0x242c18d49b58bc6 0x26e63978608936f 0x26ee0d680010c82) (w 0x1c3a4dec20b0426 0x844130470f8e6e 0x2706175888a937f 0xd8a4e1c33f06c5))) (q (q (w 0x9dc198825d0cb2 0x182c30480008cb3 0x182e1dc83a68c13 0x16e2381c95b0e05) (w 0x182c21249c58b7e 0x14642ba460b8852 0x188c3398964938f 0x196a339c3630d02)) (q (w 0xb5232dc6750e6e 0x188c33386758532 0x1e2a311c3610d02 0xc72333c2e905d6) (w 0x8443fa49c99216 0xa6418f49cb9046 0x1886310867a939b 0x147233dc1cb0a7d))))) (q (q (q (q (w 0x1cca28ec1a90a56 0x187433649cf91a6 0x17402f85808cdb 0x274e1f2842893a3) (w 0x275602c805b0b01 0x1a1a4ebc2eb06c9 0x141c41e461d8c3a 0xa2c1f289d989f6)) (q (w 0x187630e870493b7 0x258c169470586ca 0x277627d878092c7 0x16ea4efc4fb1005) (w 0x136c4aa49e18532 0x1f263e4800e93c7 0x19024f2c5510789 0x1ad60d686b50e5e))) (q (q (w 0x21ba4f3c4fb0fd5 0x1c1c37a49e989f6 0x19b633686e88deb 0xc62379c7370de5) (w 0x7042a547078c42 0x1a8e39786a28a97 0x24b24f5c5bf1091 0x27b628a892d89a6)) (q (w 0x17fa4f7c3e509a1 0xe5421349f18b0a 0x27d61c9849e93e7 0x1b9a4fbc5850b55) (w 0xe7421446e78e56 0x27e602b84248e57 0x10824fdc4d506f9 0x30c24e49fd8726)))) (q (q (q (w 0x280623d837c93ff 0x17a42f882c10bad 0x27ee26989fa9407 0x281629e866d05ad) (w 0x281e2a885bd0bd1 0xb8c504c5510be1 0x283623d846c9417 0x17a42f682030acd)) (q (w 0x28461f584d0941f 0x24fa4d7c9af0bfd 0x24e412e493f888a 0x1dc63b8800e9427) (w 0xdc400089b90d1d 0xa4414b89ba8d1f 0x26e623d849c8523 0x280a0d7c1af001d))) (q (q (w 0xdf250ac5e90a62 0x100428a4a17877e 0x24ae49581ac9433 0x4ae425812b0f39) (w 0x286e3f384fd0fd1 0x28763ef82e90ee5 0x144a49ac9350a1d 0x1b643844a1f887a)) (q (w 0x28861f284208e13 0x80e2f482030bd9 0x1f7c511c0750ea9 0x14140708166944b) (w 0x15162a2851c944f 0x1792514c7370c6d 0x232e2df86071196 0x1d02515c8cf0a1d))))))) (q (q (q (q (q (q (w 0x181c2628a2d92d2 0x1a3a518c4f5145f 0x15321e4c3c9079e 0x5aa519c3bf0772) (w 0xd8251ac2d5129a 0xc542dd4a37867e 0x16142b743158aea 0x1b2e51486ca9473)) (q (w 0x28a609a84c91156 0x10fc1b8890d0d61 0x243609381668d63 0xd924fcc05f13f1) (w 0x19fc3544a3b912a 0x28f600083d50c2a 0xf6c51fc5950af1 0x1b5e38486d69483))) (q (q (w 0x6b42ab82810b51 0xdc434b86cf0c92 0x17fc23b82b5067a 0x1c2638087330bf2) (w 0x290e2aa843b0b4d 0x169a522c94d05a9 0x252c0b34a47886a 0x292603280629297)) (q (w 0x78a218c4310a25 0x5dc3c941f783ee 0x29360be87729497 0x1d1e30387470d81) (w 0x1d4a527c7410c0d 0x1cdc3a04a51814e 0x1cde30387358e6a 0x1a641b847418bf2)))) (q (q (q (w 0x294e39985fa8d33 0x14e4303894f0dd1 0x230c2ff46e98aa6 0x29562158510929f) (w 0x1cf639e88c90a19 0x17fa360c6d90d81 0x1d2239ac6070e6a 0x181c18f88c98c42)) (q (w 0x19be346866e94af 0x1a3630382d50e92 0x296624c802d0939 0x296e21280290841) (w 0x126252ec66f05b1 0xe9a52fca59074a 0x16aa530c42114b6 0x236c45f4a63886a))) (q (q (w 0x236e0778166917f 0x14e2470c8e10c0d 0x7e42f84a658aa6 0xdc2533c5630a92) (w 0x1c0c2fc46938d26 0xe842a74a698b4e 0x151c46e854e94d7 0x29b6013842691bb)) (q (w 0x1ec400780f71499 0x81c1e3857c8f63 0x29c609a831e94df 0x1322539c1fd0acd) (w 0x1a5c1b84a75826a 0x29de28086068d2f 0x1dca36ac6d50bc1 0x29e625d849d01ee))))) (q (q (q (q (w 0x1b3239ec73d0c0d 0x52426846cd8db2 0x2326464860694f7 0x1fc253ec0ef05a9) (w 0x22fc3f846e98dd2 0x15e403083ec94ff 0x232418d43ed8af6 0x29dc46685109193)) (q (w 0x181c51684c6919b 0x29de1c38896945b 0x5a2540c39d0931 0xba41b24a8380ee) (w 0x131c0948792950b 0xa960d382a4950f 0x17520f0c1a303c1 0x14c42eb45d58a62))) (q (q (w 0x147e0d4851e8baf 0x8b2151c1a70545 0x694117422d834a 0x7960d181e4845f) (w 0x159a2cdc52f0b35 0x14b42b445678a5a 0x1676297859c8ad3 0x8624cac1a71329)) (q (w 0xda41eb4219833a 0xf561b483d487af 0x86a1e9c36907a5 0x14942af421b833a) (w 0x173629485cc8abf 0x74214fc19f053d 0xdac23141d18336 0x85e0ce821688c7)))) (q (q (q (w 0x74a0eac19b03a9 0xd9c1c841d38336 0xe3e1b3838e8723 0x242228dc1a10a35) (w 0x3dc4c9490989f6 0x22ae28088aa9513 0x23d2545c4f50991 0xda451e48f589f6)) (q (w 0x26f60ce89bc947b 0x28aa1e4c3690791 0x13ec4664a8d89ea 0x184e3098000919b) (w 0x230ac6150001 0x183c000460d8c1a 0x630880008c1f 0x6b2308c6410359))) (q (q (w 0x19140d646418c86 0x191632381ac8c87 0xdc20d6c6490359 0x1a541b846478d22) (w 0x19263a4860686e3 0x18ca303c7450c0d 0x1cbc36e46338db2 0x1a56397869a8d23)) (q (w 0x194a326c72f0c99 0x1cc435246538e5e 0x1836398860c8d37 0x191a320c7310c81) (w 0x1c8c38d46478e62 0x183e391860e8d4b 0x1a4a321c7230c85 0x1bfc00046938e46)))))) (q (q (q (q (q (w 0x191637f86448003 0x1a7a1b8c6ff06e1 0x1b3c362469f8d9e 0x184e36786128d8b) (w 0x185234bc6cf0d2d 0x68c00746158cfe 0x6a60d4800e8347 0x3a0d2c1a5001d)) (q (w 0x6c400741a7834e 0x19fe3e8800e8363 0x3a367c791001d 0x1f5400746d98fb2) (w 0x3e3a8800e8dbb 0x6fa003c007037d 0x340df400b8016 0x148c1b6851a801b))) (q (q (w 0x146e295851e837f 0x28a228fc50511b5 0x129434b46ff8a02 0xdfc210471b895a) (w 0x1cbe48e831a8e47 0x16a42fd83570bc5 0x231c4cd895b0e4a 0x78a398c607149e)) (q (w 0x1c0d347458046 0xcbc1b041a78016 0x1d4617c8a368e93 0x16aa3c8c8c70d01) (w 0x1cbc31b47d191c2 0x1f5602d83ee8e5f 0x181a3ecca810fc9 0x236e3f98a390dea)))) (q (q (q (w 0x3b4514c0e70c29 0xcf430b4a8f82d6 0xe241c0868e9523 0xcc430e83629527) (w 0x1c0e38185fa952b 0x179a54bc79106c9 0x1ae254cc3650d0a 0x1c4c346b98c2a)) (q (w 0x153254dc00b001a 0x2a7e2a88a9d8382 0x1cd63f985850e69 0x28b23e8c5850fa1) (w 0x59a550c45b0252 0xf22551c8eb0c3e 0xdfc20a4aa588c2 0x25ec39b85fc954f))) (q (q (w 0x1fdc2df84e71553 0x14043f7837d09ca 0x1fbc1be84d30fd2 0x2aa43fb4aab8fea) (w 0x286c27f87d8955b 0x160c1f647d98fd2 0x2abe55087929437 0x2ab452785b10c31)) (q (w 0x4a416e87df0d1a 0x2abc3f3849d01b2 0x13942f682e30f26 0x1fa4273848108f6) (w 0x2aac3f7837d09a6 0x13943ec8a0e89cb 0xdf4240847b09a6 0xd82272caab0fde))))) (q (q (q (q (w 0x160c53446198f22 0x29a62c185788fb3 0x16fc19f89190bf9 0x2a9e55384989233) (w 0x1604555c2470b39 0xe7446e4aad8af2 0x1a2c3a88772955f 0x17f444a873b032e)) (q (w 0x5bc2df833f1232 0x246606c849e8ea3 0xf22558c0e30921 0x16d2559c3890702) (w 0x1a5c3764ab58b7a 0x2ae602d8986956f 0x1fa231fc63f1505 0x16344954abb8a02))) (q (q (w 0x23842d34abd8b1e 0x18543508390957f 0x2b0e1f28aac9583 0x17b2562c4550939) (w 0x16b2563c2e30b7a 0x131a30ec3630c3a 0x28642724ac98252 0x1e4c3a887f69597)) (q (w 0x13943f784eb1266 0x2a6a565cacb0fea 0xf345174a9b8fde 0x13bc278837c945f) (w 0x2b360c1851089e3 0x2b3e4758913086a 0x2b4647589131599 0x1d02569c95b0bf1)))) (q (q (q (w 0x178a56ac5830b7e 0x2b5e2ae85ad03de 0x126256cc5850bf1 0x11b256dc37f08aa) (w 0x2b7624f8499018a 0xfb428e8adf8732 0xdd456f4ae186ea 0xac07e81e095bf)) (q (w 0x2b961cc854695c7 0xa7a573c0fd093d 0x2ec2314ae98596 0xf5a575c5b70b6a) (w 0xf5e20c84150092 0x1ec63d880fb1499 0x127a526c469130d 0x185c3774aed86fe))) (q (q (w 0x2bbe1cc84988ddf 0x16dc57580bb0d71 0xfc2ed81cf0b6a 0x261c3ef85390a7e) (w 0x126452c80fd06fe 0x1ebc3f18a79093a 0x12ec3b984b10952 0x1ae62df8ad88177)) (q (w 0x2bc62a783bb0a91 0x59a579c39b06f9 0x1a041b2466b8cd6 0x3ec07b898695eb) (w 0x2be619888a895ef 0xf22554c4d91551 0xe1c2474afb81da 0x2bfe2ee85fc95fb)))))))) (q (q (q (q (q (q (q (w 0x1254262812f15f5 0x2b2c3f54afb898e 0x16fc5544acb959e 0x286c3f94b018fee) (w 0x16d428b86b90bf2 0xdcc58087e908b6 0x2b3c3f5840b1596 0x256c3a187110fce)) (q (w 0x1fd43fb85bf149e 0xbdc140835e9597 0x17f42e585c9157a 0x16342d345cb8bfe) (w 0x2aa43f54b03885e 0x1fd43fb85bf159e 0xdd41dc8adc9553 0x13ac57084e4960b))) (q (q (w 0x17e43f9897b0b06 0x293c4ad86b90bfa 0x1fd420585bf1552 0x2b3c3f58acb0fee) (w 0x2b1606c8ac49553 0x1452565c4550b71 0x1fa455087e7160a 0x24cc27684d70f26)) (q (w 0x2b3c3f58aa90fde 0x118406e83c895c3 0x131c264816708b2 0x1fb40cb87730252) (w 0x16b2583c16f0f5e 0x1d4c584c4370506 0x2b7c3f88553160e 0x1b344cd8aa10fce)))) (q (q (q (w 0x1fa447586070c3e 0x13b426b83a90f26 0x2aa43f78ae11266 0x2aa63fa8acf0fd6) (w 0xdf2570cac5098d 0x280a585c4e109ba 0x13745858b0d8ac2 0x2c3e3f781870f26)) (q (w 0x15e42c084051555 0x2c462de85ea9557 0x2c4e32186550431 0x16e2467c8cf0a21) (w 0x2adc2af4b15853a 0x151c01781e0956f 0xed44954b178a92 0x2c6e5338b169633))) (q (q (w 0x17b258ec399093d 0x16f41b08b1f85c6 0x2c8e21a85109643 0x299c2f882db162d) (w 0x39c24a4b258a92 0x15842a34b2788be 0x2b962b08ae49653 0x17f2595c4811405)) (q (w 0xd3c3f083311642 0xf1c2668aa69643 0x2b3e56787ea954f 0x1262596c59506f9) (w 0xcc41b04a4d949a 0xed40f88ab6965f 0xd8a0f8c5a70b56 0xa3c1704ab78662))))) (q (q (q (q (w 0x174417f85ea9663 0x28fe1ef8a3e9667 0x294259ac5510b4d 0x8ac037807700da) (w 0x15fc136816b044a 0x127c2c185ad01b2 0xeec1e183bf166a 0xefc5014a518aa2)) (q (w 0x168c2ff4b3786ea 0x231c399833f12ee 0x18543544b3982de 0x10641eb807b0102) (w 0x1f821ebc387164e 0x2a9c06c8a51121a 0x2ce41eb87e7093e 0x15441dd816f1606))) (q (q (w 0x1f8c59b8a030a2a 0x13643c987f70f5e 0x187c46387010a3a 0x1fc447586c10d5a) (w 0x134c26a84e5161a 0x1fbc5548acf0fd2 0x194c10b43d78ad6 0x15445014a518c22)) (q (w 0x2c0e2c28b34954f 0x2cdc50185151672 0x13643c987f70fe6 0x135427288c70e02) (w 0x2aa456787e909a6 0x16d21ebc3d70fde 0xf5a59ac7430e22 0xf5e3f48acf09ae)))) (q (q (q (w 0x151a59cc0771309 0x2b840b34b3b8aa2 0x158c18185f095c3 0x2cfe01c811c967b) (w 0x2d061ba837909c9 0x1fb4219840d15f5 0x103622d84c50f5e 0xe0424a80150831)) (q (w 0x9f43088abd0c12 0x10342d685a70502 0x16ec2e285c7016e 0x1fb42bc85170b6a) (w 0x131c02687af0fc6 0x101422d84c5078e 0x1c443668b0d09ca 0x23ac35686c10e86))) (q (q (w 0x280c2a888c70e02 0x2aa43fb8b410fde 0xf221c0c3d7159e 0x17e42d385c50866) (w 0x14f4058801b14d2 0x1fc428e8387092a 0x131c26283c70702 0x1ccc36086cd0dce)) (q (w 0x231c47587430e02 0x1fb43f78a030aa2 0x2b3c5a08aa90f5e 0xe061eb845b0fee) (w 0x15e2206ca950b59 0x10141fe8a698a82 0x130456e83bb09ca 0x2d043f78a0307ae)))))) (q (q (q (q (q (w 0x2b3c55483810fce 0x159c0da85d6952b 0xeec54a85d7941e 0xe043f38a0315ba) (w 0x2aa41eb84c10fde 0x24ca1c0cacf1682 0xf1c2bf4a958fde 0x116c2768a868aff)) (q (w 0x2b3c1eb88eb0d9a 0xeec4994a878702 0x130456e83810fde 0x1f9c5678b4107ae) (w 0x2c1c51d4afb950e 0x1454276816f0f26 0x1b3454a83a9160a 0x231c47586810c3e))) (q (q (w 0x17c417183d70982 0x2bec5548a870fce 0x2b621c0cacf0702 0x2a6a51dc5e90b7a) (w 0x17e21a5c34b069a 0x236c3998a2f0b5e 0x16141eb83cd118e 0xd363fb83810fe6)) (q (w 0xdfc1c38add0fcd 0x1fbc499834c8b5f 0x2c945548561159e 0xd3655483810a36) (w 0x105429c859f0add 0x293c35686e70de6 0x14642d788eb0e86 0x2b3c5a0834d0fe2)))) (q (q (q (w 0x13041c087f3079a 0x1164552434d87ae 0xf5e0c6850e8703 0x144a2d7c45b15f9) (w 0x1d1c2d74a87831a 0x1d1e2c186048b5f 0x59a1a5c34b1495 0x10041be4a4b81be)) (q (w 0x2a9618285ec952b 0xc143b984ab150d 0x169c1a58746950f 0x2aa636887010a22) (w 0x2aaa391c3c70e45 0xf9453084210a82 0x13440908168959f 0x239435d848f08aa))) (q (q (w 0x1bc28786db0da2 0x1084212837f0306 0x151a56cc34d0fca 0x10ac3914afb873a) (w 0x1b34286848f098a 0x231c47586d10d82 0x1c8e22d834d0fca 0x28f4350836f0721)) (q (w 0x7402680b10c2a 0x124424784c5098e 0x143436886bb0d92 0x2bf6123822c86df) (w 0xdfc3f885190a71 0x2d0e2108931160f 0x11545408b070931 0x2d0c1e38a31160f))))) (q (q (q (q (w 0x2d1e0c18a8c968b 0x1dcc1158a89130d 0x14741be89090b02 0x296c498839300de) (w 0x24263f78421084a 0xfc42bc85830e11 0x24c448487f10a3a 0x1c263d787e30fda)) (q (w 0x14e450e85b30d19 0x1fc41bf80d915ee 0x11545408499093a 0x1c241e383e91462) (w 0x4d43f0834f0fbe 0x60c2888ae10762 0xd343f28b450fe6 0x231c3688b470aa2))) (q (q (w 0x1b9c47586cd0c3e 0x7a449547098e86 0xe7c46f849e8fc3 0x1c2638487f691bf) (w 0x28c434685b30a71 0x23341e387df0b3e 0x1fcc2bc818305ba 0x1fc42f882e30b0a)) (q (w 0xd343f28a810a3a 0x127406c849906fe 0x1b9c3f78a0308fa 0x1ccc2fc85830e86) (w 0x1c242f485bd118e 0x173c50745b38fee 0x15e42ca837d0e13 0x108449883930a3a)))) (q (q (q (w 0xe4c277837c9213 0x115409484990f26 0xf1c1ed84c50992 0x1312484c7ef1212) (w 0x28765a183c7160e 0xd9451582391631 0x1f7c149818306c2 0x11641f8849d05ba)) (q (w 0x16dc1be81ed08aa 0xdfc1c9853f0b6a 0xb8c3f88add0a32 0x17c457d85bd0b9e) (w 0x146c50e85510bd2 0x1fb43f789090fe6 0xd343f287af0fc6 0x231c34085b30982))) (q (q (w 0x1c4437388eb0d9a 0xdd438441ed8e86 0x7b42158ad08b67 0x2b8c2a741ed8fd6) (w 0xe7457d8563093e 0x23c04589868e13 0x257435183d49213 0x2b441f98acc95a3)) (q (w 0x1343f187ed0ad6 0x60c0378a8e95c3 0x1f943d787e3084a 0x2a1c58d4a8f869a) (w 0x14e2543cb030be2 0x17a43048551071a 0x16d42dd85bd016e 0xab42e64ae38a32))))))) (q (q (q (q (q (q (w 0x7c257bc5b50b76 0x1fc45438af70ada 0x1c74547842b15c6 0xf2c4ae869906e2) (w 0x1fb457087f30a36 0x17641a687af0fc6 0x1c0436884a3094e 0x1c44373861f118e)) (q (w 0x1341e387230e86 0x23ac36684c5098e 0x12ac1eb41f188b6 0x7b40f887e686e3) (w 0x231428841ed8fd6 0x1bc48487530302 0xf9421084290856 0x7c606c834d0fca))) (q (q (w 0x6341ec8a551685 0xdf42a886d10dce 0x2bec46387430ee6 0x1fcc28d870915ca) (w 0x11a4232849f03e2 0x1fbc3f38a81073a 0x278a1e5c34d0fca 0x2cac2f443d78fde)) (q (w 0xe541eb8acf0adb 0x1c261f287ef0842 0xf9426881210a3d 0x29562558ab08ea7) (w 0x5ac24a806f11d9 0x1f7c3a9845501de 0xd343f283e51642 0x1aec36d88e50d16)))) (q (q (q (w 0x2c3c369895b0da2 0x1fa43f583cb0fee 0xb6c0f046bb83da 0x10a42f8802703f2) (w 0x1b4e1ca8a330ac2 0xf5c35d8b0f0a21 0xf94384842b0da6 0xf2c243834d0fca)) (q (w 0x1aee3f581ed0fd2 0x1b4e2f883051635 0x171c384c2810c2d 0x16a42fc86990472) (w 0x154439a85850872 0x128c25587730da6 0x1ebc3f187ed094e 0x1b443808a870e66))) (q (q (w 0x16a23a9c7f3118e 0x154439a858506b6 0x28ac0c687730da6 0x1fcc46387010ea6) (w 0x2c942b089e28da7 0x1b4c3fb47538a36 0xf2c35d851b0ea6 0x7b43f487eb0fde)) (q (w 0x11a419284d08797 0x109402c8987045a 0xefc2f4432591be 0x267c4f186bb8c02) (w 0x15e42c08247064a 0x1fca192c7ef07ca 0x2932369c7f71476 0x2d0c29c83e706fe))))) (q (q (q (q (w 0x278a3a9c8df0a32 0x28ee24c88ed8726 0x1b4c2de85b508aa 0x1fbc3a985510bd2) (w 0x1852526c7f30a32 0x16ec3ef803f0536 0x115407e87b10d42 0x7c24c849f071e)) (q (w 0x14e429d837f075a 0x2a1e3f387af0fc6 0x2932547c7b11455 0x1b9c3888acd0856) (w 0x231c3a186d10e66 0xd343f287e7064a 0x180450143258fd2 0x10841ba83bb0bd2))) (q (q (w 0x14741f2857914c2 0x267c35d83d6949b 0x15e42c08247149a 0xf5e28e87ef07ca) (w 0xdfc21083c711b5 0x1fdc36985510a72 0x1ccc28c834d0fca 0x1fcc3a186e7118e)) (q (w 0xca41a583628d77 0x1a0455486050b46 0x12c0b6434b8b06 0x117c24686990c2a) (w 0xd2c2de85b508ae 0x15d44f185650b0e 0x109c1e3806f0ade 0xdfc1c683850842)))) (q (q (q (w 0x1fb43f785510a72 0xd343f287af0fc6 0x1b9c475861f0a32 0x293c37987430e22) (w 0x1144dd434b918e 0xb5c4cb81cf038e 0xa4c07781831546 0x2a6c3ef845f0462)) (q (w 0xc1418485b50b6e 0x17c42de85d105c6 0xdc43b9834b0bd2 0x1ebc3f187ed0d76) (w 0x186c46386d10a32 0xf5c3f987430e22 0x1fc428e8325090e 0xc961a687e50fd2))) (q (q (w 0x1b44192842b1599 0x1fac0f683cb118e 0x237c55c842683db 0x11a4192c39d1262) (w 0xf94555434b9502 0xc94062849e86e3 0x1c8a192ca81073a 0xc941c2c7e7133a)) (q (w 0xd343f281ed0fd6 0x1bc06c816a8797 0x1aee23d8adc87af 0xdba369ca81073a) (w 0x1b4c3f3899d08b6 0x1f8c29983cb0856 0x1fac1a687e50f5e 0xdbe3f4856b03da)))))) (q (q (q (q (q (w 0x12743fb84671659 0x1641eb8ad5130e 0x15e42c081830726 0x237c3f78421084a) (w 0x2a3a1e5c34d0fca 0x261c22a849d14f2 0xf2c1e383e9098a 0x187c1a687e511be)) (q (w 0x127a1e5c8eb0d9a 0x15e420e83e90f62 0x10ac28885a70b06 0x244c1a687e50796) (w 0xe14303899b11d6 0xdbc3f8851d0aa6 0x1fa40f687f50fd6 0xe16215873c86df))) (q (q (w 0xf2e1ba839315b9 0x16041ebc0590849 0x2b542bc46d387d2 0x1f941f2834b0a3a) (w 0x11a40f8434b869a 0x1f941ce8a81093e 0x1f642bc4723869a 0x1c8c3f8851d0aa6)) (q (w 0x1fd42df834b0856 0xd2e1a687e507ca 0xf94391c8ed0841 0x126406281f08e7b) (w 0x1cf44f18393120a 0x1f943f7834b0fee 0xe5421041f1869a 0xe1456c87e68697)))) (q (q (q (w 0xd343f283e5133a 0x1fac0f887eb03da 0x1f920f8c36f03da 0x2aba192c34d064a) (w 0x2bec19283bf03da 0xd343f281f10a36 0x60c51543258fde 0x34606880cc86df)) (q (w 0x1fac192899d06dd 0x1a741c7432583da 0x170429d8647003e 0x29fc2a9843b0872) (w 0xd343f187ed0dd2 0xdbe3a186e70fe2 0x14321c2c4550941 0x231c368851906de))) (q (q (w 0xdbe24387f50fe2 0xd343f285531439 0x1d0c37388eb0d9a 0x12863fa87e90fe2) (w 0x11542da85db0ea5 0x1284260836f0176 0x1b9c28c834d0fca 0x1fd43f887430e22)) (q (w 0x1dcc2a98a868177 0x10ac28685110976 0x14641a684870176 0x1c4437388c70da2) (w 0x2ee3fa87f10e86 0x16242d482330ae1 0x14ec34b81eb035a 0x10e42e085c30bce))))) (q (q (q (q (w 0x1fb453f85530876 0x1c0428c87af0fc6 0x1d0c37388c70e4a 0x14343f88a4f0de6) (w 0x231c36880bb133a 0x7c419287f30fea 0x1c2205dc1ed0fd6 0x71c29d41ed84fa)) (q (w 0x16c416a41c78ab2 0xc96077816a83e3 0x10921b7c3c70849 0xf6c45844a187d2) (w 0x176e1ed84208a1b 0x1ba630880b70c11 0xe7449887d5084d 0x1cf607788aa8e13))) (q (q (w 0xa7a3a9c3fd1401 0xa3c2dd429f8cc6 0x1ebe1d985388cc7 0x29aa3d8c3a10851) (w 0xe842a647d583be 0x31454047d983be 0x17823f5c39d093e 0x1b5428947ed8e4a)) (q (w 0x158c18485f08dab 0x22c61ca8b288fe3 0x166a46dc40306f9 0x16941b248ed86f2) (w 0x22dc34085130bce 0x23ac3a188c71226 0x1b5e36b85ac8a27 0x109a4c3c43d143e)))) (q (q (q (w 0x116c2484397872e 0x280622d848e933b 0x2d0450ec93f0a29 0x287e3f7834d0fca) (w 0x2ea526c0bb032a 0x1af424a4a1f943e 0x38422d86bd898a 0xf1c1bf83930fce)) (q (w 0x2d0449f8425084e 0x13943f7834d0fca 0x126a53cc7730176 0x25b4002802508da) (w 0x3844cb4a7f8726 0x2d0449f8a7f0fce 0x1fbc1a687e50176 0x64c3b98a7900de))) (q (q (w 0x13943f48a1f02de 0x293405d84eb09b2 0x2d0c55387f4949b 0x256c2bc87f30d72) (w 0x1fdc3a18a4f0dce 0xff4498851d080a 0x2d0449f8a4d09e6 0xd343f280bb0fde)) (q (w 0x1fd45348a028fe7 0x108420287350ea2 0x13cc1fe837314c2 0x1f943f78b41127e) (w 0x1fdc50f897b069a 0x293405d87f30f26 0x1fce58087f48ea3 0x10844bdc4cd0931))))))))) (q (q (q (q (q (q (q (q (w 0x1cd2530c393143f 0x1e4c28e8371067e 0x1d441a687e5149a 0x2c343f947358fee) (w 0x2d0426a84e50e6a 0x139605d87510fde 0x1fa41e58aa10fcd 0x1fbc27687931266)) (q (w 0x139405d834d0fca 0x2ee05d84e509ae 0x17ca1a6c5d10bd9 0x188418e44e58ba2) (w 0x1cd631e85e28be7 0x1d4601580c50345 0x86a3f2c39f093d 0xac23f4c6110ca6))) (q (q (w 0x7bc11d83f908f2 0x20320a7c151029e 0x245c55b42b185f2 0x10a422183ee87f3) (w 0x156c2ae8abc8887 0x4b4098861488f3 0xbcc19c83608fdf 0xd8415985fc8fe7)) (q (w 0x9cc30847f78672 0x272455b4a4d84de 0x4cc30949c98662 0x139c1be4a69825e) (w 0xbc41b044eb89d6 0x9cc0d64a798656 0xf6c459426f84de 0x3400587b49167)))) (q (q (q (w 0xbdc30b4a7f900e 0x29fe0038a7e950f 0x28f2547c0930851 0x201c53f4a3d8092) (w 0x9e42a98a9894ff 0x2a6e0fe81e49533 0x2a86094850102d1 0x27fa553c39506f9)) (q (w 0x27fe3de828b08d2 0x28842bc890511b5 0x72c1a789de9553 0x2ac606187c8955f) (w 0x268c4e7c9cf13e1 0x14745554ab9866a 0x3fc08087c8959b 0xe4c24c4acf8f7a))) (q (q (w 0x2b6624c87bc95ab 0x280a570c6e70a75 0x2543e445d78bae 0x100c3694ae38126) (w 0xe7c1c987c906fa 0x27642bc87bd131e 0x267c5104af793b6 0x15e42c0824715ee)) (q (w 0x1ef423484650a3a 0x2c064ed828b13b2 0x10a401280590f91 0x14742c08af71552) (w 0x276c51d846908ca 0xa2c4ec87bd131e 0x2aa632186a69477 0x161c2c483d3055a))))) (q (q (q (q (w 0x15d42da85bb038a 0x1bc439f825b0ae2 0x1bc638587010cc2 0xb5a57bc5830b55) (w 0xb8c334c5b50cd2 0x2c0e2f485f10b7a 0x22ec2be870115ed 0x12643a8849e95ef)) (q (w 0x2bde57b825e960f 0x2c364ec8a810f79 0x206419a8585135d 0x21cc4c4898d13d2) (w 0x19b429f49af89f6 0x279c0e582e905ae 0x26244c689af06a2 0x2b3c26883c713be))) (q (q (w 0x12743d080d90186 0xdfc4c789e309ba 0x277458684fb0726 0x2b641cf87c91512) (w 0x19b63de828b13b2 0x13742fe83350f41 0x49c26e87a0935f 0x16f44c78a0e93bb)) (q (w 0xe4c4f1856c961f 0xa2c3de89d915b2 0x256c4d74b19931e 0x154458785390dca) (w 0x26244c6837f1632 0xe4c4f18873161a 0x263c14589d915b2 0x1ad2372c7bd09f6)))) (q (q (q (w 0x2bac10682950ab2 0x1cfc18e831b0a72 0x1ccc19a86210dc6 0x13744d787a10e76) (w 0x21a414584c10a0a 0x16fc23884fb0f8e 0x20644ee86e510e2 0xf9c4f1887314f6)) (q (w 0x263c4f4898d0cda 0xdfc58689890516 0x1ef44ec8ad90726 0x174558455989f6) (w 0x276c2c084d1093a 0x2b641cf828b0ab2 0x2c3428e89d90f7a 0x27e44ff87c88ab3))) (q (q (w 0xf64268839f0802 0x2b641c9855906fa 0x1ef414589d9131e 0x19b604587c88ab3) (w 0x16a429d82530ae1 0x1ad64cd88d70dea 0x1bac330889104bd 0x22c4f381cb0a7e)) (q (w 0x1f241bf806f0126 0x13ec52d8421084a 0x2764498898908d2 0x1ef41458559099a) (w 0x1bae51d8b008dcb 0x2b3c300860300a1 0x17c424f85e90606 0xe4c2a888a51666)))))) (q (q (q (q (q (w 0x27644c7828b13c6 0x19b2028c4fb0f7a 0x156423489d9011e 0x1c8a300c7bd0516) (w 0x156426689d9131e 0x1962301c7bd0516 0xd3c40c821102fe 0x1bc300876109f6)) (q (w 0x263437289df13d2 0x276449889890dd6 0x1ef41458559099a 0x279c27d860310e6) (w 0x156426689d9084a 0x1b944ef83530516 0x24c44c486eb131a 0xa2c2ac84cd13b2))) (q (q (w 0x70457b46018f7a 0x10ac2a38a330a36 0x2abc40c4603877e 0x1bc4330821104be) (w 0x21a4260840b0e16 0x1f2401f84550f8e 0x1bac4c689e908d2 0x9445786031312)) (q (w 0x22443b08075120a 0x27641c989e7088e 0x263c232840106fa 0xa2c2ac84cd0c02) (w 0x2c0a32cc4fb0f7a 0x21cc02889df0396 0x19642d689f7114a 0x262437589e9131a)))) (q (q (q (w 0x115401288af0c06 0xefc1c9842b099a 0x1d4448890501b2 0xdf4223876113ce) (w 0x1ef42ac84650802 0x2764300898f0516 0xe4c266842909f6 0x1564232840106fa)) (q (w 0x18044c7828b0f7a 0x2b8c214405193b2 0x10041be839300a2 0x11a423284cd0c02) (w 0x1ef44ec828b0ab2 0x251c1b24051931e 0x134423d8a948517 0x18064d384268ab3))) (q (q (w 0xa2a301c2351375 0x7f40f0428b85d2 0x127a32cc5470a9e 0x246416b466d873a) (w 0x1bae14c82d28dcb 0xd8a32dc65b0639 0x462378c32f030a 0x32424e4723819e)) (q (w 0x1f2613c825a8f7b 0xc6a457c3bf0be1 0x16724a3c29912c6 0x2bf42bc4963880a) (w 0xe742a749898b02 0x263e1e08116931b 0x10a421283b90ab1 0x26be1ce8658934f))))) (q (q (q (q (w 0x26ea4ecc3e50b01 0x16d24edc1cd038a 0xa642dc49dd8a32 0x277e1e384228b73) (w 0x15442de87030b51 0x21fa381c5f10bda 0x194c30849e79332 0x27fe200845293d3)) (q (w 0x21da51dc66104b5 0x29ee295852d15f6 0xb8c17785f1110d 0x2a1613c8a8485df) (w 0x26ea54ac3e90a35 0x1ee2557c36d0a46 0xeec24f4ab18662 0xb4c1298318959f))) (q (q (w 0x91c126806295b3 0x2bae56785f095c7 0x16ea57bc5bf0bc5 0x11ec2354afd8e1e) (w 0x2c3621585aa9603 0xdba587cb0109a1 0x26cc2fd4b198856 0x2c6e0e5886c9367)) (q (w 0x1454590c4e7127d 0x2ca62248514964b 0x17ae2f585510b51 0x1602595c3bb074d) (w 0x1d6a1ffc57b07fe 0x2ea3adc08500ea 0x2144cb4b2d92e2 0x2c6e58d88029667)))) (q (q (q (w 0x1e6a5a0c0ef0921 0x16a25a1c813024e 0x1c1c3244b4584f2 0x195a5a3c3310e0f) (w 0x28325a4c2170c26 0x12042ea44cf899e 0x178a5a6c6051697 0x2bc41d149b39366)) (q (w 0x2d461bf854e969f 0x15ea01bc037022d 0x2d561108b538b2e 0x127c1d2837508d9) (w 0x219425d877e96af 0x32e06582a496b3 0xdf220ac3cd0829 0x28642794b5b88ce))) (q (q (w 0x2d7628c880889e7 0x166e30284050b35 0x112e225844d06f9 0x9e45afc5530b51) (w 0x2d8e01d811696c3 0x2ba615480b315d1 0x16ea34ac6950c21 0xf342644b658e22)) (q (w 0x2b7400283a496cf 0x161455f4b6988da 0x2dae1088570957f 0x127a5b6c5630a91) (w 0xf9421242df85be 0x1124048842496df 0x146446c860696e3 0x2dce1df856891b3))))))) (q (q (q (q (q (q (w 0x12be25484af0f01 0x12bc3c584ab10e1 0x213425d877c895f 0x32e15d80ca96eb) (w 0x11461ba837908a1 0x12be2578b7510ad 0x17ea5bac3c3014d 0xeec52f4b778e1a)) (q (w 0x11f42364b798932 0x2dee49f842488fb 0x17c20b8c1711495 0x2df624c8a4b8776) (w 0x2dfe298852d0bd1 0x15f25c0c4350ff9 0x34c08f4b83840e 0x2e1e04287fc970b))) (q (q (w 0x133a5c4c3071709 0x14b453940c98192 0x24260488908899f 0x69a539c50114e9) (w 0x14145a041a7801a 0x267627e899c94eb 0x2a0a564c5011591 0x14044794a838a0e)) (q (w 0x2c9e2828b2691e7 0x23aa192c5050649 0x6845574b4189f6 0x16ce1bd85b2955f) (w 0x16ba568c36915a1 0x6745a445af89fe 0x2af62938abc9693 0x1af21fcc4f507f1)))) (q (q (q (w 0x149423c46bd89fa 0x276e0cd89da88f3 0x280227bc4f714a9 0x13e459144fd89fa) (w 0x28be27f8a2e9403 0x21a52ac32f1151 0x26aa313c60f0c4e 0x24aa591c825067e)) (q (w 0x146429d4b8b8482 0x2e3e1f289a6971b 0x2a6e01785431535 0x15a62a48af10ad1) (w 0x2e464448553111d 0x15ec2bc80610459 0x2e5632781d09727 0x1672377c6ef0abd))) (q (q (w 0x222a1ffc57b07fe 0x1b625cbc8850aa6 0x21fc003800b001a 0x2d3e5a7854e9733) (w 0x2e6e00183e90c15 0x15d25cec5bf10b1 0x248c2fe4b9f879a 0x116c2da49239592)) (q (w 0x21fc2df88829743 0x1b642df89269747 0x2e8c003800b001a 0x2c00681a8974b) (w 0x68a5d3c52b000e 0x8d452841a3801a 0x19f6322867c9753 0x178a5d5c4810bad))))) (q (q (q (q (w 0x2543d84bad8aa6 0x2ebe0f686988f63 0x166c5a688ed0ba9 0x23b62e785ec8bab) (w 0x13425d8c6411729 0x1cdc4d44bb3878e 0xa645bb85b68e6f 0x5bc28a4b778662)) (q (w 0x10842668a80976b 0x1df43bf839d125a 0x1443c285050a02 0x2984282877c976f) (w 0x13543c284d306fa 0x16f44ee4bb980a2 0x2ee4280877e9777 0xcfc141861c9773))) (q (q (w 0x1db43c58553030a 0x139c3a5878d141e 0x24fc22489330902 0x1e1c5dc842b088a) (w 0x6160288785176e 0x61430ec5070ef5 0xd8c46189a8830b 0x2c00386dc9187)) (q (w 0x6925dbc87b001a 0x1ff25dcc00d000e 0x1e7a5dec8430396 0x5a44798bbf824e) (w 0x20f41e6885a9783 0x2efe09a8bbe9787 0x2f1607780df0ef9 0x202a502c1cb1409)))) (q (q (q (w 0x24a25e3c7f90422 0x2f26005800d000e 0x20525e5c1290f2d 0x1ffa5e6c77701c2) (w 0x2f3e5e2877501c2 0x5e60bc817d0ec1 0x18ee12e863b11e5 0x19225e4c86b1791)) (q (w 0x72c4434a3b9476 0x2144624bd1901a 0x3bc16b48c59402 0x96c023860297a7) (w 0x49c0b84bd584be 0x2f5e44985a882e3 0x1c1613c870516c1 0xd8a5a9c22516a5))) (q (q (w 0x5ec1b04bd984f2 0xa5c16c4bdb85d2 0xc6c0258218852f 0x10242ce4bdd8632) (w 0x7ac15981ac8813 0x3ec0d24bdf8a52 0xbfc0814be181ee 0x2f8e0048003060e)) (q (w 0x2d1a5f2c0851079 0x1d44c24be78532 0x116c2dc4be984ee 0x202c0e588848b73) (w 0x24025f5c25f11ee 0x5ec3c3494f929e 0x2a5e1758a9697db 0x1062491c33f1245)))))) (q (q (q (q (q (w 0x1d40b44bef870e 0xce45484bf1826a 0x2fce2df88be9523 0x2fd64b983711285) (w 0x96c12f80470435 0x10c625b843097ef 0x29aa5fcc2790fcd 0x5c0ea41dd83ba)) (q (w 0x74a0eac25b04ba 0x1bac00d8bdd0356 0x234c4a286750532 0x2fee00d81d294d7) (w 0x23a4196832b150d 0x243a543c27906c6 0x1bc5b74bfd827a 0x184432681d497ff))) (q (q (w 0x30060488b6e83ab 0x2682601c06f084d 0x1bc1b749a1811e 0x184432681d286df) (w 0x301e37a8570980b 0x302625884b71579 0x1822605c3e70ea1 0x26a442b4c0d8262)) (q (w 0x75e0eb8b6c981f 0x81c3ff84fb17cd 0xf941338b7a96db 0x21444a189730902) (w 0x2f9e18385ec96f7 0x80c6074c11981e 0xa6418c88d30e66 0x1f02101c7ff0662)))) (q (q (q (w 0x1df439982031822 0xc64469868117b6 0x80e3ff83310532 0xa641018b7b168d) (w 0x81c3ff8b6d109a 0x1e72101c8550442 0x301c3034b6d824e 0x17cc3244b7b8b0a)) (q (w 0x13ec0c186188be7 0xcc44e783188c33 0x80c14c8815040e 0x1baa101c8150ffe) (w 0x195c53549cf8cde 0x39402586130ca2 0x19d418c831b0036 0xa644a288d305a6))) (q (q (w 0x14d44e7873a94d7 0x2e744d985fb16ee 0xcc42fa885712a6 0x59418d49b38ffe) (w 0x234c46381658cea 0x273e14c8331128a 0xcc44e787330bfd 0xf944b949cf8b06)) (q (w 0x1ccc4638b779286 0xb8c2f685bd0bf6 0x16042c189b3139e 0x1ffc429851d0af6) (w 0x57434649b38662 0x1d7459489431192 0x1a041b0816f02fe 0x20a430c8a6b109a))))) (q (q (q (q (w 0x1ffc14c83310f7e 0x16dc28b8bf4939f 0x2f72535c73f118e 0x145c32a85b70cee) (w 0x160c2c7857b0c86 0x16f453587330bf6 0x254c17382e50bda 0x26cc29989cf05c6)) (q (w 0xcc42fa87bf109e 0x9443ff829910aa 0x1454273844a8cef 0x273e594875c9367) (w 0x29ae3ae89b30f39 0x19142e286b708c5 0x4b409a85b70b76 0x2d1c464870f041a))) (q (q (w 0xd82231c331149e 0x2324346868102ba 0x234c0b246b7918e 0x273a0b2c299128a) (w 0x1a041b0816f02fe 0x213435b894302ca 0x1ffc14c83310c32 0xb6400b899682cb)) (q (w 0x8340968aaf01d6 0x118c0c1866f042a 0x21343248b471192 0xcc43df884f00a2) (w 0x2ca44a144638532 0x1d743998197118e 0x161438182830bf6 0x1df423185ed0b7a)))) (q (q (q (w 0x254c17382e505d2 0x80c33b816505c6 0x59640a83310ffe 0x5fc0ba8a6b1099) (w 0x80e428816f0306 0x1452231c43d0a21 0x3ac30446778896 0x1c0e103826a8d6f)) (q (w 0x251627d81350cd5 0x1c0a4e7c439175d 0x11d42e64a6b80de 0x19363268610973b) (w 0x1444a18193125d 0x1b840df4bdd90a2 0x1ffc14c881497eb 0x49c3978170981f))) (q (q (w 0x1cbe2de8aca82e3 0x1a3e23983f30d1d 0x144407280eb0092 0x23cc53984c70a1e) (w 0x187c36689131156 0x213409a831b0cf2 0x13c4276884b0752 0x213c4148bdd09c6)) (q (w 0x26da565c7bf10a2 0x10430449b7824e 0x24340b480e501d6 0x135c4b94041824e) (w 0x1043084bdd80a2 0x18cc30f81510476 0xb9c172831b0cf2 0x213c414836306c2)))))))) (q (q (q (q (q (q (q (w 0x26dc09387ff0f7e 0x2f743ff8acb0f3a 0x3ac023868e8083 0x131c287851101ca) (w 0x59c0b4831f14e6 0x18d446986c91226 0x54609a86810d12 0x12418f891b14e5)) (q (w 0x3940758609008e 0x8ee09a816702d2 0x131c2878459097d 0x18dc31a89690da2) (w 0x18440d686c50476 0x213c41482eb05ce 0xea408487ff0f7e 0xa04308431f826a))) (q (q (w 0x1efc42788290476 0x11cc1f98bae8477 0x29cc263850f0a22 0x18dc31a89690da2) (w 0x54418f83650476 0x212c1d4884d026a 0x1e7427184f109da 0x104196832f0656)) (q (w 0x1efc428884f1052 0x1f82020cbdd0ffe 0xb44287832d08e6 0x29e41b283f3098e) (w 0x25a430d86d117b6 0x18e431a81510cd6 0x4d445586ff0c6e 0x13b442583a9109a)))) (q (q (q (w 0x213c41484e309e2 0x54617487bf10a2 0x5443ce832f02e1 0x2f74020877d179e) (w 0x21643ff8815181e 0x1092020c20302ca 0x23220a8c89f13fe 0x1041aa41658532)) (q (w 0x5c613c8af88083 0x303211dc5610be1 0xc7e30882d1825a 0x1c1a347c0e50d6d) (w 0x9e412f46b78422 0x16dc5ce85ba8d8b 0x1a4439081bf0dff 0x16da383c6110c2e))) (q (q (w 0x1b7c0d681bf0b86 0x1fc03c86128fc3 0x26de104825a9237 0x16ac2d483b30abd) (w 0xd7a2afc2390482 0x246c0d649ff84f2 0x275402e89a69597 0xd4c0204b9d8b02)) (q (w 0xbfc18187c0975f 0x191c36184be8607 0x90c124857c897f 0x1041a987e697bb) (w 0x21640288af8981b 0x303e6068279102a 0x303a608c1711029 0x1812607c84d0306))))) (q (q (q (q (w 0x16ea15ec2c1057a 0xbdc2c94c138a32 0x305e01d811a982b 0x132260cc1c105c1) (w 0x234c364831d14de 0x1e7419783630d02 0x278c278884b0256 0x144454412b90a2)) (q (w 0x12c42874a6f8652 0x2a1c21c843b0d32 0x231c34086d111fa 0x1efc427882904f2) (w 0x30344268051102a 0x2db440a4a8790ae 0x306e18185f096db 0x29be606827914dd))) (q (q (w 0x28262c18a090b51 0x147446387011726 0x307602080510606 0xb8c0378b750be1) (w 0x10f41b2825d0eba 0x90c12289390856 0x181c4678681040e 0x147409588c70af6)) (q (w 0x14440a8c1d0b2e 0x2dd613c8251109a 0x18142e88b3d0f81 0xc0c343899b1412) (w 0x30762b084f08607 0xd8c197879d1836 0x10440a88510606 0xe5416d854c8607)))) (q (q (q (w 0x245c21a85f11072 0x158413c804106c6 0xc4c56884c885b7 0x15340e0825b041e) (w 0x143c41c84b3072a 0x1b2448984350872 0x1a0434489171176 0xb8c18283650efa)) (q (w 0x9e40208815109e 0x212c2f885610752 0xb6c197879d09c6 0xc0c2cb812b0ac2) (w 0x20542b58a6f16ea 0x2a1c13c884d00a2 0x1bfa095cc0d181e 0x276c30b829d0e42))) (q (q (w 0x23dc12d81eb0092 0x1c3c49c83650aea 0x293c30386810de6 0x213c4148519118e) (w 0xcb419582110f7e 0x17642fa88531152 0x166a16dc85504f2 0x9e445443038ba2)) (q (w 0x245e17185f08b37 0x96c45d868106ca 0x307413c85490382 0xcbc3ce851b10a2) (w 0x215410882db0b36 0x20546068a870256 0x8ea095cc0f00a2 0x1bcc2ba423b860a)))))) (q (q (q (q (q (w 0x4aa16dc519149e 0x2162095c84d0306 0x230a537cc0d1822 0x205442c833104f2) (w 0x1452461c857181a 0x2144794a87832e 0x11240ca851496eb 0x303e26c8b6c981b)) (q (w 0x16a4503ca070bf5 0x256c4cd857d0b06 0x27243418687040e 0x27261988279156e) (w 0x2722608c279156d 0x29bc5bb8973181e 0x21640958baf0fce 0x27c2461c8c3102a))) (q (q (w 0x215442c89c98662 0x2164608868312b6 0x20544618baf0fce 0xcbc276879c9187) (w 0x4ac13c879106c6 0x20545d787e71186 0x9be48d826e94df 0x15ca537c97314dd)) (q (w 0x135c537436f86de 0x4ae10188c30256 0x15ce108865b11ed 0x153232dc2eb0f29) (w 0x18c409d48c386fe 0xdac24a413b8c1e 0xdfc211463186ce 0x2dde1fb85f894df)))) (q (q (q (w 0x9fe173827f06c9 0x29160778a450a3d 0x15f21a0c67d0681 0xb9430845998b32) (w 0x2ebe03f8a688cfb 0xac633382b10ee9 0x5aa333c1c11185 0x2c5dc48c3810a)) (q (w 0x303e2e88be69773 0x30463668489098d 0x2542470c8e10b59 0x304455149518396) (w 0x2362608ca2b11d6 0x1d5260dc1cb070e 0x298a60ec76905d6 0x24544744a6384f2))) (q (q (w 0x4d46084c1f9402 0x308609a8aa29823 0x17cc30f825511e5 0x4d419888eb15f2) (w 0x14a429285e09847 0xd8c12a831c984b 0x2002613c6890cf2 0x2a82614c84b01de)) (q (w 0x7cc3084aa18c3e 0xc1c5d341f38c12 0xe461d683909857 0x233c4b483f30991) (w 0x5045fe4c2d949e 0x30be09a87f897fb 0x222a618c0d30229 0xc0459f4c339396))))) (q (q (q (q (w 0x18b631680f28603 0x16b259fc279152d 0x1940524c3588f2 0x2d4628b8b50986f) (w 0xe062648381098d 0x2f9a61cc3870a7d 0x16144224c3b8b7a 0x30fe1a187c0987b)) (q (w 0x211a32dc65b0f55 0x2e62620c7fd05d6 0x462621ca7f05d6 0x116c2dd4c4581aa) (w 0x61c52a4c478532 0x1f0c415892a94ab 0x7ec3a24c4990ba 0x1d1612480a283f7))) (q (q (w 0x4de09b81390c25 0x132a09cc21114e1 0x2e321e8c13307a2 0x2fc43b34a718396) (w 0x2eb44114bf19042 0x6043a64c4b903e 0x23cc4124c4d82ee 0x31460428812989f)) (q (w 0x1e82629c1771219 0x2fc4431417382e6 0x3156070878a97e3 0x315e3bd84bb108d) (w 0x316643281351045 0xd3262dc4bb1045 0x12ec44742ff85fe 0x316c3bb4c5d8f1a)))) (q (q (q (w 0x144421a8c5698b7 0x5f43a54c5f8a1e 0x30f4424417d8302 0x318e1f2898898c3) (w 0x2d0a632c9d51735 0x319e0b58167010a 0x219a634c43511a1 0x4d44334c4f989e)) (q (w 0x4d43ab4c6b904a 0x5ac0b380750ebe 0x3fc08081a898db 0x2094108888c98df) (w 0x2b7c605893098e3 0x2bec46e8b731502 0x15a4299839d14f6 0x2c00381a28ad3))) (q (q (w 0x237646389b08347 0x21462881351075 0x23724d8c16b02ce 0x4a440b4b738aa6) (w 0x4fc36c4c0b8f2e 0x30d661a85aa98e7 0x238263ac02f03c5 0x10f44fb48e18aa6)) (q (w 0x261e13d898698ef 0x31e648688ab0f3d 0x160263dc5850e81 0x241c12e4c7d834a) (w 0x31fe1ef8aaa920f 0x2052640c43d0e99 0x1022641c7770956 0x66c5ef424d849a))))))) (q (q (q (q (q (q (w 0x2f7e2818bee8813 0x314a20ac4ff0829 0x14041e84bef89f6 0x10c627c843087a3) (w 0x2cda231c4f508c5 0x149437744f586ee 0x29460ce8a508ddf 0x26ca59bc19d1751)) (q (w 0x5fc5f44ba98322 0x13ee27d866a97d3 0x157a27cc4f91189 0x67c14841ab8356) (w 0x157e2838b328523 0x18fa281c5031835 0x13fc5b3463f8a0e 0x2316198894e8cd7))) (q (q (w 0x8ba1c0c4ff0701 0x161443744ff8486 0x23744658b90929f 0x2cce21b8bde9197) (w 0xffa318c6311051 0x12a440c424b8496 0x414f4b67902a 0x31340b98760853f)) (q (w 0x21cc254885882e7 0x24661bf89188ec3 0x1d2a350c6a1071d 0x17e25efc4bb087a) (w 0x7f42b44c1b957a 0x7f657d898d0cda 0xcd42b4c1270635 0x26e64dc844a989b)))) (q (q (q (w 0x2d7a577caef06f9 0x12a45e447478e8e 0x208a5ccc7c11732 0x2fcc40f4b6796ce) (w 0x6941ff4bf3904a 0x321607f896098a7 0x24aa643c42b14dd 0x1a62495c7db106e)) (q (w 0x1cdc3e788311522 0x154c5c8855d0b1a 0x9e42d685ab0a4a 0x170434b450b8a16) (w 0x10ec19681ad117e 0x1f6c41b88890872 0x60c0b888d10b36 0x232c61282f705e6))) (q (q (w 0x231c39280bb17e6 0x1edc55e4bf3869e 0x90449583311022 0x23f42d484390a4e) (w 0x166c2ef82f705e6 0x231c380868111d2 0x142c13c84b70962 0x12dc25888c70e02)) (q (w 0xd4c1a780bb17e6 0x177e0458b9a8a17 0x125c4f184470845 0x24ae04583e709a2) (w 0x2a644c382f90e95 0xbe45f449878aa6 0x261e4c387870eca 0x23f455ec63502d5))))) (q (q (q (q (w 0x2e6e13c8435010a 0x1d2c47e80751579 0x2af625d827917be 0x2d624aac39312a9) (w 0x2f7e5158c5b1842 0x1e144958b9b0ef5 0x3644c38a9905f2 0x2e6c4958c569533)) (q (w 0x36425d8785157a 0x24ac5cd8842957b 0x2af44c38a9910ee 0x2ec285810517be) (w 0x41606c8009069e 0x3f409584a91455 0x143a082c34f020a 0x1b34263492b8976))) (q (q (w 0x127409a88eb08aa 0x28ac62d84af16b2 0x22c25044af8a12 0xbcc2938b8a8943) (w 0x10e444c889b05ee 0x23f437388e916c2 0x1d0c2cd86810e02 0x12dc2a98279118e)) (q (w 0x13c244cca2b0962 0x2a6605289878076 0x2354045819100ca 0x15ca55ec8770856) (w 0x25e444286cd184e 0x235455e84a1098e 0x23f22b9c81f0856 0x210a46ac279118e)))) (q (q (q (w 0x115446a84350ae6 0x28ac254812b093a 0x226440f8861026a 0x41405d8279095e) (w 0x2ea257c50b069e 0x25e449a45739132 0x235249ac27909c6 0x11944aa8843086a)) (q (w 0x12a4095849d093e 0x12bc2b98877126a 0xd3c05d850b020a 0x2a6422384f0820b) (w 0x412257c0650116 0x304407941058306 0x1e449580010c5e 0x1b4430f88f300fe))) (q (q (w 0x661088c711d6 0x452079c0fd12c1 0x208ac0cf0322 0x207c41887cf058e) (w 0x4aa000c861015e 0x24d425488a701e6 0x15cc33f85090002 0x414000c34f0a16)) (q (w 0x210a079c1830176 0x2354215843513f2 0x3ce07980bb1132 0x60c07980010175) (w 0x3ce0c884ae8003 0x56a000c3530001 0xec05241058322 0x142e0b8888e895f)))))) (q (q (q (q (q (w 0x2f522b9c43d119d 0x1e2c06d82f513b6 0x21403f884701e6 0x20d43eb88ad11e6) (w 0x1fd413c887f10fa 0x208c195832d007e 0x187c2b9876910ca 0x166c324866111d6)) (q (w 0x9e44118a550f56 0x1fd4463868111d2 0x9e452a87ab09c6 0x221c28588230fea) (w 0x41a788230fea 0x155c4e58bd681e7 0x276c37d81ad04b6 0x23cc61680791236))) (q (q (w 0x21f441a87d7026a 0x231c3808171015e 0x192433088eb0c3e 0x208c2cd832b065a) (w 0x2192285c7f504f2 0x1eac447850b09c6 0x1fd413c8a5502e2 0xd3c07986d91046)) (q (w 0x1eaa000c001110e 0xd4c00040f389c6 0x1e444d240018306 0x67c0d085ba8a17) (w 0x18603083d68ae7 0x12721ebc45b1825 0xef408d462f96ae 0x1bee1f28c7c877b)))) (q (q (q (w 0x17e02f80570c15 0x4aa1d3c3bd074d 0x1ad21dec505069e 0x1a0c343895b140e) (w 0x9e419f858506c6 0x1e7442a85190d07 0x142343c50510a6 0x141442a479193da)) (q (w 0x205455c879c8feb 0x20ea40ac50516da 0xe7c44cc5010a0e 0xe8428e48a7893e) (w 0xc1f289d31312 0x24ae08087e491ab 0x135c0284935877a 0x2696283884092c3))) (q (q (w 0x296424f846515e5 0x27b628388429397 0x24d44d284d51395 0x24d61de810100a2) (w 0x140443049cb92e6 0x281e280886693f3 0x272c0808935114d 0x229e280885e8203)) (q (w 0x120a49acb230f2d 0x141c42444838a0e 0x24d44ba89aa9397 0x26ae28087c4926b) (w 0x205a54cc93300a1 0x14144294ab98a02 0xbe42c28704957b 0x11ae269846a8e0b))))) (q (q (q (q (w 0x2bce4fa8b5b0939 0x226407f89f51265 0x26ac1de8051114e 0x2772591c10112c2) (w 0x1b8c39f8a6515b6 0x2ac2371c5190e66 0x16fc37185fb069e 0x40436e89270b0a)) (q (w 0x108c34189089563 0x3f4266816f0332 0x27d422284990f22 0x15b42eb86cf0776) (w 0x2ac436c84d309b2 0x1b7424189270a32 0x404028867f0f9a 0xef46428b23077a))) (q (q (w 0x27e43828aba8d07 0x146453246cf82de 0x1e4628088628e0b 0x25c36781970309) (w 0x281c50c8353084a 0x2c8c3c883fd0882 0x4044d580ff15e6 0xef43418899114e)) (q (w 0x175c4be418580a2 0x27d45798379030a 0x226445389ab01fe 0xef40808b230d06) (w 0x321437d8482830b 0x6141de851d0202 0xd3c1a989888907 0x26ac07f8af307b6)))) (q (q (q (w 0x6142418899114e 0x6161de851d0202 0x120e49f89fd06f9 0x1ae22ebc3bd00a2) (w 0x2e8c43f86838dc6 0x21dc43d86cf9106 0x175e1de85d70dc7 0x25842eb8b7f0905)) (q (w 0x134c26a818507ce 0x2112241c3bd00a2 0x16fc34145d78a0e 0x1c4c5dd85ec8d07) (w 0x14644b886b505ba 0x277216ec9ed0bae 0x18a35ac5f90e1a 0x2240058067043e))) (q (q (w 0x16f42f6819917c6 0x133407e82dd0d6a 0x159428a84550192 0x13d42a88b79159e) (w 0xdf426c85850ada 0x144269818509aa 0x175c3418981134a 0xef44f689611396)) (q (w 0xbe449a40678906 0xfac4b08aaa843f 0x19e0c2851d00ce 0x22641e588a71265) (w 0xb7602883bd00ce 0x281a1f5c47f022d 0xef44be82dd0d06 0xb76033879113f2)))))))))) (w 0xb745078a991755 0xef444c83cb114e 0x2dd80ce 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150620989088540139614),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(27,7416311777694326096007),(32,117660227911766),(40,1835103),(41,6494024117452704669832),(47,8486466158036507517062),(48,114363102224523),(51,126458535534687),(93,11677712430),(94,12080865429),(100,1728667),(101,134704335896755),(104,64383048328715367900954771),(121,1139547059864403996),(128,12282028127),(130,56825306493165181198278796),(138,55616380669045303061651592),(149,14362820694),(155,122407096840672632358789126),(156,11585037213481465954351),(157,1825580289944514897476308764278790),(167,25942769221037435847080815516898551768567796441114),(168,1008920129541636238),(172,12684796050),(178,423371354281533466),(184,563001634427625504),(185,123155772473377),(188,123154966257689),(190,83572548182049),(194,126456119246943),(197,12986944728738331566097),(209,1026919682631073959),(210,94018043199622),(211,1026919683100868776),(212,124804368777350),(213,13578425000093626638381),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(223,194620672491619),(227,13208413748962376736809),(232,10846928735012546469894),(233,10847144907794660253702),(234,411078048925814595148352666896638757109794),(235,1121523315976298665),(238,1040455772629491847),(240,819750800968704134),(241,1035923583082487942),(242,1035927981128999046),(246,1842027226665984034),(248,11437508292489815449622),(249,16616688727486171559200521059907477510),(251,1035925232752582790),(253,126455515504777),(254,1117019716349255887),(257,14362001441),(267,10994520702001000833034),(268,10994736874783114616842),(269,10994736881380184383498),(271,623978000606390906284822233113),(278,837765199746654346),(279,1053937981860438154),(285,1121523314298642585),(293,9298226495469085237418),(294,16913375373),(311,247607957051781782249547120655),(319,1441182120080048145),(325,2029358041783033077782),(328,2028404386284037923462673126735878),(331,11437247068317056942099),(335,1338782651207984607975840436797446),(337,100067639189650),(338,102266662445202),(344,136351656902713),(350,139104060121269),(353,117659421892654),(360,14351864159359312551942),(365,481941791286313002),(366,128658296987743),(367,118210789040295),(375,8560325134194445836313),(383,139104932520117),(384,6752269527285920612497),(385,9335174026259726770348),(394,916185040805901156987932467227),(399,2028404386283927211470834052063238),(402,1288077325875019790),(416,2515266397298923014271456770277404),(421,1040445877025063113),(422,139104932528309),(439,109415461452963107158966287),(440,1135036313882026191),(448,856684733688636761329962795014),(450,118210788769875),(455,12027664488512367419398),(456,12027736552154121953286),(459,936862535436583047),(467,569517102945257196904988704902),(478,14362796127),(484,2028466290842674116885172300431366),(485,119861197529289),(488,1558304301049856011),(489,12175256455500821782538),(490,12175328513094859710474),(491,13651072556336153288754),(501,7859263322892843270280),(502,8707921672962785788108),(508,37782510941179011878223904),(511,1135036313881641130),(516,1819518574713471015),(518,4612154436773059362848),(522,12322906976431257542726),(536,12987052816778052313120),(545,579421832554398342737652990090),(549,1026944424327389329),(552,117112015798416),(561,1585320401255530513),(565,1013430327044628626),(572,309521583849251543470790049826),(574,134704805863570),(592,1058460275534078091),(599,62871558931738411075223692),(607,2434136767347830231678982132613144),(615,128108541313191),(626,1139547610493157557),(629,125359426699421),(632,139103523373213),(633,9298172442926768193692),(634,138555176919241),(635,12618009843415447429145),(636,436892597718614038),(637,436893146467745814),(638,1540281106246066246),(639,1053939631262097546),(641,3948067150369521066031),(645,423369154452783121),(646,1058459725644046478),(649,4464548966684518973472),(653,1917155),(654,1884387),(655,1288077325875019802),(674,15235342503),(677,1044962122311188519),(684,8412701700842472407194),(687,43433863675926),(691,128108541313192),(692,1414163272303001629),(694,138555177107684),(697,24830951459),(703,1062978719843696715),(713,2515288693821595256373964144181282),(716,1058458625931321514),(717,51681073422368),(718,138554371571884),(727,463920795304517711),(729,139104932905173),(732,13651113082135461191735),(741,7708107968796173829898439934574626),(742,13724936103172250435636),(746,9335169522660099391660),(747,128656685744223),(749,1058460275534569670),(751,8671005660219421368459),(757,13577925168710212747312),(761,423371354281426970),(768,70730204160228680669446282),(769,16616688737389691836617105506075492358),(771,3473502),(772,14351864145614343323654),(773,8486466158039661658246),(774,14499438098204019736582),(775,14647012050793696149510),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,6510051384),(781,3449143),(782,113259898986520),(783,3514655),(784,3547451),(785,2213875032013177880598),(787,1582191371073917348503010435743750),(789,3514641),(790,118477903405421912725274630),(791,69521278376644494559953030),(792,1540348726613663766),(793,3514653),(794,3383583),(797,27505239328232134907527182),(798,1117015865104793657),(799,43432856993809),(800,14499591230488700059682),(801,14647165183078376472610),(802,14794739135668052885538),(803,14499591248083033849922),(804,3539038),(805,229255959691314),(806,10884029392041627942946),(809,3186987),(812,8523413684433464967302),(813,1116992773615460380),(814,2482270),(816,3547439),(817,203421664428114),(819,127558851551271),(820,35062464699988652599853078),(821,1558304301049831450),(822,127008023109782),(823,3547447),(825,2213875031462952304666),(826,1396148323836420118),(827,1026944424326987921),(829,13208332681418425950255),(830,117269494108169190139822114),(831,1035908187906162790),(833,968342647482441831),(834,3088705),(835,5050899416768782030466511316312096),(837,3547457),(838,423369154989801494),(839,14351864157160289263626),(840,3187043),(841,14647165200672710262850),(842,12064621012759039246370),(843,14942313105852063088706),(844,15052993570294320398402),(845,3219787),(847,3318087),(848,15052930516600733884422),(849,3187019),(850,3252597),(853,3481935),(854,3514703),(856,2028478670243140771177216585777168),(858,4612208495364972273746),(859,3948026603128125538351),(860,208915598876779),(861,119861197562054),(862,3357699279667662995478),(863,3449175),(864,3514711),(866,166029410222094),(868,3383643),(869,2842911),(870,3514715),(871,9298276031765712560231),(873,1058470171206344843),(874,299616552193190518950048956448),(875,194070782279728),(876,1116972981198831736),(878,1053922586415644778),(881,9298276034515499262167),(882,11437949708475216355366),(883,3449191),(884,16616688715106468934918845048620662790),(885,1396148323836420134),(887,297137347494716228791800496162),(888,1441184319573041169),(889,3416427),(890,3481963),(895,112443752373287389384572978),(897,792729752825872427),(898,1612355194233610310),(899,503638508511075218679651362702857299361826),(900,70730683825120790760251596),(903,3416435),(904,3449203),(909,122408203798455938494070850),(913,6789122481387425939603),(916,1585320401054597152),(917,1040449725315760270),(919,203426094538802),(920,4612231017761222754398),(922,931005871208383140415272714336),(923,68727597678652),(926,10551947485560669921312),(927,3383667),(928,68727262249054),(929,3440734),(930,71635238106271946609098888),(931,111230510556028852398514224),(932,1441184320109936669),(936,116009685147786),(937,125358487199944),(941,113259361722383),(944,9298167937122211668057),(952,684627416971264024),(968,128657491050591),(983,13208332681419164295238),(984,1040445326933483655),(986,819735405792378934),(988,837749804301860922),(990,118207903088787),(992,963869287847886934),(994,981864992377716826),(996,166029410254886),(1000,563008783602286640),(1002,1040455772629557383),(1004,1044962121035997319),(1006,1135006073687965820),(1008,67133518578305132504567109716080394274),(1010,118211392749703),(1012,2150183023526277184971203076702218),(1013,127008023109779),(1014,1855549574715605080),(1015,15089733922307694616582),(1016,136904701190297),(1017,1441220608355901472),(1018,128657222615135),(1019,1711543788650274848),(1034,64684394240808349327941679),(1096,1008901983707070513),(1097,13429788191944845393964),(1098,11678122033),(1099,1504255607157899334),(1100,14631419999),(1101,196819561537571),(1102,113813010628689),(1103,113813011112078),(1104,1360113478899417105),(1105,2629919),(1106,1117019166458323040),(1107,15369715807),(1108,51681073430560),(1109,1288079525166710806),(1110,86447346669393527331102742),(1111,136903225057464),(1112,1121523315976560841),(1113,1058459725644292241),(1114,157783677075488),(1115,3449209),(1116,1008908577555570715),(1117,3383599),(1118,193520556769360),(1119,544999333499224152),(1120,1035947773545725979),(1121,10551960991960700026902),(1122,563009331009093680),(1123,3383390),(1124,423371354281492506),(1125,76171477256676639001739320),(1126,53332421509152),(1127,53332622835744),(1128,436900846807679008),(1129,3383611),(1130,71032472508611137922777223),(1131,3481959),(1132,481941791286280230),(1133,1067478470241165512),(1134,544992735825428536),(1135,118211460325511),(1136,544992186069549104),(1137,1026937277300465809),(1138,3547423),(1139,11142297321521979711530),(1140,175925618925600),(1141,3506270),(1142,139104932765880),(1143,96722109052197495193927712),(1144,118210788794503),(1145,1288079525166710798),(1146,1288082825849298958),(1147,11142315338119512449038),(1148,15033565217),(1149,13577348622738778431536),(1150,124523823969273488976773152),(1151,1396182408629731366),(1152,1441220604195176496),(1153,1657391190573965353),(1154,118211527385238),(1155,28411527860067136100843534),(1157,2629947),(1158,10551960980964577091606),(1159,963850593868234838),(1160,7674750867052342616200),(1161,3514721),(1162,2892097),(1163,16712007737),(1164,14428987415),(1165,14942159963120948363279),(1166,3416379),(1167,2580767),(1168,8264992611671437213754),(1169,563013731203301405),(1170,1008926723591340128),(1171,1134987379708313724),(1172,1008886590141939808),(1173,118211393020039),(1174,1026944424797151439),(1175,1139536065151492256),(1176,1040449725382910154),(1177,139103523578056),(1179,9335065931070697062478),(1180,3481903),(1181,1445681871819423758),(1182,1396217593001721878),(1183,1026944424327389391),(1184,138552827412575),(1185,14362984543),(1186,3579078221850168524822),(1187,2213875032013177929754),(1188,2810143),(1189,28413003779752411122581526),(1190,2547999),(1191,1053965466496508000),(1192,3800452647788931833870),(1193,1117010367546572857),(1194,76472970792329436978602183),(1195,1396148323769171990),(1196,9150593984536427307062),(1197,3416445),(1198,14315123807345938333762),(1199,16980418748),(1201,16913375404),(1202,1414163272303042586),(1203,2213825487468333629454),(1204,3416411),(1205,968388282987126926),(1206,7674777888649368436870),(1207,15369683039),(1209,14631485535),(1210,138548934582331),(1211,563001633689305117),(1212,1035930179346415677),(1213,120410953310406),(1214,136354072559711),(1215,1612355193964904486),(1216,136353267253343),(1217,136353804124255),(1218,3468240113826955182094),(1219,9335079408334005215369),(1220,8670987639222433071242),(1221,1053965465020031072),(1222,1040455773166624934),(1223,7711644334306893152404),(1224,28411527860064937077555214),(1225,118211795402899),(1226,134702658117778),(1227,51679194169358),(1228,16711983288),(1229,3481969),(1230,1540281106246066198),(1231,138554371612844),(1232,1040445877024596103),(1233,94905289007684416478355482),(1234,15369617503),(1235,8412701699742960402574),(1236,208915598876732),(1238,8486484158686758821927),(1239,69823804979453883109982342),(1240,708167596529302794111547605014),(1241,1026944420837302417),(1242,4612231017761222754360),(1243,11142099159290017587238),(1244,8412728725739240865937),(1245,2028404384168011861222355525255174),(1246,2170465435547780508135207559380998),(1247,11142315338119445266446),(1248,1117021357562339383),(1249,1441220603456782365),(1250,1666400589724663858),(1251,1630361895893024810),(1252,208915598762043),(1253,138552290541663),(1254,1414162722278686746),(1255,2028481146123219314910669719347234),(1256,129207784136843),(1257,1058466322848465038),(1258,129207784038539),(1259,1441218404903419936),(1260,1058470171944542378),(1261,2089335797133173826439968242941962),(1263,936862535235256395),(1264,1666385743700254775),(1265,139103523528904),(1266,936859236700323945),(1267,15369437304),(1268,11031603344631304355874),(1269,1135020363916157006),(1270,126457662455903),(1271,1058466323049865370),(1272,208915598762044),(1273,1040445877025054862),(1274,118211393167510),(1275,1657393389530382384),(1276,126458467762271),(1277,125359426855112),(1278,968388282987135177),(1279,175925887434799),(1280,193520556695584),(1281,1135044010866147540),(1282,31435871654542306642878486),(1283,138553095848031),(1284,1657461567976308784),(1285,16710967353),(1286,14631461010),(1287,1121530463070748872),(1288,1058466323049431179),(1289,1914056233065988110),(1290,138555177107668),(1291,1049464071731683532),(1292,15101173920),(1293,8670987648019868516461),(1294,1026944424327372960),(1295,986406529854464198),(1296,1058466322915647686),(1297,819734300642893839),(1298,819750799357165583),(1299,1288077324331466777),(1300,123615875086320927223398406),(1301,53332622901280),(1302,51683154083866),(1303,58829979664463),(1304,53332421525578),(1305,127007620407462),(1306,28411823044005510519111694),(1307,1441220603993653277),(1308,1630371791766306890),(1309,423364756406353958),(1310,262466865186225991416331493382),(1311,1139539913509396685),(1312,1139539913509298381),(1313,1657384043413250121),(1314,3209985700644520198170),(1315,1657384043480358991),(1316,61057026490673648194666635),(1317,136902688170168),(1318,14315123789751940145186),(1319,3407966),(1320,247605539200129040543652315146),(1321,1855551773738893372),(1322,436900844861259805),(1323,423370803921633306),(1324,14430126215),(1325,114363102478471),(1326,1950088878576943126),(1327,1035946125889749192),(1328,986406529854464201),(1329,1657384043010449455),(1330,1612355193965133894),(1331,136904701657257),(1332,14942272563556993163270),(1333,792729752825061391),(1334,936862535235461255),(1335,936862535503691847),(1336,13208350699117684908079),(1337,190221619118139),(1338,1540279456911474743),(1339,12322888965331752706122),(1340,1441184319908610073),(1341,125908511481958),(1342,1396163716999209010),(1343,819754099772031030),(1344,127008023134415),(1345,1288072926284955665),(1346,1441182120482701337),(1347,123709018022033),(1348,118211795427475),(1349,1558298803491651610),(1350,53332421574688),(1351,932356186829086859),(1352,15089999657227509891106),(1353,16617114724944771795730637837180223498),(1354,124808462950539),(1355,544987235649716256),(1357,128106460790951),(1358,127558852591655),(1359,127006881423399),(1360,1932094270068727822),(1361,51679194202134),(1362,136905573720217),(1363,8523422699330979070151),(1364,12212194965348715659298),(1365,138554237534410),(1366,1135036313881903306),(1367,29922832695026112912244742),(1369,2028466291749552967052931537059858),(1370,203426093613138),(1371,1441220604195110944),(1372,119859250454586),(1373,119858445148206),(1374,126458199326815),(1375,563008784273490000),(1376,2068998919981883390543564107759622),(1377,9298217483321558556876),(1378,14429085719),(1379,16711065657),(1380,190221619183645),(1381,2028404384168122559704495900737551),(1382,138554237567178),(1383,128107534688406),(1384,262473514573395310948597170186),(1385,229256563949676),(1386,118211594543305),(1387,13873608934620693921833),(1388,6369444156507045711141828766867503),(1390,119861197570246),(1391,127008224501961),(1392,1896072624640639014),(1393,8744666513181148037259),(1394,1121523315976626377),(1395,118210789040281),(1396,1378133375638200343),(1397,1121514518205628566),(1398,14429634631),(1399,8523422700980582105292),(1400,127008761258150),(1402,226503153811488),(1403,1693422187489067064),(1404,563001634427633696),(1405,1044962122311327951),(1406,229254751731762),(1407,14020088512499107201081),(1408,14363025554),(1409,75264192001658714507755542),(1410,119861197545673),(1411,118210788909194),(1412,202317119479825),(1413,125359024046237),(1414,202324166148144),(1415,986405979695562898),(1416,136904768422005),(1417,2150183021712667094620374800023562),(1418,1666395639304904723),(1419,8560329705972183711912),(1420,113808983597131),(1421,8486511180284925698087),(1422,127008023060630),(1423,16712106041),(1424,1026944424126046365),(1426,1026944423991443613),(1427,188022327394323),(1428,123708950970513),(1429,1049465171377447046),(1430,13825851438),(1431,1441220604195176480),(1432,828762947891413043),(1433,12322888959833657188366),(1434,63778251849810),(1435,247606446115881703097323814922),(1436,28412671598735401274228753),(1437,127008761233513),(1438,136904701305001),(1439,544987235649708064),(1440,3506273),(1441,927843788289327131),(1442,202317388120111),(1443,563001634427650090),(1444,163425616307353245215308726278),(1445,16645005492),(1446,1139547061005811892),(1447,8523413693231168536710),(1448,127004733890631),(1449,1139539913509134509),(1450,1139539913509036205),(1454,1035927977034801206),(1455,1657391190574424112),(1456,1657391190574424111),(1457,7416311777694326096017),(1458,231453774987314),(1459,9150593984536695742522),(1460,69521278376647797188968648),(1461,13355929156955920621615),(1463,1058466322915647630),(1464,1013423729169260689),(1465,544992186069614648),(1466,10551947481162623344672),(1467,1711436585662816333),(1468,1049465171444646094),(1469,563008783870836778),(1470,1121514518809747640),(1471,2040037),(1472,927841585306673206),(1473,129758144315435),(1474,6789217058629136621704),(1475,927841582420713487),(1476,9187293788211378331784),(1478,1612347497450889254),(1479,8670996655768945770638),(1480,1135043460975263849),(1481,8707921672960638042284),(1482,14462490573459618586630),(1483,1117021365884239977),(1484,74961665921321318558793817),(1486,71032804635591001771688075),(1487,13355924648408021327914),(1488,1666395640378908759),(1490,9298276004824792498293),(1491,124806650757288),(1492,1026944420635943057),(1493,9298280544162440577224),(1494,1693419988130259000),(1495,122407096840666035289022479),(1496,2028374673607142817089751238328326),(1497,120410617364555),(1498,15101198369),(1499,1053941280395296874),(1500,1026919682631098536),(1502,8486430115490425069607),(1503,119857236893723),(1504,86446239585475346231984142),(1505,8265123242997524987979),(1506,117657945169943),(1507,8633913996085943459883),(1508,1008905284121591904),(1509,837755298705260571),(1510,963872585039691799),(1511,117659959230487),(1512,9150620988537844391975),(1513,1396163716999208998),(1514,3367548648892260790728930442054176270729756678),(1516,175925887361056),(1517,175925887426585),(1518,129206173704365),(1520,968367938397724810),(1522,1008919572671488015),(1523,136905573703833),(1525,747786514375139103323181146126),(1526,126454038577185),(1527,1288082823701569558),(1528,5801348568476083305586903398866976),(1530,224307486441571),(1531,747805852612901954708832616486),(1532,117659421818929),(1533,10847144907794660253719),(1534,7896048723000072126550),(1535,1058466322915647503),(1536,8670956117324985655441),(1537,114363102445583),(1538,2069053383298060412922936460328966),(1539,1914089222441812010),(1540,2535600814892773518725530872250402),(1541,981886983817609243),(1542,123708950945937),(1543,139104932503705),(1544,3579091738698243858464),(1546,20605488376131206670254114306051637282),(1547,7416419864085382987921),(1548,828762948696719399),(1549,7707625169459404252292770085273634),(1550,1116992772810154000),(1551,436892598322716704),(1552,423388396711575574),(1553,4612109406824099602464),(1556,981902378725490711),(1557,9187500967539139477657),(1558,3579091738697572548634),(1559,837769592356388891),(1560,55617266144289887205113992),(1561,9150639005139001606187),(1562,7464236255726741517752486557253666),(1563,62870046285209169762017416),(1564,13208332681419566997542),(1565,136901345615989),(1566,1053955570891857998),(1567,64684505060910222651138134),(1568,1117005969499996217),(1569,9150404814659709632569),(1570,7859141725703172726934),(1571,13651032017342168522807),(1572,539769061058762446553242501160),(1573,113648177664765879021682744),(1574,1414199006430904349),(1575,86447494243346117275418638),(1576,927843781712404495),(1577,76170997623344365080494214),(1578,1116976278525370391),(1580,1117012566838542363),(1582,9298275989428407902297),(1583,106394622638973019944108064),(1584,1135035762783133774),(1585,71032730817082911062605962),(1586,8671005666816961405067),(1587,708163969013839079286820306966),(1588,436900846807670816),(1589,1135026965348057115),(1590,708167595791243879978815979542),(1591,1022435325195247754),(1592,9298212957725321977899),(1593,74961481197161656525832312),(1594,1035937327380496551),(1595,13577366647034033340433),(1596,86446239585475346231984150),(1597,68727262240862),(1599,1135036313882026189),(1600,702640713217220636),(1601,7896044216647773003834),(1603,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499601,get4 s2499601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110457189330b39 0x1b4c4ea89d10af2 0x229c1e582dd07d2 0xef40c280671132) (w 0xe92033c51d00a2 0x9e449d41858776 0x205416142dd91d2 0x28843fa834f06a6)) (q (w 0x13644a0837d072a 0x14426b84d509a6 0x19c4a1896f12e6 0x2c1c0d4898c874b) (w 0x16c1dec39d0fd6 0x404498839d084e 0x204a080c3a500ce 0xd3c10f447f8a0e))) (q (q (w 0x16fc028851502de 0xe6424f80fd0c3a 0x134c26c89cb06fa 0x26944c084d709aa) (w 0x4041d2806700a2 0xdf42b0856c843f 0x2dfc26b84d509a6 0x22640338051043e)) (q (w 0xb7c2a641018202 0xe964ca85ec843f 0xdf41cc83bf043d 0x269444c84d509a6) (w 0x40403380511286 0x120e232893e843f 0x1fac540892d1419 0x144033853314f6)))) (q (q (q (w 0x25bc49640678202 0x404028806712e6 0x141c3fe4067843e 0x15442a5410180ce) (w 0x141e1758100843f 0x152e03385050ffd 0x2502282c5050081 0x1a1c161461d8b7e)) (q (w 0x140440042c386a2 0x237c1de450180ce 0x1402343c93107d2 0xd4455c46d385d6) (w 0x152e175854a8df7 0x24c438483dd0779 0x161435a89ec8e13 0x17c422a85bd0ac2))) (q (q (w 0x141c4c08b7d0bda 0x178a386c2e31396 0x19bc45b82d7043e 0x1ae406c873b0e72) (w 0x175c0808399093e 0x272a10fc9cb0b7e 0x27b402884d70d06 0xdf426b821f0bae)) (q (w 0x14426a89a509a6 0x23141a8847e8e27 0x1b4053826d0512 0x19c0cc830b0372) (w 0x135c4e584d909aa 0x40c001802500a2 0x1ad42de85ed021e 0x16144f6845508d2))))) (q (q (q (q (w 0x2de456783c30aca 0x1c4c4c08a030ac2 0x146c4e580670a2a 0x134c1be85d70e1a) (w 0x14426b84d5134a 0x13342b08acc80db 0x141c4c08b7d0be2 0x134c26a837d09ae)) (q (w 0xb8c03689a500a2 0xb5c54f85e2821f 0x1c5c39f866f0e4a 0x36455585170b6a) (w 0x126424f8455099a 0xa2602884d70732 0x281423f83511659 0x126406c837f0cea))) (q (q (w 0x135c55584cd093a 0x1cb433780510202 0x27b428e85530bc6 0x13541be81010512) (w 0x43c03689a509a6 0x14426b89cb0b7e 0x14742668aaa821f 0x2604501856116f2)) (q (w 0x13541be84d7021e 0x1b44d2805109a6 0x43e530837c80db 0x1b8a144c39d143d) (w 0x1474561810f16fe 0x134c26a84d70512 0x87a036c05100da 0x145c334410f8a36)))) (q (q (q (w 0x43c2a68aab0382 0x16fc24c84550202 0x2aac2eb410f9396 0x43c4f6851d0d06) (w 0x3644c084cd05d6 0x40448284f50932 0xee41df84d71396 0x14426984d506fa)) (q (w 0x2eda080c06d134a 0x2dfc53d8ac30d9e 0x6f429581b70376 0x14426a84d7125a) (w 0x152c036c06d0202 0x1c9c2c28ad28203 0x154c1b885e30fea 0x25044a18abd0a3a))) (q (q (w 0x1b402884d70c3a 0x16142a889b4821f 0x288428d87f50a8e 0x1874080810f072a) (w 0x250c49684d71282 0x134c26a896f06fa 0x1412080c06d00a2 0x250426c80670586)) (q (w 0x28842b0851502de 0x260c26b8a030776 0x134c26a837d0202 0x1444a1896f125a) (w 0x1a0c4fc406780da 0x25f43c8851b03fa 0x22641e58933140e 0x19c02888a712e6)))))) (q (q (q (q (q (w 0x24cc1fe8aaa80db 0x4060338051114e 0x2aec33786750df5 0x1b4c2f18a050e5a) (w 0x3641bf80670a02 0xdf423d849d0932 0x27e428e85530202 0x24cc50385bf0d0e)) (q (w 0xf2c036897d114e 0x19c02889731132 0x2a0420e8acc8203 0x40449f847b0932) (w 0x1441e5893300da 0x19c453889912e6 0x4065d58a0e80db 0x237c38488a71266))) (q (q (w 0x25cc44c806d00a2 0x1a1c080410f80ce 0x229c44c8933021e 0x144036806712e6) (w 0x19c4b988990796 0x12045408a0e821f 0x43c222893f08f6 0x25cc44c88a700da)) (q (w 0x314a028c05100ce 0xe6c24d40678362 0x19e0d4806680db 0x202c3ca89a30ff1) (w 0x87e1bf8adc821f 0x17c2144c3310c45 0xafc06b42c38ace 0x127a06bc117023a)))) (q (q (q (w 0x1d32014c029004a 0x131a1cec17f02ea 0x2ce21e1c051026a 0x1d5c14180df05d2) (w 0x5bc0c981950eee 0x5e43c0441d80a2 0x60c41e417982fa 0x11fe0c1886e82fb)) (q (w 0x1db224dc1750f3d 0x256c57f450182f6 0x1445278a2b0c32 0x72c32e82608a0b) (w 0x60c42d450780a2 0x152e5bf8a0e8a8f 0x20ea280c1750a01 0x2dd442d4565886a))) (q (q (w 0x18762268a868baf 0x2c5a311c39b11e1 0x197629581b70a5a 0x19a60c181750f41) (w 0x1a0e06780f7022d 0x1eb2343c2b106c9 0x2b243cd46b582ea 0x1d940e587548d9f)) (q (w 0x1b8e4a788728da7 0x21c237dc47b14bd 0x60c40147098306 0x1c4e0288a2c8e1b) (w 0x1c9e52f86fb16d1 0x13aa396c9eb108d 0x704135473995be 0x5ac16b826d00de))))) (q (q (q (q (w 0x1a2c472866f06ca 0x1440b3473f80a2 0x5ae028816a82cf 0x143a247c051091d) (w 0x1440b4450f80a2 0x5b6028816c82d3 0x13220c5c0510315 0x14426344c980a2)) (q (w 0x131602884c4898f 0x124a288c0510a21 0x14424a449380a2 0x12460288490892b) (w 0x23f2265c0510995 0x14420b479180a2 0x10660288418882f 0x265a20dc0510835))) (q (q (w 0x1444c847cd80a2 0x1fd602889848fd7 0x28d240ac05112ed 0x144515489980a2) (w 0x2316028890c914f 0x231a346c0510d19 0x14439848c780a2 0x192602886488e63)) (q (w 0x293a3a1c0510e85 0x14447548df80a2 0x181e028860691d7 0x2a8a478c05114ad) (w 0x14405d48fd80a2 0x24260288af88177 0x2d1a468c05111a1 0x14455f490d80a2)))) (q (q (q (w 0x236602888d89263 0x1b5249ac0511669 0x14446746d580a2 0x22fe02888be919f) (w 0x2f023a0c0510e81 0x14439b493b80a2 0x232602888c88e6f 0x2dea4a0c051152d)) (q (w 0x14435b494380a2 0x1f4602887d08d6f 0x22a20b8c05102e1 0x14416d48a980a2) (w 0x253e0288a3a85b7 0x25424b0c0511821 0x144616495180a2 0x17ce02885f292df))) (q (q (w 0x29524b8c05118bd 0x144611497380a2 0x25f60288b3e92ef 0x5922cdc0510b35) (w 0x1445f8416580a2 0x241e02889069303 0x2dca465c0511195 0x14463d498380a2)) (q (w 0x26460288c78930b 0x23724cbc05118d9 0x14463348dd80a2 0x269602889b09347) (w 0x2318c0510c61 0x144285400180a2 0x26ae0288c688a17 0x2382289c0510a25))))))) (q (q (q (q (q (q (w 0x1444a548e180a2 0x26c60288c209297 0x23aa028c0511185 0x1b3447548c39542) (w 0x272e0e587ea936b 0x218a4a4c9490929 0x116c36749dd8422 0x2f2a367c8391076)) (q (w 0x214a4f5c1671156 0x1d724e5c7ff1396 0x1dc0b549ed80ea 0x87610e824e93f3) (w 0x1ce2127c9190831 0x12e434c473989b2 0xb0418544b38966 0xc2e1a980ba8583))) (q (q (w 0x228c0b444b997b2 0x109a378c1270de2 0x3fc4c949198116 0x264e368851081ff) (w 0x21420c4a038872 0xb841a780ca940b 0x10b428840cb8bda 0x281e1fd844e885b)) (q (w 0x5a22b3cacf0acd 0x36c30a4a0f824e 0x96e0f5825a943f 0x10c11f801303e5) (w 0x26c04e81690162 0x10e157807502d6 0x12c00d81eb0c05 0x5a412f825d0162)))) (q (q (q (w 0xabc472866102d6 0x84455b88928137 0x8fe0fa86ee83e7 0xd8a0eac25b03a9) (w 0x26e34583650136 0x17c41dd84cf0195 0x133e182849f093a 0x6b4172832b06bd)) (q (w 0x724104820f0c26 0x198412f825d0386 0x239432446038d16 0x45a515c16d0ddf) (w 0x1ccc2e540bd817a 0xcc432488c70d16 0x28b60458c368b97 0x15f251ac95b11bd))) (q (q (w 0x8444784a3b8b2a 0x295619f8bd8949f 0x228251dc3db1475 0x180421448a184f6) (w 0x76e0ed854e8c03 0x291252bc45b0e25 0x116c2654a5f824e 0x1b2e36584ca94c3)) (q (w 0x5a254bc25f0175 0x2ee254cc6af11ca 0x298254fc309060e 0x116c24a4aa1878e) (w 0x2aae042830a9547 0x105a558cb790bd1 0x231c57a4a999532 0x207c4a887f89573))))) (q (q (q (q (w 0x231c3404abb97d6 0x1e8255fc361157b 0x205a561c8190e92 0xa2a4c8c99113d6) (w 0x181a145c0df02f6 0xa0c2d54ac99336 0x2ae44cd88fa959b 0x1b341e148fb8c0e)) (q (w 0x125238ac5bb0e2a 0x5d43cd4ad38d82 0x192e32588de95b7 0x2b8e0ce81a10ae9) (w 0x5b2517c45b145d 0x104c24a4af3810a 0x2ea24ac4cb02da 0x60c4674af586a2))) (q (q (w 0x5a257fc42b15f3 0xcc0554b0793da 0x36447e4b23811a 0x2f2596c1210406) (w 0x4ac5fe8035036a 0x1d143e04035965a 0x45c05ec0d302a6 0x5a40b3806f01b2)) (q (w 0x2ea3a2c1210406 0x9408b4b239646 0xcc05680ab02a6 0x2cb42158510965b) (w 0x2f259ac20304da 0xb8c08e811f004a 0x1a043688b3506ca 0xd410187450c6a)))) (q (q (q (w 0x21340958bfd0066 0x59a05ec8511752 0xb8c06c83651146 0x80c0aa811f022e) (w 0x5565fe80330242 0x1d1634782e70c21 0x2fe20aac1550255 0x34c0a987c1043a)) (q (w 0x10ac27d415384da 0x54c08b8b2d01b2 0x80c05e815504da 0xcc01a83230242) (w 0x2ea4426812b17fa 0xd1c61f403590a2 0x54e4288ba8817b 0x1a620aac1910069))) (q (q (w 0x12dc25885bf16ee 0xd0430b850f0a22 0x1b441b082ab0472 0x18dc31a895b0d02) (w 0x215c0b588990fea 0x45c171830901b2 0x20a43df884f023e 0x52c18687ff0406)) (q (w 0x876037804103ce 0x1f9c191c97d10ad 0x6bc08e80890612 0x33c3ff8203020e) (w 0x54c4268039043a 0xc24191421d8322 0x23401287e7023a 0x6443ff8203043a)))))) (q (q (q (q (q (w 0x17c44a9421d8072 0x1ba244cc20311d2 0xb5c00b80450556 0x2394337816b05aa) (w 0x8e428884fb0db6 0x1442374c36506c2 0x1ba4596c6891226 0x7fc06c80ab0856)) (q (w 0x213c08f811705c6 0x1ffc10188290f7e 0x79c0a9884d0322 0xc259ac21d0072) (w 0x1ac0d7837d0772 0x7fc0fc80a300ca 0x35401c8191021a 0x1ac50b410d819e))) (q (q (w 0x142102c0a3040a 0x226441c86810c6a 0xa1c10087e711c6 0x364083802b040a) (w 0x80c428810d023a 0x35410e80390322 0xf12028cb35019e 0x4740d7837d005a)) (q (w 0x7fc100806500d6 0x33c02880ab014a 0x214410e8b3501aa 0x102028c0390322) (w 0xb8c60f410d86a2 0x2944718839023a 0xff41be803b0403 0x243c083822300c6)))) (q (q (q (w 0x1a40ad80d5019e 0x2f4426820310a2 0xd43f3804100a2 0x8160c88153021a) (w 0x2ae41368aff0155 0x21341018b8912a6 0x1440c881530f82 0x444066421d840a)) (q (w 0xdf4240847b058a 0x243c150821d0076 0x34c0ad840700ca 0x2f442882050f82) (w 0x64401a804100a2 0xd9413986e8819b 0x44628886db0d16 0x9b441c80850fe9))) (q (q (w 0x44421580ab084e 0x20a43df884f05c6 0x3643f387ff0406 0x4340668033005a) (w 0x2e140a9884d0322 0x2f40ad80690f82 0x64401a804100a2 0x20e201ac0cd0066)) (q (w 0x1a405288e309f2 0xd406a80d30f82 0x2134101885101b2 0x54c08687e700a2) (w 0xd606680330322 0x34c3e080690401 0x644101885101aa 0x3340198035022e))))) (q (q (q (q (w 0x4343f38051109a 0x1a5a01ac19102a6 0x8e40f481ad0872 0x12c41b2836105ae) (w 0x254c2878511096e 0x1f041538b8910ae 0x1b440ad8069013e 0x18d4067861b0d02)) (q (w 0x5ac5fe81070c72 0x1efc42780d9004a 0x6443ff82031052 0x14405e8153109a) (w 0x2ae01a806f0082 0x6440ad809f022d 0xd40208051017a 0x9e404d40518156))) (q (q (w 0x20e421a85110db6 0x213c046808f0fce 0x1bc10188290f7e 0x20e421a8af8811b) (w 0x33c046890f0116 0x213401a815500a2 0x15042f4403582a6 0x23601a877c80a3)) (q (w 0x27e2f482c10be1 0x294a055c6f50c0d 0xa2a05ec585118e 0xcdc3a240cd84f2) (w 0x166c47e8ab90676 0x1e74094810d84f2 0x334088c77d006a 0x80c41487bf109e)))) (q (q (q (w 0x1e44f687ff0396 0x80c55c41538fce 0x227c4f1415584f2 0x26f2100c85107ca) (w 0x21544a7810d0246 0x213c40a88590402 0x9e410188290f7e 0x55417382e50396)) (q (w 0x3343be80350f3a 0x27b403787ff0396 0x21441c807f00f2 0x3360a9884b0fce) (w 0x2a1a086c29b05b1 0x49434741538892 0x20a43df89cb02d2 0xcec30887ff0406))) (q (q (w 0x1df430f80350f3a 0xba417382e50cbe 0x9e416e825f12ce 0x14cc10187bf109e) (w 0x3343f387ff0396 0x6b417282dc806b 0x213c4b3827f0676 0x22ec34082030f7e)) (q (w 0x494309827b04be 0x2c1c05888290f7e 0x72c12f865f0c3e 0x9ec06689cb01d6) (w 0x14cc3f380350eba 0x1452092c7ff0406 0x10ac21e884d0326 0x1e7416e89670086)))))))) (q (q (q (q (q (q (q (w 0x213c4e58bcf024a 0x14cc10188290f7e 0x97c32f861f0c56 0x72c01a875d04f6) (w 0xd606687e70ffe 0x2ae43ce82e90119 0x9e43ff8203102a 0xf6455340438fce)) (q (w 0x2364718425084e 0x213c55c82e90221 0x1ffc10188290f7e 0xc8a066c7e704f2) (w 0x334425808d11da 0x1bc04280791072 0x1f9c42887ff0406 0x10c42c803510a6))) (q (q (w 0x10e04d8648806b 0x20a43df884f006a 0xd63f382790406 0x10a046c43d0a21) (w 0x213c13c803513da 0x1f9c10188290f7e 0x10e30e8932806b 0x2ae2066c44713e5)) (q (w 0x5543f3411184f2 0x1ca201ac03505c6 0x6e41814125886a 0x8061418c7682ab) (w 0xd602083510069 0x132a020c6ad11d5 0x28d42ff4205879a 0x5410689ba843b)))) (q (q (q (w 0x23f40b4831d008e 0x237c48e88eb0c3e 0x128c25386988517 0x10cc21786988583) (w 0xb7619788a8858b 0x1d0210ec3310439 0x44c01e43038b7e 0x109c0fc80a10042)) (q (w 0x14542f883c50a9a 0x1d22010c561072a 0x2ac2ba403d82ea 0x2ae0ba87a88143) (w 0x44e27e8c290925 0x1e5a0fcc2eb1045 0x23ba18ec79f14e6 0x1322191c8170936))) (q (q (w 0x25a4191831d0252 0xc8e32488df0d16 0x192219bc1750f55 0x81c486433b94ba) (w 0x101e14c88f0878b 0x5a227cc91f1899 0xb94173832d063e 0x2ae445488e501d6)) (q (w 0x184218fc6490f9a 0x58c347831b0656 0x1a34168867c8c57 0x1884148862b11fa) (w 0x1ec04082918c92 0xd9418f832d05ce 0xc7e463868106c6 0x7bc169830f06c1))))) (q (q (q (q (w 0xf945ce462b83d2 0x6460c88b628c73 0x56a32fc3e5113d 0x21420d46e9827a) (w 0xc1e18384e48e8b 0x139607789490649 0x20e23aecae10e85 0x20ec422884307ae)) (q (w 0x60c0bd87808efb 0x1f9e4c5886c8f7f 0x2a8a3fac27913ed 0x91411747ff870e) (w 0x16cc49f40a7814e 0x91623e85ec845f 0x21aa23ec3e30af9 0xefc50348158306))) (q (q (w 0x5bc05188f89073 0x263454a872a8147 0x8a6114857a9097 0x213643783cd1531) (w 0x19da429c6ef11e5 0x10dc20c467796fe 0x215e50e87fc90ab 0x17a1d9c3b3047d)) (q (w 0xfec213405f8006 0x22443f543fb8852 0x13e627c88c48fd7 0x78e0f18c7514d9) (w 0xd8242cc091084d 0x278a448c6350d02 0x12a4287489986ea 0x23be48c896c9177)))) (q (q (q (w 0x82487c4e30cd1 0xdec44c4021888a 0x15b65bf856c86f7 0x1bea44cca3f18fd) (w 0x674589437586ea 0x1bc60ba86f08df7 0x44a477c00311dd 0x201c42b4113890e)) (q (w 0x4065bf810090af 0x20f9c23703e5 0x3f426749198bb2 0x232e2ec88ca899f) (w 0x252609d80450649 0x236e44f88db0849 0x1d7643687e70eb9 0x156602b805b0ab1))) (q (q (w 0x2002263c455098d 0x208a4a9c77f01be 0x204a4b6c77705f2 0x8124c5c83b026a) (w 0x302c0b44205826a 0x57c20b493b9276 0x21c445287349377 0x7e60fc87f88e6b)) (q (w 0x213642d884d1079 0x2cba4e5c61f02d1 0xcfc41249ed85d6 0x20224bac9750f2e) (w 0x3bc46249f381de 0x1fdc11e861093ef 0xd8c1b081ef0bfe 0x12c11986fa8fef)))))) (q (q (q (q (q (w 0x53a503c31b0632 0x16fc05e414f8762 0x285e30e89fa817b 0x32a374c0cf0dd1) (w 0xc1424f849d0a86 0x2ca41ce40cb81fa 0x202c4eb888a8a87 0x28fe4da866a93af)) (q (w 0x1c12529c3cd082d 0xafc08b4705870e 0x1e9449942bf823a 0x20744994a5d89da) (w 0x2a1e5df8c0a94db 0x17ca54ac32f0f35 0x5fc3aa4aa38422 0x2b860bf875e954f))) (q (q (w 0x1e9a57ccc2f1001 0x2b3257fc7ab117e 0x9e42d54b07886e 0x2ca617c876c9627) (w 0xb9c52689b70c21 0x3a414b49b785ca 0xfcc1fb856e852f 0x7d40f5853a87e7)) (q (w 0x208428c881e966b 0x2cfe5ae880a9673 0x239a5a3c4a911a1 0x195c10d4b578422) (w 0x2d6e04a80ba96b3 0x132a5aec3e9151d 0x2da622d8b63826a 0xf4a5b6cac90b59)))) (q (q (q (w 0x149c1fa82411552 0x2dce03a809a9553 0x2dca514c0791451 0x13fc053427784ee) (w 0x222419f87a6814f 0x21745d0884e89ff 0x2ae2427c5290a46 0x5ec3c54b73912a)) (q (w 0x2db40c188a496ef 0x9dc3244b7b84f2 0xb8400283a496fb 0xe961a7830501f2) (w 0x22bc2f6848506f9 0xfec5bf811b8236 0xd4c18280f903c6 0xbc0ec81df004e))) (q (q (w 0x21ca1d2c3a50046 0x2ea242c81902e2 0x3842494b858222 0x23c249c42706fe) (w 0x23440c5842b0eae 0x4ac3bb88191906 0x23ac48986c1074a 0xb44513418b869e)) (q (w 0xbd42cd832d0c22 0x21a43e3878114f2 0x26a5c4c011105a 0x1de434c88fd1452) (w 0x12ac50187830ede 0x231c32484a3094e 0x1de43f782c09453 0x28a450187830ede))))) (q (q (q (q (w 0xd5c45388c70956 0x2ec1a7812b0022 0x2e242cd83a506a6 0xe94095818b170a) (w 0xd4c05d88eb0c3e 0x62e1a786490d16 0xd4c05d82e311d1 0x124a255c6490d16)) (q (w 0x23445a0842b0d82 0x320c5e6816b00de 0xd3c09587771032 0x15445b64493874a) (w 0x9e45108a298856 0xe844e980950176 0x2e163ea851b0fb2 0x1f540018c6f0fc9))) (q (q (w 0x2e2e13c8b6c9713 0x154421583530176 0x3645984b9b8fb2 0x2e762ec81670dfe) (w 0x2e745df84f118d5 0xfdc44986f90d4a 0x124c55b85a9065a 0x187c34587010e1e)) (q (w 0x237c55c84ab055e 0x166c4758649118e 0x145c296856104f2 0x2e2c3ea851b0ad6) (w 0xe943df83530176 0x2e145c4834f03be 0x662249c7d90aa2 0x14542758481154a)))) (q (q (q (w 0x124c2ed89a106fa 0x1584296851b1736 0x6661d087d90faa 0x8c0f183fb0235) (w 0xb8401381d9005e 0x266407c819906a6 0xc142f68995060a 0x6544d94027800a)) (q (w 0x187c5438997005f 0x289a08dc8eb11fa 0xc720ecc78d18d6 0xcbc52d83c709da) (w 0x5c40ec859b045e 0x664475861f0d9a 0x2ec013812b16fe 0x2f3408d419986a6))) (q (q (w 0x2ec0138b7f0332 0x2c94280411b86a6 0x9c5bf811b02de 0x266450b40279256) (w 0xd7c1b182e30a02 0x46c26b89748237 0xe741b1411b89b2 0x66626b84d912ea)) (q (w 0x46a0ecc2790175 0x9c1a981d9157a 0x1a2c0cc411b869e 0x9c1a981d90c92) (w 0x62a013c11b069e 0x1efa08dc0271256 0x9e013811b074a 0x27ba08dc2fd1861))))))) (q (q (q (q (q (q (w 0x1e92061c0c50186 0x14544dc818b82ea 0x3f4334839d02de 0x2ed433441998a02) (w 0x7661ce86690892 0x8720f1c9bb0991 0x8be48488cf0b46 0xce404d82e71595)) (q (w 0x166c3248ab9067a 0x23ec46842fd84f2 0x1bc27243a584f2 0x17242fc43fb86fe) (w 0x1a041af8a910d32 0x16a42ad88c70e66 0x2afa1afc8c70e02 0xbdc60d449392ea))) (q (q (w 0x167c18144ab85e6 0x139646386d1117a 0x157423c82ab0fc1 0x163c2df85e3175a) (w 0x1c442c686970956 0x1d0c39b83030e66 0x1e643c787a3118e 0x1c942aec5bf130a)) (q (w 0x1eac25884b7118e 0x13943f6459f8f42 0x16fc3d0859f118e 0x135457744e58f56) (w 0x116422b879f0f3a 0x1b840df893508aa 0x163c23c861708e2 0x1e9439b8303055e)))) (q (q (q (w 0x26143cc878f0f46 0x17942f081f50b7e 0x1c9222bc5bf117e 0x139457f8457118e) (w 0x16b222bc7ab0b7e 0x156c1d885e306ae 0x6fc2a98b0889ab 0x2b5c3cd86110d22)) (q (w 0x285c215893f0e9a 0x1e8c3d2851509e6 0x8a43c944f38f1e 0x65c3a6827712ea) (w 0xaac28b84f302de 0x11cc3b6864b126a 0x13542ae8471096a 0x1c0439285830b1e))) (q (q (w 0x231c32487370606 0x1e8c4c287a908ae 0x16fc2fa87990f1e 0x15ea22bc4e50f56) (w 0xa0c3b3424b8496 0x13560b88926896b 0x24d2028c0510931 0xf2436f85c5037e)) (q (w 0x13961e783cd0c26 0x20f2279c6cd0989 0x14422adc86f147e 0x161410e455d8dae) (w 0x1726411888b0b3f 0x16842d18c090da9 0x178631c8c628b47 0x181c3e686f506dd))))) (q (q (q (q (w 0x9cc17a8ab886df 0x23f405a84ca8bf3 0x1a4647586cd025e 0x2a2a352c6351325) (w 0xfdc2c946d5878e 0x23f418882d48b27 0x1b5e324866f01be 0x12523c9c435119d)) (q (w 0x12ca22ec45d01ce 0x2542144495943e 0x1a3204ac3e5073e 0x12ce47e8abf0622) (w 0x253a0b6c13502d9 0x181c46b8b8d0b42 0x1e964a481668f3b 0x59220ac0410829))) (q (q (w 0xd5c3a347d5865e 0x49c3b647478652 0x166c18547d9805e 0xcbc276876c8fc3) (w 0x1d2c3ec81648fdb 0xd8c3f082830eea 0x231c34087850fda 0x1fb627685008fb3)) (q (w 0x5fc48447d98fb2 0x1f843ba48fb8506 0x1db4280812702ca 0xcc447d874b005e) (w 0x1f663c287d90f1a 0x25262f1835d0b59 0x1dca3ecc7d90eed 0x1ce428083510b36)))) (q (q (q (w 0x4024c9c7d90f0a 0x115424c856d0776 0x264c39b87130f16 0x2baa4c9c78d0efe) (w 0x2afc3c580d905c6 0x27ec280873711fa 0x1e343c2899309b2 0x1dd417e8af49327)) (q (w 0xd3c3c187790ede 0x1db428081230f1a 0xbf64c987d909b2 0xeec39b8a150f15) (w 0x1db427584e715ba 0x1e1417e877f0252 0xe0217ec9930f1a 0x7140e681ad14d2))) (q (q (w 0x1dcc13c808504be 0x1924366866106a2 0xf2c3c3877b11d6 0x13ac3bf83a90e72) (w 0xcf419c876d09b2 0x1dbc3c682fd067e 0x1f643c287830ef2 0x543668380839b)) (q (w 0x1dec46188eb11fa 0x1fb43c1876f0796 0x4a43c289330752 0x13b43b684d70efe) (w 0x93c4fc41cd839a 0x145c623424f80ee 0x2b6217ec7430e22 0x1dc3fe43818532)))))) (q (q (q (q (q (w 0x37c0e643bb8eaa 0x1dce1bf89de8e73 0xc6a3c2c519173d 0xd2199c333052a) (w 0x2140b6478b81de 0x1ce639c8bc482db 0x10523ecc0771665 0x19541c586930f5e)) (q (w 0xf3405082171692 0x23aa10bc7430dce 0xf3420d438b9396 0x78e1e681e2882b) (w 0x1d9220dc0850715 0x5ec3a5465582fe 0x16fc49a469382fe 0xc6a3f6c45b0f5f))) (q (q (w 0x1d02461c1350662 0xf3c26549938b1a 0x4bc22e43cf8266 0x2656532881e88bb) (w 0x281a4cbcab3082d 0x26e60f7829905ca 0xcea4ddc0891491 0xcee203829904b2)) (q (w 0xd8a44ac895152d 0x184419683170466 0x1a2c17382e50596 0x32c2f843178c42) (w 0x281e18284cf1397 0x2afa50fcc5d10e5 0xa140054a2785d2 0xac455c4285850e)))) (q (q (q (w 0x181c28c8c06850f 0x216c2548864947f 0x208446c881e9493 0x2a2e2a98b8c94b7) (w 0xece2d583b30b51 0x208440f8a710ff1 0x273e21d89ce9523 0x204a38ec71d0dfd)) (q (w 0x1a3254bc8191356 0xa645274ab38532 0x2b2e35f8742957b 0x1245304ad7933a) (w 0x2bae0ba879495b3 0x2a9c38688071752 0x11340c487548e1b 0x5bc403851509d6))) (q (q (w 0x626386877515d6 0x1dd40c4818d1005 0x201c01741898e1a 0x203c1988abe831b) (w 0x1a1a226c7f90312 0x62446386810506 0xd2343c18d0eaa 0x1f6421b8419043e)) (q (w 0x139c59288570776 0x201c0c6875509b2 0x87e40488eb0d5a 0x23ec3ef83510ff1) (w 0x87c0ca875516fa 0x1fec3d98805101e 0xa7a10fc4ed0312 0x6fc2da85bb055a))))) (q (q (q (q (w 0x742618a690dbe 0x294c20b80b10266 0x27e4541885510a6 0x1fec3d987550776) (w 0x1ab430f87fd0312 0x10dc3a1871111d6 0x20040c687fd0eaa 0x7626c821f0a66)) (q (w 0x2ae2058c8071642 0x84343418d85c6 0x201c28a84eb0326 0x7600e80b1043e) (w 0x2062058c2c90b6d 0x25420c3c797030e 0xcbc55f421f80ea 0x2b0a343c79b1026))) (q (q (w 0x1a141b047758c7a 0xb4a342c2eb0bc6 0x20023ecc2d517f6 0x28aa3efc7f910a6) (w 0x19bc32448558676 0x140427687be90af 0x2a0e194895e94a7 0x294c30e817514b9)) (q (w 0x9d412f4aa7873a 0x58434786110386 0x2a9e553866884eb 0xf22487c4d7121d) (w 0x1c443a14aeb894e 0x216c2dc880295df 0x2bfe19687068b73 0xd82590cb510b75)))) (q (q (q (w 0x116c3254b3385d6 0x28d651a89f096a3 0x220a5c2c585147d 0xddc198832f14ba) (w 0x220e11b821a86ef 0x2976297852b0af5 0x297443d82110615 0x4d41bb85f3040e)) (q (w 0x29761a7885f103a 0x310a333c6671409 0x186c5e982e30bde 0x6dc29685310e86) (w 0x1f0440381bb037a 0x6ec0de81b715f6 0x14b42a481c114ba 0x58c33547c18a56))) (q (q (w 0x237c30d896905ae 0x201c42f887b0e86 0xddc09a89469713 0x14bc2958229103a) (w 0x310c5c4822990be 0x6dc3e0884116fe 0x70440381bb037a 0x14b452e865d0a92)) (q (w 0x310c372452f8a56 0x6ec0de81b716fe 0x266462146e5900e 0x6ec0db81bd05c6) (w 0x14bc20a88408f83 0x105642f887714f6 0x105443d82290cb9 0x1b9c355897f10ee))))))))) (q (q (q (q (q (q (q (q (w 0x1b941bf87430c0e 0x1f0442b8bd310a2 0x29744038b7f10fe 0x2eb42a488768453) (w 0x1f04296852b174a 0x7040dd81bd036e 0x21fc3a188b70452 0x2afa114ca5d16fe)) (q (w 0x257c2768329154e 0x8a61148a5d0f82 0x105640e8377157d 0x14be4a0827915e9) (w 0x14bc16387c10829 0x201a20acb7f10fe 0x201a297c415069e 0x105620a865d86a6))) (q (q (w 0xddc20a859b0175 0x4721bbc52f103a 0xdda20ac03301f2 0x62e11484d90316) (w 0x279a114c91506c9 0x2054454437785c6 0x12a4289452f8316 0x62c40a46ab85d6)) (q (w 0x1f064e788ce8dcb 0x2afc258832b1282 0x20bc3e585210a26 0x310c43f818b10d6) (w 0x6ec16381b7037a 0x2074372865d16fe 0x9e4541852e8a43 0xc2a290c5210176)))) (q (q (q (w 0x14843ee852f82e2 0x6f40db81bb103a 0xdda32ec18b102a 0x201c3728b2f1666) (w 0x14843ee83310cba 0x6ec40e88c70d02 0xdde1a881bd036e 0x310c290c92b1231)) (q (w 0x21042f78afb10fe 0x14b4298852b1402 0x444171818b10d6 0x1b940dd81bd036e) (w 0xddc05d88c70da2 0x14ae21e8acc86ef 0x6dc0de8b7f1731 0x229c1bb818b0376))) (q (q (w 0x62c40a818b10d6 0x6de13d821e8317 0x24a2021c18b0085 0x23e404581bb8306) (w 0x87e2158b8a837b 0x9ee04588e30845 0x22c3b8817b0f99 0x31406c842900de)) (q (w 0x23e21bbc0fd1256 0x1f340c5816f143a 0x11ec037837701b2 0x14b61a9809686ef) (w 0x10a2298c0750f99 0x4d4365437786ee 0x95417883648cbb 0x28403f8681137a))))) (q (q (q (q (w 0x1f3446385f90d22 0xfa43af87670a32 0x1d2c007876507ce 0x14c41e387630eb2) (w 0xef416f884a87d3 0x3f41bb869307d2 0xb7e06c80c51256 0xc2a1dec65d1155)) (q (w 0x16c29642df85be 0xb7e1bb892b05be 0x22c213847b11c5 0x1f321f4c18b05be) (w 0x1f1423288e31806 0x5ec1a787b9077a 0xf1c16f83e90ee2 0x36449580fd06ee))) (q (q (w 0xb7e0c580c508aa 0x1a4a1bbc2e30221 0x62c3df8501005e 0x9ee0c5827a87d3) (w 0xb7c296c0c51601 0x197656988ea85bf 0xb7e16f84970a59 0x1d543b28a710ecd)) (q (w 0x1b2e3b0888e8a5b 0x1b96135826d1151 0x9401684cd0851 0x11bc16f80c5020e) (w 0x125c35d402d818a 0x5aa237c02d020f 0x1fac28886db11ca 0x6cc4cf84e302e6)))) (q (q (q (w 0x15f451981c103c2 0x1642ac851d0176 0x1bc1f2863916ba 0x62c510842b13a6) (w 0x6940d4858082e7 0x288401288e302e6 0x11bc23289d307ca 0x125c16f80c501b2)) (q (w 0x5aa0b9c18b005a 0x1bc01289290306 0x3a0f0c0c501b2 0x11be3da867f036e) (w 0x23ac30f81e10851 0x1da2266c02d092e 0x2a2c2a889351622 0x6dc3b3852d0a32))) (q (q (w 0x14b60e587430dce 0x192433781cb127a 0x21b40c085308ab3 0x28943e641818eca) (w 0x6042ac81890a63 0x9ec54780bb135e 0x115406c84cd0006 0x146c232849705be)) (q (w 0x14c2266c173005a 0x60407d855902f2 0x115406c80bb08de 0x2dc14f4181818a) (w 0x16ec18a8045055a 0x443e688fd126a 0x1ed40c4880b167e 0x1d0c38887b30ff6)))))) (q (q (q (q (q (w 0x204218ac8df0de6 0x15bc11b8b4906a2 0x21ba237c2510aea 0xa642378767011a) (w 0x231c36885bb0536 0x237c37987430e22 0x208417184b288df 0x12ec44583510be2)) (q (w 0xbbc33a44bb8f12 0x14643c383511672 0x11bc3f387290976 0x5e43e688fd008a) (w 0x1b4406c801101f6 0x2634324866f118e 0xa3413542ef8a36 0xbbc0d281af0362))) (q (q (w 0x109c21583bf062a 0x23ac30f81e10302 0x125c062845501b2 0x11941ec837d078e) (w 0x13341f38751131a 0xb416f81730a36 0x78421341738316 0x5cc47188eb0c3e)) (q (w 0x13341f38465092e 0x20920b9c18b005a 0x2d920c0c867077a 0x1ee428c87430532) (w 0x41a0d7c6dd0cfe 0x2282083c02d02e6 0x12bc1be417398e2 0x22c13d83dd00aa)))) (q (q (q (w 0x1f3202ac18b11c6 0x94048800f02fe 0x78606280d900de 0x180413dc483084d) (w 0x41c016849703c2 0x62c13d41e18316 0x11041f7842884f7 0x25a13dc27b084e)) (q (w 0x9ec012810302a6 0x125c16f80c503c2 0x2832081c107005a 0x40c01684971442) (w 0x107c2c041e1818a 0x940d281a903c2 0x1d4a012c103018a 0x109c21480c5888a))) (q (q (w 0xb424b8025020e 0x154410f40258316 0x62c23d893e8207 0x41c012849711de) (w 0x31421341e1805a 0x940f08093151e 0x62c0168497020e 0x1922016c499004b)) (q (w 0x62c01740c58cc2 0x179c2df86ca805f 0x138423641078bc6 0x62c1be41e186f2) (w 0x9ee0c5892e843f 0x278a146c18b1265 0x62c00642df8316 0x2e0c5800a801b))))) (q (q (q (q (w 0x2c2a003c18b000d 0x62c27842ef8316 0xdf60c589a6862b 0x112a0d3c18b034d) (w 0x62c49643bd8316 0xfbe0c58b2487bb 0x2ee220fc18b1751 0x62c4aa44418316)) (q (w 0x112e0c589fa888b 0x2a7a237c18b09d5 0x62c47144838316 0x12be0c58638892f) (w 0x236a0d1c18b0345 0x62c4d944bb8316 0x13ae0c58b8e899b 0x285a278c18b0bc1))) (q (q (w 0x62c14245318316 0x62e0c58986850b 0x23122acc63d14f9 0x5d4077803d1146) (w 0x18e64cb84188bc3 0x18c233fc2cd1571 0x282318c82901de 0xdb41b480bb0422)) (q (w 0x9433646bb9022 0x1ca641486dd9502 0xcc459789b9156d 0xdac1b689e08e97) (w 0x10602087448ea3 0x1d161b5836916c5 0x1023a8caef0ea1 0x1972020c36906ce)))) (q (q (q (w 0x104413436981de 0x1d463a888108ea7 0x19ea3b0c8d70c0d 0x1de23b8c36d06ce) (w 0x5ec3ac882d0086 0x1eba3e5c17f0306 0x20c23d7c36b06da 0x209c31887710dba)) (q (w 0x1d0c02086bf0dce 0x8d43f446318fc6 0x1d441a886308ee3 0xdb457e88de8c63) (w 0xd3c408475186d6 0x18c43fd8abf065e 0x15a619785688fbb 0x20cc41384f11055))) (q (q (w 0x204435d80410e8a 0x25a41a9834f0fc6 0x18c43fd851d11be 0x1d164da87448fd3) (w 0x274c2a2837705c1 0x1fec416818300de 0xc4425c43778c62 0xa3c345837702d2)) (q (w 0x2d043a886490c3e 0x20b431887fb0306 0x23f21bbc7451056 0x36401289ef0242) (w 0x20ac416818306ee 0x1d1441584f10e8a 0xd3c3a9881104a2 0x19721bbc6310ff6))))))) (q (q (q (q (q (q (w 0x1aea3a2c36b06ce 0x20cc31887fb069e 0x1fea1bbc25106ee 0xddc3f1863106a6) (w 0x1e64017875886ef 0x142e1bb87dd0a16 0x42c41a8aa50ef1 0x16f4247850b0bba)) (q (w 0x1d1447589350d82 0x1fec1b5836d06ce 0x10441387290c62 0x17a408185148083) (w 0x1f2c41b87af106a 0xdac1b689350b7a 0x1f8c1bb804102de 0x18c43fd83530fd2))) (q (q (w 0xe541ed821e8083 0x1ec09981688207 0x192c563868c8217 0xdae448816686cf) (w 0xdb6141817f1571 0x14e42dd837f0709 0xf6e45a816886ef 0x1a4a247c0851779)) (q (w 0x342285c501005e 0x8a404640d188ce 0xd6c3e0418f831e 0xbc3b542298082) (w 0x18c6620811088cf 0x66c33f88050135 0x19242af808504be 0x1aee02086071272)))) (q (q (q (w 0x1822318c63104f2 0x1f6020808300fa 0x1040b58baf02cd 0xaac15a8b508107) (w 0x4bc00c8ac08557 0x23f432e84a7008a 0x10422d8ad70f9a 0x12941e484c4894f)) (q (w 0x1f3a1e4c45b095a 0x1ca60cd81a11872 0x59a3a2c0411525 0x272a3a8c2d5129a) (w 0x73c3094753860a 0x3bc53e82d90812 0xfec51047598082 0x31447b43fb89d6))) (q (q (w 0x26fc137894e818b 0x9be02086071272 0x15a23bcc55f0615 0x18de5f78637123a) (w 0x18e647586ad0c71 0xc2a3ccc19307dd 0x2df405d47af92ee 0x12723e0c3530082)) (q (w 0x1044de47cb81ee 0x1c6e020871a8fbb 0x184a307c0410c1d 0x10430a46138082) (w 0x1a5e02086968c2b 0x1a623f1c04112b9 0x10432346998082 0x182602086088c8f))))) (q (q (q (q (w 0x11e2306c0410c19 0x10453444798082 0x1fae02087ee8fd3 0x2f523f7c04113b5) (w 0x10448d47fb8082 0x1a3e020868e900f 0x4ea168c04105a1 0x10409b413b8082)) (q (w 0x20460208c34826f 0x172a04dc0410135 0x10430145cb8082 0xa2e020828a8c07) (w 0xc7a148c0410521 0x104358431f8082 0x12fe02084be8d63 0xb12160c0410581))) (q (q (w 0x10431342c58082 0x205602089ce8c4f 0x2df20a7c041029d 0x104255481d8082) (w 0x9de02082768957 0x13921afc04106bd 0x1042d144e58082 0xa7e020829e8b47)) (q (w 0x85a3d2c0410f49 0x10424a42178082 0x1060208274892b 0x97213ac143161d) (w 0x5a4413c3630626 0x192430f868b0cc2 0x25d43f0482991d6 0x49c2f947e183b2)))) (q (q (q (w 0x20b61f3837c9057 0x1082417cad505dd 0xbbc1c98831920a 0x2c3c1f3882f004a) (w 0x1f840a183e70012 0x111441847e1869e 0x13441bd802505be 0x1f841f38009161e)) (q (w 0x111656a82de804b 0x227c16f40c98192 0xf9c0128057105f 0xf9c41740258fc2) (w 0xa2a417c0930fc3 0xa744058189100a 0x23240b2819f052a 0x7040f28a5b03ce))) (q (q (w 0x12bc372837f0006 0x25d40908a8f0a3a 0x1740ec8351105e 0x24c1f3872b004a) (w 0xa0c60e419f8286 0x1a2c0f2c8a906c2 0x67c1be43518c92 0x112a0cfc09307ce)) (q (w 0xd861f38093113e 0x1742b68a9b0dc9 0x2a3c0a4814312ea 0x7641f38093004a) (w 0x24c44f82df0286 0x27041b546e587ce 0x252c4ac86cb146a 0x28d44074831806a)))))) (q (q (q (q (q (w 0xd441880ef1016 0xd84372882f12ea 0x67c1f38a8f06fe 0x7640a48121004a) (w 0xb7c2ce419f8286 0x1514201826b17ba 0x227c0cf84af0afa 0xf9c0498425151e)) (q (w 0xf9c049837d00ba 0x200c04687548127 0x21b4171852c833f 0x67c05d808d16e6) (w 0x222a1b0c8eb1226 0x2234405882113da 0x2400181bc8807 0x13641ce41bd905a))) (q (q (w 0x6f6416808b037a 0xf9c268800908d5 0xf9c22583dd13fa 0xd84369889488d7) (w 0x1bc05d86490cc2 0x11ac0de882d0116 0x94049851d095e 0xf9c26884550dba)) (q (w 0xc9421586a48117 0x22c58741bd87f6 0x12ba045c3e70012 0x161c1e943618a3a) (w 0x18545b580a10d52 0x2cfc4058bc70ff2 0x1bcc07780e70f66 0x32440743fb91be)))) (q (q (q (w 0x18840a18121021e 0x9404581490c92 0x32604980bb06c2 0x18542aa86a111b1) (w 0x207c3db8a910396 0x1f543d4410f957a 0x324072810f1042 0x5a400a83fb006a)) (q (w 0x1d0c47e861f0dce 0xfc260840b11d6 0x24c05d81430242 0x94045814906c2) (w 0x17e02f808a8193 0x1fc0e5810d021d 0x2154515881f1042 0x1d0c37386490cde))) (q (q (w 0x9c4199804087f7 0x1f4c43c88210f52 0x3ac0b0810f1576 0x17c24383fb01ca) (w 0x1d0c33086210dce 0xd8406481890c92 0x2ec012803f0816 0x5240a181210126)) (q (w 0x112440c40418116 0x1d43cb875702ee 0x5240908a2b0676 0x24c05d8143084a) (w 0x1cac01a818901de 0x22c02b83e70082 0x15c3f0405f804a 0xcd42f940c98116))))) (q (q (q (q (w 0x2f1c3ca87f9101e 0x3bc47e410f8176 0x48404980c9021e 0xd402f81490286) (w 0x15c1f380410e56 0x13e2064c0250116 0x1e8440c88730532 0x3bc16f84d309f6)) (q (w 0x227c0a481430242 0xd402f84250856 0x15f425d80250e56 0x15c1f380c900ba) (w 0xe2a087c0410116 0x20320a4c449144a 0x5244018b470bd2 0x150425d8481021e))) (q (q (w 0x17c06484af0afa 0x10a421280350856 0x17402b80410e56 0x94049808b0242) (w 0x5fc3b5402587ce 0x5bc26686b48083 0x1d845c640418082 0xbac0f885e480af)) (q (w 0x1c0429a85a880bb 0xc6a02fc8c7129e 0x23f2045c3190096 0x412049c8c90596) (w 0x4aa064c28501a6 0x1bea082c0d90cda 0x214c196810f808e 0xb9c14c88c9080e)))) (q (q (q (w 0x1c4347414985ca 0x5de304861082c3 0x4620f8c309023d 0xd6418c4271860a) (w 0x192430d86210cea 0x28fa142c2990e86 0x130c32e43098f3a 0xabc1da823e8637)) (q (w 0x1b441b18365024a 0x37c3a841258d02 0x59e31a8166847f 0x2cca199c0470c4d) (w 0x53a19ac9651216 0x233c30c88a90c66 0x189a0a7cb41114e 0x904092433b8092))) (q (q (w 0x18b21b0c5ad0b56 0x12c43f1438b8c1a 0x187c085868f114e 0xcc15f43b591d6) (w 0x4fc4f742bf81f6 0x7343c043e788d2 0x11ae40381ac87f7 0x1a72257c5bd0bf5)) (q (w 0x2c1423744bb8c1a 0x115e22b87ac89a7 0x1272296c68f1455 0x14b206bc0d707d6) (w 0x70c0e4861105a2 0x97412f820f0412 0xda107c6490cc2 0x31440c403781f6)))))))) (q (q (q (q (q (q (q (w 0xe6c48840c590de 0x1ac034821f000e 0xcc01480a4800f 0x145447c402982de) (w 0xa60b780290737 0xa41f5c5150f7d 0x5bc1f5402982de 0x11bc0ab803687d7)) (q (w 0x45c06a8006806f 0x23e401982bf023a 0xa41f580fb006e 0x1454334400782de) (w 0x21b2003c16f000e 0x60c40c40298306 0x23e4237839c806f 0x1402003c0070782))) (q (q (w 0xafe3df8157805e 0x1b2003c0070066 0x35426c846f08da 0x142c07d8117000a) (w 0x3ec06b800702de 0x1c002816f0a16 0x29640f0821e80db 0x45c06a80050c46)) (q (w 0x1efc003816f01f6 0x2ea003c06d0cd2 0x26ec159835d041e 0x57410385fd1566) (w 0x2324486873302be 0x21a41988299118e 0x23e401b86690f8e 0x16b41bf89e480db)))) (q (q (q (w 0x2b4037826d0832 0x2a7401440d7814a 0x1924330895104be 0x1bc1e2806281f7) (w 0x19a4032827901f6 0xca4064406391f2 0x26ec10380530632 0xefc1dc80630176)) (q (w 0x1ab4310843501ae 0x231c47586490e02 0xdc0b7829900da 0x19a400381bb00ca) (w 0x5f447c87bf0076 0x406280ba80c7 0x1bc044826d0afa 0x29405682430492))) (q (q (w 0x24140058399060a 0x46c180849f023a 0x5bc031818901fa 0x1efc177803b00ca) (w 0x6ec0a1802511f2 0xbba031c669000e 0x18c07b80cf0322 0x18e47c86690f7e)) (q (w 0x138c036c18310e5 0x18e33480630113 0x25ea044c0890cd1 0x87c01d80a50772) (w 0x19402d83e109ba 0x23e433487bf02de 0xbbc01d868280b7 0x1c0b7805b0376))))) (q (q (q (q (w 0x18c47c86690f7e 0xe72031c4d900b7 0x18c056c5010a62 0x125c212405b80b6) (w 0x3260b2818880c7 0x59206bc3310e6d 0x5d43cb40fb977e 0x6640c480fb0287)) (q (w 0x55c021802f12ea 0x1724447415780b6 0x5941ac8ab28333 0xe7402d84d283c3) (w 0x62c341415782ae 0xee4200844e8317 0x11ec24c415782ae 0x55c02d8adc841f))) (q (q (w 0x87a0abc157041e 0x16f42a5420f8802 0x1c3407e82708487 0x16cc036833102ca) (w 0x4d433480d502de 0x25fa124c7bf0dba 0x1b1c0e084bd075a 0xab410381ed04d6)) (q (w 0xd7446485f311ba 0x2524048826d06b6 0x2dec45280bb0b5a 0x1c9437382490e12) (w 0x4d446387430e02 0xa40c187c710d2 0x42424b84710dba 0x1efc47c80370a8e)))) (q (q (q (w 0x55c215805b090e 0x1a4c3cc839c8493 0x55e0ab82490892 0x2ed2124c16f0735) (w 0x24405d427182ae 0x2a24035821e86b7 0x18413181bb0152 0x244334800702de)) (q (w 0x146423f40618492 0x9b42d485830af6 0x70428b806104d6 0xdfc2a9897f14ca) (w 0x231c3808091084e 0x55c12487430dce 0x18613880290e12 0x3f424e84550785))) (q (q (w 0x16c2a3803706aa 0x9c447586cd00c2 0x28b434181ba80c3 0x9c433480610076) (w 0x55c124800702de 0x1860ab8249057e 0x1c8a054c5bf0e61 0x15ec1f181bb17c2)) (q (w 0x2a42c1857907da 0x5bc2a98bad05c6 0x19a428e83e9000e 0xa402d88c70e4a) (w 0x9c438485bf00c2 0x622054c27100da 0xa64124c0bb06a6 0x14643c285b70422)))))) (q (q (q (q (q (w 0x237c38786f308fe 0x1b405487090b7e 0x151c030817d0052 0x2a6138803700b6) (w 0x170c2e086170d31 0x62414c81c70b6e 0x29941bf838315ce 0x226c28c85870b12)) (q (w 0x149c3a186e70aa6 0xf8c0c581ba857f 0x1c0b7857907da 0x15ba0c5c8f90cd2) (w 0xafe28c83cd057e 0x11dc25e86470d85 0x10bc21989830bc6 0x2d7c2d3886906ba))) (q (q (w 0x11fc0c58583148e 0x4242438553057e 0x1c0438485470a3a 0x1c3c37988c70e4a) (w 0x2a40be802911be 0x1841f48271006e 0xc54080406180b6 0x5bc28a86690796)) (q (w 0xb8c55981888153 0x18bc2f880d901fa 0xec56e8683030a 0x1c054872706ea) (w 0x14543df88f90cd2 0x5bc28a803702de 0x18602d815700c2 0x2a62b680cb0191)))) (q (q (q (w 0x2a4064c7370e11 0xdc1988547026a 0x16c56f831500da 0xfa4138866900c2) (w 0x34c1a1815a80b7 0x2a6151832680c3 0x50411180cb869e 0x1a41a386e90376)) (q (w 0x16c003816f0372 0x1a647c86690f7e 0x5bc02d80610195 0x34e07e83008197) (w 0xe40b781f10191 0x1b40ac88f90f7e 0x2406583290692 0x19a40a080610016))) (q (q (w 0x1a40b7805b0f7e 0xa42718ade8013 0x253c3e881cb00da 0x1efc0b780d30312) (w 0x83c21588f90cd2 0x9b40ff811f01aa 0x14c05d847f014a 0x81c113822b00b2)) (q (w 0x18400580390012 0x1efc02d816f0282 0x2603488f90cd2 0x1840068039022d) (w 0x6ec09e80f7019e 0x16c003816f0012 0x1a447c86690f7e 0x3415080d08013))))) (q (q (q (q (w 0x33c0c88039043e 0x6ec341813d01ee 0x1a4004806500d6 0x5bc3df866911f2) (w 0x134a003c05b000e 0x1e642a1400989b2 0x1c005c16f07d2 0x13b4021839c801b)) (q (w 0x166003805387d2 0x15040558a1b0b4d 0x17a40f184990aa2 0x1ab436687010a96) (w 0x2b6c47588c708ae 0x126c23d848102ea 0xe7430e8531077a 0xfa428a842b1432))) (q (q (w 0x164006800702de 0x1c0b785150012 0x260bf8c1c800f 0x2132006c2b702b5) (w 0x26c324405997ca 0xe84221405b84f2 0xc62001c0031342 0x18444db82090592)) (q (w 0xb941ac860300fa 0x186330835d05ce 0x1c4a034c0ef0ce9 0x2b42035c8fd158a) (w 0x16942f1407d8266 0x3262e18228814b 0x275c55f88cf014a 0xb1c43c87d30962)))) (q (q (q (w 0x176446387250d02 0x32e09788fc814b 0x34600b801911b1 0x136025804d0141) (w 0xb7a069c1ef04b5 0xcc451340d58ac2 0x4264ce886481ef 0xd8a08bc32d03a9)) (q (w 0x138c3d0411f865a 0x222c51788468283 0x174248415790ca 0x17645b861b0d7e) (w 0x56656b88a710b5 0x6160e986130ca1 0x62e14c845b102d 0x5a20c8c8b910b5))) (q (q (w 0x187c4b78a61147a 0x26e20f1c8eb0d9a 0x7fe33a81f186ae 0x183403d81311455) (w 0xb6417681d30c9e 0x192433782990cea 0x1afc02e810883a7 0x18840ff8ab680bb)) (q (w 0x255a084c68b0cde 0x7fc18f420f81de 0x20f440c880301de 0x237c48e87c710d2) (w 0x229a0ffc6490cde 0x23431342238952 0x39c0768614811b 0x229c253896f0582))))))) (q (q (q (q (q (w 0x89c36683d0844f 0x27cc253422b91d6 0x102212dc7cf10c2 0x258452442718d2e) (w 0xdb2150c12b16ce 0x23ec40b42a385c6 0x1d2a15bc8670ebe 0x237c48e88c70d02)) (q (w 0x982176c171057f 0x1e52130c19d0336 0x2b644294301803a 0x200c3fc8af9044e) (w 0x1c3c2b988eb0d9a 0x6421a1c45b11be 0xd0c077851f094e 0x187c387884f0ae6))) (q (q (w 0xd422d88eb11be 0x219417585e08687 0x59a1bac8010f3e 0x211a0b3c68101b2) (w 0x1f621c1ca011176 0xcc4551439b8c9a 0xe865ba830a873b 0xee6467840f0991)) (q (w 0x208c3fc84310769 0x23ac489842d1036 0x187c1dc8168876b 0xed440c43b991d6) (w 0x223c1988964876b 0xac401e43bf901a 0xf061dd87950086 0x4aa1e2c3310669)))) (q (q (q (w 0x26c406c866d14ae 0x10c3ab43d1826a 0x7a410a829087c3 0x101c37580eb065a) (w 0x26c442983351282 0x211c42287fd1882 0x20fc3dd88131316 0xd0a1f4c6490cde)) (q (w 0xfb629983eb8dba 0x10063ab81530eed 0x2122204c6dd0255 0x204c42387fd13da) (w 0x22ac39e8104881f 0x20341df86790c3e 0x25d41b54419826a 0x3d408c442d950e))) (q (q (w 0xe941854119819e 0x208c40c8431886a 0x106c05d44339026 0x113e09a844386a6) (w 0x844236c3d50d21 0x18440ea838b0d46 0xbdc1968661044e 0x1e403f82f905e6)) (q (w 0x166c4d8864912de 0x2ec13c805b0222 0x20fc3dd884706a6 0x4d41638533089e) (w 0x1326221883c897b 0x216a25ec135097a 0x12f441d88650862 0xa4c11444318866))))) (q (q (w 0x25041da8abf0d1a 0x1fe40fc88190962 0x1edc54b88131046 0x1a3c30843b59036) (w 0xcac0238281097b 0xc7c42989b1065a 0x134e14c88c911e2 0x4d443e87d7101a)) (w 0x9bb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163707097185),(1,70730683825116388485349511),(3,1761313),(4,1116992772810154017),(5,15101190177),(6,54710497992602620552970380),(7,657604719695413264),(14,123707273224246),(16,1121523315909451977),(18,14698537099),(19,136903090692231),(20,126458870415393),(22,118211393142935),(23,15100780689),(26,14362787926),(27,123157785034785),(30,175925820325917),(32,138553565610017),(33,139103321661585),(38,58830448975883),(40,9187577554025263587538),(41,16980385825),(42,64080706283422559432220811),(43,58830852251686),(44,4746638510286148389512017812389914),(45,450385803542265870),(46,127248593081333383692738582),(47,3984960645111929495594),(48,589421233734336549391709442841101262397458),(49,954876934013198478),(51,1135036308512653446),(52,1396163717200543799),(53,118203607154714),(54,138553498501153),(62,2150183033501095941553142800908315),(65,122414291183444772698456086),(68,123160000167969),(69,1414163272303001611),(70,58487999401400402649766246752419135494),(73,2213875032562933694490),(74,8670956121173276352647),(77,130869909538296972991266830),(79,1121523862779265176),(80,58830449360938),(81,8264934056631018258465),(82,579392512302747952907630862368),(83,579418808948415062281202778248),(84,56826413423925238221193362),(85,128653330300961),(86,123709756244001),(88,13651113085981738590247),(93,1425454),(94,68727597785148),(97,1058466322848080019),(98,70730425426523139070091278),(100,299616854277071464518295887906),(101,50029926727699),(102,1040445326866129038),(104,58830784421895),(105,1360118426701742121),(106,1139547610560651483),(107,8389599291),(121,1139547059864403996),(123,562982392705581081),(125,981870484700749879),(127,118211795673235),(128,138555177091272),(129,8671010162719537586375),(130,1040445325859012631),(131,931007081019835672894481694776),(132,8782592875431218472982917299830806),(133,1288079526508888075),(134,1396146123604934675),(135,262473513392659557448776220687),(136,3758481440),(137,12618554831197564493894),(138,55616380669045303061651592),(139,3367551376800415157656411500290138221190660130),(140,6789226065828391362707),(141,55315034689386229911437448),(143,1441184319573172256),(146,68457675932073845092351129108810580000),(149,14362820694),(155,14942272559708702466054),(156,11585037213481465954351),(157,222846737750257574251306500102),(160,1139533865724674076),(161,102265050841121),(164,2150183033500173509762318329970714),(167,30226724428950700508291098),(168,1008920129541636238),(169,123708950913169),(170,1139547610627408053),(171,9150639022733335134295),(172,8265123178124996247574),(176,14351814606018777849871),(178,32989308706842),(179,176481749958682),(180,157232310468622),(181,157232310435854),(182,10551947481162623344662),(184,68723436544032),(185,91283197593862228012294161),(187,247603725516224686323537100806),(188,123155504037921),(190,123159127375905),(192,623987673119747942697870295062),(194,252553672137058329290067755014),(195,1008908581581832225),(196,12214255649),(197,8043618133502381711411),(198,12415533088),(199,53330072436753),(200,1008926175781453851),(204,1135043461244207224),(207,12987516734273277575200),(209,98967590600871),(210,94018043199622),(211,98968060395688),(212,124804368777350),(213,13578425000093626638381),(214,14905419600110310195234),(215,579425458483032206671180611639),(216,95117554827398),(219,56628540203025),(221,1008886590141939745),(222,39050514736438826969634982426132611086),(223,194620672491619),(227,13208413748962376736809),(230,123709487775768),(232,10846928735012546469894),(233,20106642437638784940331756004843864070),(234,411078048925822023393198867443441444667426),(235,1121523315976298665),(236,13892812833),(237,1040455772025577647),(238,1040455772629491847),(240,265742616799428630),(241,17614238563213073692367610128231448582),(242,11807033199946923212832),(246,1842027226665984034),(248,777458384895053158769477689390),(249,7383589410300383433029353218596896),(251,1035925232752582790),(252,1116994974383554617),(253,126455515504777),(254,1117019716349255887),(255,4543769838735925455994872526127136),(256,1657393389530521617),(257,14362001441),(258,12765628834200420999227),(263,1396163717200535590),(267,9774940824157369249809953751065154881345405730826),(268,10994736874783114616842),(269,10994736881380184383498),(270,8389492795),(271,14228750536),(273,66526963752992),(275,16949685427405916440410709178099908618),(276,30226724537051936314499106),(277,145657802727589068278764760728562793971738),(278,837765199746654346),(279,68725986779168),(285,1121523314298642585),(287,2066283061724913549337),(289,136904634335349),(290,1121516168144158866),(292,3624255521),(293,1135036313881780394),(294,16913375373),(295,100955858443749603603120145),(301,569518311243518187068040265760),(304,166029410197518),(311,2170465433432160323809056613744658),(312,289708195437664667596891717671),(314,8080637785666252587147),(315,15975330753636013965329),(317,139103322103968),(319,1441182120080048145),(322,265742617403465750),(323,1116992773346951200),(324,4611951761595419590678),(325,17780452833154253255857309269333590034),(326,16980385992),(328,16616546745664767841152858178443100166),(331,11437373171306787553299),(335,143617366974359995321851920390),(336,614085967375191324302462623776),(337,1515537),(338,102266662445202),(341,50033618034741),(344,136351656902713),(347,1135026965348221018),(350,139104060121269),(351,37782843023093190155943968),(352,15052993577442018517068),(353,1121522764475728040),(354,1837523629186359375),(360,1751932692922064902),(365,58830784905258),(366,32438814507037),(367,16980336840),(374,4612163454967430438944),(375,14698479773),(382,1022367149031120951),(383,139104932520117),(384,123707272380444),(385,8389599340),(387,1139547610493132953),(388,481941788131934246),(389,1499182),(394,16980181149),(395,71952335094390630085134960507564015639),(397,3357699275819103510550),(398,12766128785990827458588),(399,30226060341671993282936864),(401,981886983817740344),(402,1288077325875019790),(409,193132550362018013742803050502),(410,4464382314254637989914),(411,136349911810081),(413,193141315184890684246576979974),(416,2515266397298923014271456770277404),(417,4543799557759496958653334488203296),(421,1040445877025063113),(422,139104932528309),(424,1116992772810178592),(429,113809185431598),(431,2535600814590652685734022853492770),(432,560846487607654415443412557146536387297312),(435,1121441390883389462),(436,47834259308599),(437,270246766115504150),(438,458769),(439,62871780058454819286024214),(440,1135036313882026191),(442,74961444416264046325194811),(443,916183835864812461557218558002),(445,16980336853),(446,986402131404865678),(448,777520038636113978410867761199),(449,12987624833855320154144),(450,118210788769875),(453,212942008510136900825406062598),(455,12027664488512367419398),(456,12027736552154121953286),(459,936862535436583047),(461,421967084667289578646179748031015021772834),(462,563008781253206042),(464,10552361818926753472544),(466,544988886594871328),(467,569517102945257196904988704902),(473,7464223872398003729398358012690466),(474,614085966932343363544440848416),(476,12765583798203945582618),(477,927841588460568591),(478,123709286916241),(479,94909975115754311028006938),(480,53174251895112627952549779573215510543),(481,190221619183675),(482,4612230986421584003098),(484,57491565236875167558595542488952487942),(485,119861197529289),(487,1558295504352829451),(488,8523328109437367312416),(489,12175256455500821782538),(490,12175328513094859710474),(491,13651072556336153288754),(493,252227969559511054),(494,123709756678351),(496,9335065913478040993808),(499,8670956121173276205203),(500,5030617003538057888432821822406688),(501,38386002177845089706871756599027417120),(502,4685791281475230677108367987163168),(503,123708950970525),(505,1630361895557537869),(508,37782510941179011878223904),(509,118207701319704),(511,1135036313881641130),(512,8301967180550637813776),(513,792357796619918102712984354848),(515,32439284351002),(516,127007486066774),(518,4612154436773059362848),(519,792357796619792001923417751584),(522,6789226065828122861703),(523,1504246261309063182),(524,41875712476797422534754321909275910176),(525,43433863675930),(526,68008940267284168001929271),(527,123705595469969),(534,76170370253893071727230998),(536,614088083216754604187632197664),(537,74961665885295820812009504),(544,98967590625448),(545,100610615803930),(546,1139531116678103247),(549,15101288648),(550,1135009372893020214),(551,824208764889948192),(552,117112015798416),(555,138555109376028),(558,104584702257691367991533587),(561,1585320401255530513),(563,1135030811692597264),(565,247603725626923168463912583183),(566,817072465820229513076214489098),(567,15101132957),(572,37783396465973088802471970),(574,1062978718434410635),(575,128657893703713),(577,1121498023584948377),(578,9298167921727169224736),(583,8486430115488344629263),(584,1540279456911474710),(585,1135009371148189728),(586,2028481147634191950828891317288966),(587,116562259992721),(589,119857237147681),(592,1058460275534078091),(595,252569087823042508302863040534),(597,940872213253386495663851118626),(599,1711502556964683836),(601,265743168031686678),(602,128652524994609),(604,175934141857824),(605,1472695771055865862),(606,247604632505755320172889169930),(607,297135835857889432578000748568),(610,190221619183690),(611,190229672321050),(612,8265069187156874100762),(613,1558295504352788506),(614,123705796829329),(615,1121522765482352793),(617,247615513834323594056525152282),(618,76167713706561581011558432),(622,74960115971431827474178080),(626,170158133145881779647278034333760393199622),(629,1058466322848104590),(632,8670987648569691291822),(633,235851351736394),(634,138555176919241),(635,12618009843415447429145),(636,4611951758295341178902),(637,436893146467745814),(638,1540281106246066246),(639,1135033560404377661),(640,10470228001),(641,3948067150369521066031),(642,563016480384843808),(643,463901001343385614),(646,1058459725644046478),(647,193520556769312),(648,193520556703776),(649,544988887131815968),(653,1917155),(654,1884387),(655,1288077325875019802),(656,8486470661638013788257),(661,202317388062737),(663,100613703032864),(664,123709756219537),(675,123159932780577),(677,136905574105288),(684,767597786022712930382746411058),(685,8634085146068742004762),(686,468427692929581088),(687,43433863675926),(690,981897974974726225),(691,1049465171444301974),(692,172627285393437),(694,16913473768),(697,24830951459),(703,1062978719843696715),(713,2515288693821595278891962281033762),(716,1058458625931321514),(717,4026916896),(718,138554371571884),(719,8389484603),(721,20771641892936388287938569776889348128),(727,463920795304517711),(729,139104932905173),(732,916143336960679957706798981179),(741,4612231008962713444386),(742,13724936103172250435636),(746,9335169522660099391660),(747,708169410360348741612343779360),(749,1058460275534569670),(751,8671005660219421368459),(757,13577925168710212747312),(761,32989308600346),(764,25841274978329),(768,8634058125027579117706),(771,424),(772,1751918947952836614),(773,8486466158039661658246),(774,1769933346462318598),(775,1787947744971800582),(776,14315123789751604543522),(777,1823976541990764550),(778,1841990940500246534),(779,15089887040847405711394),(780,6510051384),(781,3449143),(783,3514655),(784,3547451),(787,193132550029904561722414415878),(789,792375319070627035314632597536),(792,1117005969499742240),(794,3383583),(795,436881602803638294),(796,2028466291749552971558727704526862),(797,27505239328232134907527182),(798,1117015865104793657),(799,43432856993809),(800,14499591230488700059682),(801,14647165183078376472610),(802,14794739135668052885538),(804,432),(805,7785300018),(809,3186987),(810,126453501706273),(812,8523413684433464967302),(813,1116992773615460380),(814,47834259308566),(815,1058466322848489614),(816,3547439),(817,203421664428114),(819,100953866267447237009596455),(820,15033663521),(821,1558304301049831450),(822,127008023109782),(823,3547447),(825,2213875031462952304666),(826,1396148323836420118),(827,1121520016501768337),(829,13208332681418425950255),(830,117269494108169190139822114),(831,247724370401951767),(834,4464634540573118095392),(835,7600896313666168094752),(837,3547457),(838,30790016974870),(839,1751930493898776586),(840,50032745381907),(841,10201727009),(842,12064621012759039246370),(843,1824012830304206920),(844,1837523629186318408),(845,3219787),(847,3318087),(853,544988887064698912),(854,3514703),(856,247617025176164644919093821456),(859,481918149437308975),(860,208915598876779),(861,819698566112337952),(862,3357699279667662995478),(864,3514711),(866,166029410222094),(868,3383643),(869,9298276029016866521177),(870,3514715),(871,12766128801387346362446),(873,8486322008206566809616),(874,1558357078010716186),(875,2250768520160596983833),(876,1116972981198831736),(878,15503909071),(881,1135035763991093344),(883,3449191),(885,1396148323836420134),(887,287),(888,265738768240222222),(889,3416427),(890,3481963),(893,262473513392659557448776220682),(895,112443752373287389384572978),(897,792729752825872427),(898,13208413751161735798863),(899,503638508511075218679651362702857299361826),(900,136354475212833),(903,3416435),(904,3449203),(906,441402796764782642),(909,14942407690241203429452),(910,120906233110589793607516210),(916,1612415116274950179),(918,1135043459364593742),(919,203426094538802),(920,563016481660305512),(922,113648177664786774172270688),(923,8389599292),(924,123705259122711),(926,10551947485560669921312),(927,130872677099352133174820886),(928,8389558380),(929,420),(930,2028456387322359838346022978994186),(931,111230510555992017550680121),(932,1441184320109936669),(936,2066283061724913549334),(937,1121523315238166681),(940,51509958133631061579194132508990128138),(941,113259361722383),(942,8634112177562647789606),(952,2150183024433192946639856491315210),(953,936862531476611143),(954,792356586808438597562869219360),(956,100610615803926),(958,916146359718113035518801985586),(962,13355924651156800397354),(965,117659958435863),(968,15200662105623265411104),(969,6510207008),(972,123708950945945),(978,389297983337219435691907692155416264982534),(983,824227457392926752),(984,1040445326933483655),(986,819735405792378934),(988,837749804301860922),(990,118207903088787),(991,15033630753),(992,824213709672153105),(994,981864992377716826),(996,166029410254886),(997,118211594100883),(998,2147663886),(1006,264949393471234821048244518918),(1007,8043618185727237685262),(1009,1747451636638908488),(1010,118211392749703),(1011,1053968771675086944),(1012,1824007879146037254),(1013,1842004685469474822),(1014,563016480452206679),(1015,255045873156951779398740230154),(1016,136904701190297),(1017,1441220608355901472),(1018,1657393389530382383),(1019,960756330244797695200460029984),(1021,411077715827796721407849408258558233034758),(1023,12618036867212570648598),(1027,1823983689890152463),(1032,911161652310393251677830774818),(1034,30226724537062931430776866),(1038,450385803542265873),(1043,792372901218956279758641651726),(1044,265738769448304654),(1045,32989308600349),(1052,1049461872507076811),(1063,203424282624101),(1065,50031738748942),(1068,936862535235526801),(1089,10994750418568285085706),(1097,13429788191944845393964),(1099,1504255607157899334),(1100,129207784661197),(1101,196819561537571),(1102,113813010628689),(1103,113813011112078),(1104,166029410254865),(1106,1117019166458323040),(1107,6510280736),(1108,4026925088),(1109,1288079525166710806),(1110,86447346669393527331102742),(1111,136903225057464),(1112,1121523315976560841),(1113,1058459725644292241),(1117,1585333595798167584),(1118,193520556769360),(1119,66528238952536),(1120,1035947773545725979),(1121,1414199008578461746),(1122,1288061931168702486),(1123,413),(1124,32989308665882),(1125,1135033558055452728),(1126,53332421509152),(1127,6510215200),(1128,53332220182560),(1129,3383611),(1130,71032472508611137922777223),(1131,3481959),(1132,58830784872486),(1135,416),(1136,66527366348848),(1138,3547423),(1139,11142297321521979711530),(1140,175925618925600),(1141,428),(1142,139104932765880),(1144,32438948806682),(1145,1288079525166710798),(1146,1288082825849298958),(1148,15033565217),(1150,2147696662),(1151,1396182408629731366),(1152,1441220604195176496),(1153,1657391190573965353),(1155,1771099123350495248398),(1156,68723436552224),(1158,68723436568618),(1159,16980336673),(1161,3514721),(1163,16712007737),(1164,1035928528602734689),(1167,2580767),(1168,8264992611671437213754),(1169,563013731203301405),(1170,1008926723591340128),(1171,1134987379708313724),(1172,1008886590141939808),(1173,118211393020039),(1176,68726658236496),(1178,7785431122),(1179,9335065931070697062478),(1180,3481903),(1181,10552519497145680920590),(1184,66524144861216),(1185,68726658187306),(1186,3579078221850168524822),(1188,113652604392412726218588193),(1191,26391433527334),(1192,463901001410535438),(1193,981884784526180375),(1196,9150593984536427307062),(1197,3416445),(1200,436899197472956448),(1201,16913375404),(1202,1414163272303042586),(1203,2213825487468333629454),(1204,3416411),(1205,968388282987126926),(1206,1116994972370288697),(1207,436899196801646618),(1208,12987624833859011223584),(1209,53330273763357),(1210,138550948626493),(1212,1035930179346415677),(1214,66524144853024),(1215,1612355193964904486),(1216,708172432675303137889025908768),(1218,8389558379),(1220,8670987639222433071242),(1221,981897980947316763),(1223,7711644334306893152404),(1224,10552519497145680920598),(1225,8389558349),(1226,108207347195519275251580986),(1229,3481969),(1232,1040445877024596103),(1233,86445796998759650079014934),(1234,86446239810705904330080278),(1236,208915598876732),(1237,53332220174368),(1238,8486484158686758821927),(1240,50031738748950),(1243,7870322672225898957079418149060642),(1248,1117021357562339383),(1249,1441220603456782365),(1250,1666400589724663858),(1251,1630361895893024810),(1252,208915598762043),(1254,1414162722278686746),(1256,129207784136843),(1258,129207784038539),(1259,96723216208173269390852128),(1260,1058470171944542378),(1262,8634058060696819982379),(1263,936862535235256395),(1268,11031603344631304355874),(1269,10552375365460568571926),(1270,11806479223651947700256),(1271,1058466323049865370),(1272,208915598762044),(1273,1035927976699158551),(1274,118211393167510),(1275,10551929455768729026589),(1276,1288072926284922897),(1279,175925887434799),(1280,193520556695584),(1281,226505905512480),(1282,1504246261309030447),(1283,136903627563161),(1284,1657461567976308784),(1285,16710967353),(1287,1288061931168702478),(1288,1058466323049431179),(1289,1914056233065988110),(1290,138555177107668),(1292,15101173920),(1295,9298276029012705771609),(1296,1058466322915647686),(1297,819734300642893839),(1299,32989040082969),(1300,15638077488),(1301,1745010702),(1303,58829979705423),(1304,53332421525578),(1306,8389484604),(1307,1441220603993653277),(1308,1630371791766306890),(1309,1139539912234213546),(1312,1139539913509298381),(1313,1657384043413250121),(1314,3209985700644520198170),(1315,1657384043480358991),(1316,9150593986729276547159),(1317,136902688170168),(1318,14315123789751940145186),(1319,481917599077490714),(1320,247605539200129040543652315146),(1321,16979787809),(1322,1441220603389673501),(1323,6107619354),(1325,8634112156669644849190),(1327,26296313544650701335167005),(1328,1558295504688332826),(1329,1657384043010449455),(1330,1612355193965133894),(1331,136904701657257),(1333,792729752825061391),(1334,1139534414206156858),(1335,936862535503691847),(1336,13208350699117684908079),(1337,190221619118139),(1338,1540279456911474743),(1339,12322888965331752706122),(1340,1441184319908610073),(1342,1396163716999209010),(1343,819754099772031030),(1346,1441182120482701337),(1347,119859250954267),(1349,1612355194233610278),(1350,53332421574688),(1352,886435798775119776134115835951),(1354,927827290380279867),(1356,2951834876848168452110),(1360,1558357077608030234),(1361,481918149437284378),(1362,136905573720217),(1364,2211005499581924213504224828604426),(1365,12281569295),(1366,1135036313881903306),(1367,29922832695026112912244742),(1368,9187577553474702426318),(1369,32439351566358),(1370,203426093613138),(1371,1441220604195110944),(1372,3758489632),(1374,481917599413035034),(1375,4026990624),(1377,96722330548270654896406560),(1380,369),(1381,343),(1383,128107534688406),(1387,50033685356566),(1389,113260167282721),(1390,119861197570246),(1391,127008224501961),(1392,119856431841313),(1393,199018785882147),(1394,1121523315976626377),(1395,118210789040281),(1396,1378133375638200343),(1397,136129065503743931046839593349617379590150),(1398,14429634631),(1400,127008761258150),(1401,1288072927291588630),(1402,1531950),(1403,1693422187489067064),(1404,981886985562406939),(1407,4125806661722728191423704295343737118507991074),(1409,75264192001658714507755542),(1411,202317387915281),(1412,202317119479825),(1414,202324166148144),(1416,136904768422005),(1417,202317387923503),(1418,1666395639304904723),(1419,8560329705972183711912),(1420,113808983597131),(1421,8486511180284925698087),(1422,127008023060630),(1423,16712106041),(1424,13651631037323959394354),(1425,62870636594534725597585454),(1427,188022327394323),(1428,702645112874147868),(1429,1049465171377447046),(1430,176478126473248),(1431,1441220604195176480),(1432,828762947891413043),(1433,1441218405239021600),(1434,1612345298024603689),(1435,247606446115881703097323814922),(1436,1053968769124950074),(1437,127008761233513),(1438,136904701305001),(1439,1053968768856514614),(1440,3506273),(1441,927843788289327131),(1442,202317388120111),(1445,16645005492),(1446,1139547061005811892),(1447,8523413693231168536710),(1449,1139539913509134509),(1450,1139539913509036205),(1451,91277847448039477437923375),(1452,14905446625006609326090),(1453,113809051148334),(1455,1657391190574424112),(1456,1657391190574424111),(1459,9150593984536695742522),(1460,1558295504688332859),(1462,6979977264),(1463,1058466322915647630),(1464,1013423729169260689),(1466,10551947481162623344672),(1467,136349643374625),(1468,1049465171444646094),(1472,927841585306673206),(1473,129758144315435),(1474,68726658228266),(1475,927841582420713487),(1480,1135043460975263849),(1481,8707921672960638042284),(1482,14462490573459618586630),(1483,1117021365884239977),(1491,124806650757288),(1494,1693419988130259000),(1496,2028374673607142817089751238328326),(1497,120410617364555),(1502,8486430115490425069607),(1505,8265123242997524987979),(1507,8633913996085943459883),(1508,1008905284121591904),(1512,9150620988537844391975),(1513,1396163716999208998),(1516,175925887361056),(1517,175925887426585),(1522,1008919572671488015),(1523,136905573703833),(1526,126454038577185),(1527,1288082823701569558),(1530,224307486441571),(1531,747805852612901954708832616486),(1535,1058466322915647503),(1536,8670956117324985655441),(1538,2069053383298060412922936460328966),(1542,123708950945937),(1543,139104932503705),(1546,20605488376131206670254114306051637282),(1547,7416419864085382987921),(1548,828762948696719399),(1556,981902378725490711),(1557,9187500967539139477657),(1561,9150639005139001606187),(1565,136901345615989),(1566,1053955570891857998),(1568,1117005969499996217),(1570,7859141725703172726934),(1571,13651032017342168522807),(1572,539769061058762446553242501160),(1573,113648177664765879021682744),(1575,86447494243346117275418638),(1576,927843781712404495),(1578,1116976278525370391),(1580,1117012566838542363),(1584,1135035762783133774),(1586,8671005666816961405067),(1589,1135026965348057115),(1592,9298212957725321977899),(1593,74961481197161656525832312),(1600,702640713217220636),(1603,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d447586cd0771 0x212456f83148773 0x1aac1e28a950256 0xee442387fd066a) (w 0xee621883b5026a 0x1ec285c2810521 0xcb407588531282 0x21c414c83350ea2)) (q (w 0x200c31e87c710d2 0xed409a83b9107a 0x1e4c42d43b58862 0x13921dac3b51076) (w 0x105c00983b70986 0x10dc04e89f91612 0x231c38080770506 0x16c1854013825e))) (q (q (w 0x110c3bc807782c6 0x206c3db8813013b 0x1a0431a83a0876f 0xbc3ad43a18972) (w 0x12e454a83530176 0x113c32488530d16 0x27aa1dcc3b5076e 0x105e0218739005e)) (q (w 0x16fc2f185a10605 0x1c943ab8417104a 0x2504463836d0c3e 0x208c3fc81f911d6) (w 0x2504196850a8607 0xeec1a8874f0ec6 0x1ce400e83c08777 0x142c4a043c18086)))) (q (q (q (w 0xcc440787db1102 0x1cdc4074431865a 0xf0421881650a17 0x1a2c03d80810776) (w 0x18fc32488531362 0xee4181813509ba 0x13b442443bb876a 0xcd41e283c1952a)) (q (w 0x4d41dd88470ffa 0xc0e1da83b90606 0xcc454384ed10cd 0x1a2c40b84b90886) (w 0x10c3af43b98c92 0x19d41b6886712a6 0xee440082eb13da 0x2194324868b0cde))) (q (q (w 0xed4181883b102e 0xa0c21e87908607 0x14cc2538408876b 0x206c03b87b70816) (w 0x89c09540778f6e 0x2ec06c80790cda 0xd4c47e81690773 0x14cc475861f00ee)) (q (w 0x1de3db881b0816 0x20621ddc6dd16cd 0x1f043ab407780ee 0x25b2218c7b71036) (w 0xd4c05d811102a6 0xc0c40b80770862 0x26c41a983b880ef 0x4d4205853310a6))))) (q (q (q (q (w 0x1dc1e883028773 0x218c238810287a3 0x84421384251892 0x754501842b0876) (w 0x9e41d2806f05ee 0xd4c05d805b0222 0x198425c832d0656 0x14cc32488c70d16)) (q (w 0x1f0c03b82c70606 0xf4442d886510ba 0x14b627687aa8207 0x13b43cf4535865e) (w 0x12e4198832f10ce 0x40c1e886490d16 0x144c40c407780ee 0xfb2081c82303f2))) (q (q (w 0xf4603b83030816 0x22aa1ddc3bb0205 0x1c5c47288f302c2 0x58614c86110e0e) (w 0xb9c52281050ea1 0x19cc196832b02c2 0xa6409a85330506 0x20043558408820b)) (q (w 0xc0c1e8886510b6 0x1e64143416180ee 0x208c14182dd0f56 0xac439c8750850f) (w 0xa6414387690086 0x208c4068419026a 0x116c07786bc850f 0x1b741e3837f0256)))) (q (q (q (w 0x11240488b71084e 0x25f405d836d0eae 0x58414387f903f2 0xc02143c30300ee) (w 0xcbc36e812b0e7a 0xc06324835111ca 0x1b742128aa10255 0x23ac42986cd00de)) (q (w 0xa1c1808449026a 0xa1e0b080770606 0xa240ca893710cd 0x1b740958c2906ea) (w 0x2004175836d0ebe 0x584143881710ca 0x1de181840b00ee 0x2bcc12f80d91831))) (q (q (w 0xa3c1a980bb17ca 0xb8c1ac835d1192 0x192447286610306 0x18545fa85ba82c3) (w 0x27fc12e80ed061e 0x2ec5f2827915e6 0x80c299816106a6 0x198434581830f8e)) (q (w 0x586003864911ca 0x6240cac0ef03c1 0x117410283cf02c2 0x239436086cd0e1e) (w 0x116c32488eb11be 0x5f401b85470322 0x1dc00381830406 0x184c1c484fc82c3)))))) (q (q (q (q (q (w 0xf3c0df86df0e36 0x28bc3f6899308ba 0x239436086cd0b7e 0x10c32488eb104a) (w 0x204c41187570eee 0xa1e22d881b0f6e 0xa1c180c13514ad 0x80c0bf817b02c2)) (q (w 0xa1e2998077000e 0x126c570841f0efd 0x1dc0bd82870607 0x295c101416182c2) (w 0x151c0c88287800e 0xd7603b83518306 0xd742008135050d 0x1dc0bf817b02c2))) (q (q (w 0x1dc0bd835d0606 0x10d409285ac80ef 0x149429385a8824b 0x75610881d482c3) (w 0x1ac2181c9610c79 0x203a1aec4ad094a 0x195a1bac9091282 0xfb610c83d18c26)) (q (w 0x1da220cc2bf1091 0x112643e87d7103a 0x126e40987931031 0x2afa092c7010249) (w 0x1c3c0f887070656 0x9e413e82810c42 0xa6418f864911be 0x13f643e87d7101a)))) (q (q (q (w 0x23f405a85c11629 0x185c16886090d32 0x1e4196870f0c22 0xbdc21c843b00fe) (w 0x16c2cd88df05e6 0x1e6a2a1c111074a 0x234c2b4854589c6 0x138c54a45558532)) (q (w 0x15543408b330b4b 0x150c05d83530ffa 0x1e4c41f87bb108e 0x199a2aac49b00ee) (w 0x26c4b385510d5e 0x10d413c8331081a 0x21443e87d7111e 0x172621a83a4881b))) (q (q (w 0x10361a980bb081a 0x21f440682ed111d 0x1ecc255880e8bc3 0xe6a2eec2eb0bba) (w 0xa643ed88810656 0x17742268b2f157e 0x1ccc337827d0502 0xdd425b84b10d02)) (q (w 0x26ac1d288c70c92 0x14cc20685e1086a 0x10362aa849b0ad6 0x2ec1a982bf0ff9) (w 0x1eec42388490a86 0x15ac2aa840d107e 0x1f1c04e440d8936 0xa041cd455590d2))))) (q (q (q (q (w 0xc7c2eec32d0656 0x18f414c897d1666 0x1a0433785551006 0x21c441e88c70c92) (w 0x126c20687c710d2 0x204148440d8a66 0x1f3413e828100f6 0x47c0924555863e)) (q (w 0x2354639411f8d02 0x25cc03787ab06fa 0xf9405d827900b6 0x208c3eb887d004a) (w 0x1dc4388353024b 0x1bc44e45e5881a 0x206c3db805b074a 0x20a42158bfe8bfb))) (q (q (w 0xf942fe8279074a 0x10341a980bb0bca 0x4fc49443a580ee 0xcbc1be88d50f42) (w 0x21a402d859b00de 0x2ec1d288190f8e 0x103401283e506a6 0x11540de43a580ee)) (q (w 0x197c26881bd80de 0x18dc3d582ef027e 0x1b6436e812b01de 0x21c414c81250f62) (w 0x941f28823101a 0x1b74111812a824b 0xa2449287a08bcb 0x1b7409580ef14be)))) (q (q (q (w 0x2064401863d0532 0x10341d281250bca 0x7043e4412580ee 0x49c0b384b8874b) (w 0xe643d58975093e 0x1dc22584d909ae 0x20920b3c1251046 0x136426b89750e6e)) (q (w 0x36417c836a881b 0x2b9c24f8127039a 0x135c1cc845712ea 0x103403b844b09b2) (w 0x59e03b812502ce 0x11242af853118a9 0x2ec206812b108e 0x1dc092816706a6))) (q (q (w 0xdae13c882882cf 0x112655583530176 0x5c41e0455f82ce 0x157c1a980bb0b36) (w 0x17820b3c12502ce 0x211c41184fd0bea 0x13f6021874c8783 0x187c37d807b141d)) (q (w 0x17cc13e828105e6 0x20141ba844d11d6 0x25d409383350836 0xf14424433588ae) (w 0x115c19a81270ffa 0xf0420684d909ae 0x1dc2b581670a66 0xf741a54167824a))))))) (q (q (q (q (q (q (w 0x59c19ac3e50896 0x74a092c077024a 0x1b20b3c12d0102 0xbbc27183a90b96) (w 0x1c2401b80770cd2 0x4940c188690f8e 0xe54223842083a7 0xf941d4c2ef0697)) (q (w 0x2455987568783 0x136405643c58312 0x1dc09281d307bb 0x49c50087a0824b) (w 0x2a540a741d38886 0x1eec41e879b1686 0x231c36881d3107e 0x27dc3d5414f8936))) (q (q (w 0x1dd445388bb12b2 0x23ac34086d10c3e 0xefa0e9c12b118e 0x196c09389650a16) (w 0x25d43248abf0c42 0x59c3ca43bf85be 0x268c2b987ab0f36 0x11545f788fd0f9a)) (q (w 0x187c24f849901b2 0x59e3a1871111d6 0x1dd40b38399077d 0x126c46381d30d02) (w 0x53e03b8533029e 0x59e41188bb1031 0x2ec2428ae712e1 0x21ca0e9c39903b6)))) (q (q (q (w 0x21bc0edc8710d72 0x1ccc0e9812b0706 0x74e28d88c70da2 0x103c2018a0103b5) (w 0x231c34086d10e66 0x53c27182ef03a6 0x21ca0a7c12500ee 0x60c27181d381ae)) (q (w 0x76e01b87090cd2 0x15a20a7c077029e 0x208c40687ab0532 0x204c2e488188707) (w 0xdae042836a877f 0x103641f87bb0a85 0x2f9402d436b86d6 0x291a207c7c710d2))) (q (q (w 0x2cca225c5250a4e 0x30cc08b444d8bba 0x2ec43e87d71046 0x59c095450b855e) (w 0x7f40b3c8c70da2 0x150e092851b029e 0x21bc3e3886903a9 0x142c2a1832d0446)) (q (w 0x44413c859b055e 0x14cc16383530176 0x7f432486610256 0x142e092851b029e) (w 0x18841c184e30331 0x18f403445438c92 0xeec2a182231006 0x4ac3a1861b0a16))))) (q (q (q (q (w 0x49428d807703fa 0x53e03b81db029e 0x49c19780930079 0x26a049c8c70d02) (w 0x76e05d808504f2 0x1f220fec0eb02d5 0x21402d43bb8336 0x21f43eb88470a17)) (q (w 0x1edc628805a8a87 0x135c0a7455f9036 0x5c442445cb80ee 0x9e441345dd810a) (w 0x157c2e585dd02d2 0x187c33083530176 0x231c47586490d02 0x10bc481835e8bc3))) (q (q (w 0x5d426c84568bcb 0x17840a7807709ae 0x166c26c89748bc3 0x2ec03b814f0b96) (w 0x13640ec45f386a6 0x178403b814f0be6 0x2ccc05e880e8bc3 0x100c26c89750706)) (q (w 0x192434086210b96 0x53c0928077118e 0xbac0cc45cb8bc2 0x11405b86268333) (w 0x2acc29887768be7 0x135c0c48199078a 0x80c077817f02f6 0x172c2f08189000e)))) (q (q (q (w 0x1de03b8125029e 0x29820a7c55b10b5 0x20aa0ccc85b1786 0xfa441d43c5865e) (w 0x156e38180ba87d3 0xe2a079c12701e5 0x49c0a0438b853a 0x312c25880c88b97)) (q (w 0x7e408189411666 0x59c29080c98ff2 0x231c34087250936 0x206c3db88231032) (w 0xc2c406416780ee 0x262a2fec5430bc3 0x106c20645c98b92 0x28043fe440d8b92))) (q (q (w 0x103405d83530b93 0x180e46386d10bfa 0x137643284dd108d 0x262c168844b0c21) (w 0x5a453584068c2b 0x66c00d81e90c2a 0x12cc195832d0382 0xbac59988ff04da)) (q (w 0x18c405d84dd1282 0x1a0430182c70532 0x23ac30f88c70e02 0x1bea26ec7430c36) (w 0x25042e182330c56 0xd4c4018735080e 0x20f42eb810b0176 0x216c0c8886910e2)))))) (q (q (q (q (q (w 0x231c392868109ba 0x1d0c30d88eb0c3e 0x39c0f144dd80ee 0x185649580008c07) (w 0x195c18b88e90431 0x11c19686130c12 0x2034203816501ca 0x54301812b0c2a)) (q (w 0x2194456813510a6 0x1a04324887d0fae 0x102c475861f118e 0x24ac45d812a8c2b) (w 0x187646386d11232 0x23ac366804914e5 0x189434d83d48c47 0x21e31380870d22))) (q (q (w 0x2d84195832d1829 0x188c043859b0222 0x26c44b783b5002a 0x1ecc4008af910a6) (w 0x231c3808809100a 0x217430843d580ee 0x156a311c13505a2 0x5a4203806f04ae)) (q (w 0x66c00d81e90c46 0x12cc195832d0382 0xbac59988ff04da 0x18741ea82991282) (w 0x187c46386810c2a 0x1dc3a1861b11d6 0xaec170401b8816 0x7043a382e31696)))) (q (q (q (w 0x2ec4bf859b0222 0x1c0424f835306fe 0xf563a186e7118e 0x170c13e8281021d) (w 0x1cd44a0840712fa 0x295c09583d51006 0x21b442989b101b2 0x216c0c8886910e2)) (q (w 0x231c39284dd0036 0x59c2b585f500ee 0xb4403d81688037 0x2afc19586110d1e) (w 0x7c413e828101d6 0xd4c406831f0aaa 0x21f442385430176 0x23ac30f88230fae))) (q (q (w 0x20320b3c6490c42 0x81c20383d586a6 0x13c41f2858101e6 0x15ac28e882302ce) (w 0x1d5c2158c0082cf 0x137638083b50b4e 0x13720c7c283031d 0xf942bc8583118e)) (q (w 0x207c2a9849b09e2 0x1dc00d81670a3a 0x3ac1958c0489bb 0x2ccc47f827d0502) (w 0x202414c89410aaa 0x1a0442188750f9e 0x156e3a1861b118e 0x144c19584b10451))))) (q (q (q (q (w 0x1ff462089411666 0x154c44d8a01107e 0xdac05d83530ab6 0x1b44340801b02ce) (w 0x13743a186e7118e 0xd4c278461580ee 0x484275461d8a3a 0x20243b284070122)) (q (w 0x2442718c808c4b 0x154c2d3842b16de 0xf141da861d0c4a 0x15e42c08583040e) (w 0x1c0430a84f107ca 0x59c28e84dd118e 0x1dd2048c0770036 0x103c05d835309c6))) (q (q (w 0x24446386810036 0x81c1e2814082cf 0x20640b383e50b02 0x6c03b851d0122) (w 0x2ec20683be8037 0x24616385fd06a6 0x1b440488a0107d1 0x229a048c01b118e)) (q (w 0x1dc000892b0542 0x32441141678122 0x1c94340881b0f6e 0x9fc14840c9918e) (w 0x101c10682150c4e 0x214c07580e5157a 0x222c456880d026a 0x1a0443e87d710ca)))) (q (q (q (w 0x9fe475861f118e 0xfc1e386910c4d 0x102c12886010852 0xbe41c5403f80de) (w 0x44409c80790606 0x3441bf803f0176 0x2cfc3ef89b114ca 0x202c40487b31002)) (q (w 0x192431087430dce 0x59c064827f076a 0x6c46380910816 0x85431342a180ee) (w 0x294311840702d2 0xcac0cd80eb01ca 0xb5413e82810a26 0xbac4be8b3311fe))) (q (q (w 0xed415082991282 0x102c0b380c904fe 0x187c46386810122 0x6c3a1861b11d6) (w 0x11643f1409180ee 0x1fba064c6910c12 0x1e42c4832b053a 0x4e65b0859b0272)) (q (w 0xfc1a9863d06d9 0x7c0a781390176 0x29944298a8b06fe 0x1f1c434887110da) (w 0x216c0c8886f1032 0x231c38080910fce 0x192431087430dce 0xc2a01fc0770036)))))))) (q (q (q (q (q (q (q (w 0xdac18540918a86 0x211a048c4330122 0x4e646386d11402 0x53e46386d10b91) (w 0x364052851906ed 0xb54052c5130256 0x53c14c82eb0d56 0x126c09c855b0aa6)) (q (w 0x1b9c30d80910c62 0x1dc00d87430e22 0x96455480a08123 0x166c17982f700f2) (w 0x44402d8b611516 0x208c410881f1672 0x231c380881b0f6e 0x4e603b87430dce))) (q (q (w 0x1e41958b351551 0x166c08880a10ae2 0x222c619805b0a32 0x1b9c43e87d7110e) (w 0x7520b3c0bb0e86 0x75644288750f9e 0x18240f9829d11e1 0x185c30886fd05a2)) (q (w 0x154c5b0889b0a4e 0x280c17b807903aa 0x444195832d1052 0x4e40b3859b04f2) (w 0x400883530176 0x231c3808681058e 0x192433087430dce 0x130403b88df0de6)))) (q (q (q (w 0x1a541c740018816 0x12dc00f827d056a 0x250459986ab1896 0x40c4ca8a8b038e) (w 0x207c59c87f903f2 0x206c3db88231042 0x1b9c46387250d02 0x138c1c141038e86)) (q (w 0x113209cc6490c42 0xa644a082eb12fa 0x1a0443a87cf1012 0x59e3a1861b118e) (w 0x2aa20e3c42b119d 0x714050832b00f2 0x166c02d8b61038b 0x71c42c80bb178e))) (q (q (w 0x2cfc5458a6506fe 0x1c0440588050eaa 0x226c46383b50816 0x1d0c37381670aa6) (w 0x294259421580ee 0x85414c82eb0d56 0x40c09c81670aa6 0x1b9c048840b0002)) (q (w 0x1dc00d87430e22 0x1c0a000c03f0982 0x2ec2d6857504da 0x20f420784110826) (w 0x24603788c70e02 0x2d8410881c50b35 0x4aa052c8c70e02 0xd4c24f88030a3e))))) (q (q (q (q (w 0x24420580a50176 0x5a41bf81c101b2 0x299454588a511fa 0x1f1c438886d0b96) (w 0x43f3886f1032 0x1b9c379803f0982 0x23ac3a188df0c3e 0xf52000c0770036)) (q (w 0x18ac25e401b857e 0x2734195832d008e 0x14841ba880f1666 0x313c4d882230256) (w 0x219c63588810fb6 0x23ac30f88c70d02 0x192431087430c36 0x2461688610807f))) (q (q (w 0x941f380950f71 0x2961a98802812b 0x12c425b84ab0bc5 0x231c45f87250e66) (w 0x209440f85530b7e 0xfa081c7b71046 0x1b44500884906e2 0x40c28e888f118e)) (q (w 0x5c417685e0807f 0xcc4282413990fa 0x1dc081803f0272 0x29201fc56b0002) (w 0x154c19880bb0d0a 0x21b443984850b7e 0x1dc01f881910e2 0x162c2b8403f8002)))) (q (q (q (w 0x1fbc13740a5841a 0x1b2c5738a1e8273 0xcc07c8030838b 0xbe4424878d011e) (w 0x24640e285e71356 0xe12018cb91111e 0x1a342dd810701b2 0xc4407829905d6)) (q (w 0x29943b581c106fe 0x14645c883b51516 0x1c94444888f111a 0x1d0c38886e7118e) (w 0x1ccc4f8888a8063 0x1f4c2d14107918e 0x16fc3f985fb017a 0x242459781ef020e))) (q (q (w 0x1a0439980310662 0x403b8103118e 0x74c4384031807e 0x600080311032) (w 0xa2c09a84d710c9 0x21f42db829d052a 0xc63a187110fae 0xfe106823d0ae1)) (q (w 0x1782081c5351045 0x40c454859b03e2 0x1924310882310fa 0x1d2429641038ad6) (w 0x231c34088230206 0x5402486128207 0xc3c47e81690142 0x1c8437f829d0622)))))) (q (q (q (q (q (w 0xcac1968617035a 0x1d0c38888eb0c3e 0xf0c07988648093 0x1bfc14e85b10516) (w 0xc415981ed0e42 0x21f459a80491152 0x23ac366888f0fae 0x14643a187110dce)) (q (w 0x2ae414080488063 0x222c28c8031157e 0x221c411888f0206 0x403b887d0fae) (w 0x3ce39c86748063 0x2d7c2d682410b25 0x154c17982f706ae 0xc8c162833a8207))) (q (q (w 0x1ddc2d380dd01b6 0x13b42c189911276 0x185c30284d70086 0x16f42e185c10eae) (w 0x312c1b6827d0502 0xca408181111572 0x187c46387250e02 0x1edc40d800111d6)) (q (w 0x1dc40f80310aa6 0xa0c1f040dd8ad6 0x71655f88a912da 0x1d5c2c4881d1761) (w 0xbdc1ab804316be 0x1c044b682eb05e6 0x7143db881b118e 0x205c20b81d083a7)))) (q (q (q (w 0x1d5c32084d70c9e 0xdb413e82810b86 0x74c0888ab91896 0x2ce45458995003e) (w 0x207c0e280dd1042 0xc4000881b0f6e 0x23ac30f88c70e4a 0x37603b87430dce)) (q (w 0x40a0e2c4ed0f4d 0x714276878f0f46 0x23a418541c58ad6 0x1a0407984ed0f2a) (w 0xcbc3a1861b118e 0x13b41b684fc83a7 0xcbc0e281d303df 0x283a0e2c8c70e02))) (q (q (w 0x23ac30f83c5021e 0x74e2768b28821f 0x1e0c13c827d021e 0x85617b82f905e6) (w 0xfb2111c28309f9 0x8cc0238015053a 0x283c2b4819d04aa 0x23ac30f83c5118a)) (q (w 0x88a11ec6490c42 0x22a410a823d09da 0xc42b581c5157e 0x71606e800100ee) (w 0x1d34327881d03a1 0x10c3208a65003e 0x1e3c3d185191516 0x1d0c37389790f52))))) (q (q (q (q (w 0x13b417b81d305d6 0x74e196832b065e 0x14e410ac01f1729 0xa0454585190c82) (w 0x1e3c3d1855311d2 0x3cc27689790f52 0x1b9c30d88c70d02 0xcb4195832f0e86)) (q (w 0x74c0f781d31572 0x85453240f3865e 0x2a2c01f82790c82 0x1e0c3b787870a32) (w 0x2a2c43a403f8f12 0x2ec135828b0382 0x674103806f053a 0x283c2b4823d1546))) (q (q (w 0x187c1118127078a 0x18843a186e711d6 0x2afc17b82f30c92 0xfc27688a904da) (w 0x2ccc17982f905ee 0x7140798abf1152 0x1a04018800101ba 0x1bcc3a186e7118e)) (q (w 0x119a01fc07711be 0x1c044ba810306da 0x1f6c4408889118e 0xc2c40740dd8ad6) (w 0x406e8b330b36 0x1dc46386810062 0x5cc21f40dd807e 0x161c1d581d10836)))) (q (q (q (w 0x16b4359864f05a2 0x185c320861116be 0x1c0417582f706ae 0x22043248661118e) (w 0xcac00f888d0fb6 0x169a079c825065a 0x1a620b9c3f30b0e 0x2eb40f68477075a)) (q (w 0xcac0798ab91196 0x220441288c70e4a 0x14645328a8b0fb6 0x1d0c3738889111a) (w 0xbdc13e8bb081e7 0x22a4599859b05e6 0x7c0b980f3157e 0x223428c8a8b14ca))) (q (q (w 0x22043ed8b9101ba 0x1b9c379803f1112 0x1d0c46f86810e02 0x42848077118e) (w 0x15ac00d401f8062 0x208c0b880bb10fa 0x6e4118331020e 0x25fc4e281c11661)) (q (w 0x2b9c24e837f08aa 0x6b438d812b01fa 0x25b417b858d0b1e 0x1cc43f982e303f2) (w 0x1c9437387110bc6 0x231c3a185530d02 0x206c3db881f117e 0x14bc00e40318b7e))))))) (q (q (q (q (q (q (w 0xbac2fa823d08ae 0x242400d8331157e 0x231c39985fb0b0a 0x6c01883310b7e) (w 0x600f80770002 0x232405982950515 0xf1c214401b91fa 0xc626b8140803f)) (q (w 0x87a01fc0ef0965 0xa4206ec49712d6 0xc7c03d828104fa 0x1c4347831680f7) (w 0x1c647e864906da 0x21b43c380430ec9 0x3f64fa821e81e7 0x11743ff80ed0791))) (q (q (w 0x1b34360861f0b5e 0xa1c000410791d6 0x40c185470322 0x221c3ff88648283) (w 0x205c19889a882e7 0x31ac0b988c10ffe 0x574543898b09da 0x1b0446387330406)) (q (w 0x21920aec00711d6 0x5ce003820314ae 0x1e9c0e2c41f17d9 0x5040e8c1750caa) (w 0x12aa0e9c0770002 0x22fc5d684ad094a 0x1dfc02188670b7e 0x1ca40e9810715c2)))) (q (q (q (w 0x1ccc392817b0406 0x1c4442786e7118e 0x5740b980070e86 0x41e03b80010282) (w 0x5740838a571075 0x400381410406 0x5fc200410780ee 0x16341ae415d82f6)) (q (w 0x16fc2fd88bf1292 0x154c63581738662 0x4d4570877f0086 0x80c4608c5902ba) (w 0x5040c1817b02fe 0x231c39987250e02 0x1dc3a18711109e 0x41c2058001000e))) (q (q (w 0xcdc3cc8b7682bb 0x154c0b9886683a7 0x205c570877f0086 0x5740e981d1050e) (w 0x1c4442781070816 0x1d0c38087250e66 0x1dc0038203118e 0x40c1817b02fe)) (q (w 0x10c41241078282 0x41a0a0c7570eee 0x1c2406b80010112 0x35e00081831032) (w 0x57605681c50ca9 0x41c00083dd01ad 0x35e2e7821e8003 0x41e33082610135))))) (q (q (q (q (w 0x159421a898b00d5 0x190c37c81f282e7 0xbd417886810b52 0x26c1ed86350e16) (w 0x2f942eb8279120e 0xfec11883530176 0x154417f87531792 0x21a43e388190ac6)) (q (w 0x1ea0e2c191107a 0x200c2aa8853002a 0x216c21781c500f7 0x20643e38869107a) (w 0x157a0e2c00102e6 0x10d41a141d192c2 0x15940e880bb06a6 0x7fa0e8c12b0a66))) (q (q (w 0x6440cc8b750886 0x74440c883d10b6 0x4ac475861f0d9a 0x12542874199838a) (w 0x1fc31a89131156 0xf6c340868900f2 0x204c3dd898b0ef6 0x10d413c88e9107e)) (q (w 0x1d4c2b283530176 0x9e41ed41c58002 0x6441a980bb17ca 0xfc42f882e3038a) (w 0x17a42e78adf043e 0x216a0e2c0010332 0x1f1c434883d00f6 0x7140b9807b9032)))) (q (q (q (w 0x744182878082e7 0x2ec4d280e10be2 0x4ac475861f06a6 0x16f42dc8818838b) (w 0x1d0c38885e903a2 0x6640b981c50256 0x9e42ae41738002 0x1abc34588e88333)) (q (w 0x125445e41c5940a 0x1fc31a8913134a 0xf6c340868900f2 0x262c3bd827911d2) (w 0xdfc1f881c50f76 0xb8c2e78add043e 0x14942a885f10bd2 0x6663a98adf0332))) (q (q (w 0x165c1e38b830c75 0x2f2402c8a9904f2 0x206441e885b0322 0xd4c05d819917ca) (w 0x78a02ccb3d05fe 0x15cc41d898b0456 0x23442458489140a 0x1d0c388884f0d5a)) (q (w 0x187c4d280e701da 0xc2c207812b11d6 0x112a02cc53300b2 0x5cc46740ed9592) (w 0x40b9805900f6 0x204c3d7884880b3 0x6662b2843502e7 0x216c43983310741)))))) (q (q (q (q (q (w 0xd920e2c819107a 0xd4c0ed41d18502 0x206c3db85110db6 0x18d43ed811e83a7) (w 0x2ec13c8b7507f2 0x76e29985d906a6 0x219c1988b2d0971 0x20ea0e9c1d303b6)) (q (w 0x7140cc81d302e6 0x212414c88c282e7 0x192421a86211026 0x205a0cccb810aca) (w 0x31ac26941c5919a 0x74e43387db101e 0x1b4424e86c9098d 0x2514095851101b2))) (q (q (w 0x188a0edc13512c2 0xa0413e80eb05ca 0x59418f8555157e 0xcc40ed87c31002) (w 0x3b60e280ed03a6 0x71407681db1075 0x1640b9807b0332 0x10d440940ed8002)) (q (w 0x66617381d082e7 0xeda040c08103f9 0xcb423541d1889e 0x2f6453c80db0bf2) (w 0xd4c50380bb0ef6 0x231c4d888530d02 0xedc0e8883f0f76 0x74e0b988ce83a3)))) (q (q (q (w 0x74a0e8c1d10001 0x7460e8812b12c2 0x1f0c42e809d1075 0x644264409d83a2) (w 0x4d4035409d813a 0x76e2b288ce83a3 0x39c2b98aeb0ff9 0x3bc53088a70946)) (q (w 0x54095884f08b6 0x26c4429813503a2 0x1b3438881d303b6 0x1ec04e88eb0e86) (w 0x11241db407b813a 0x166c2d285dc813b 0x1eec1a980bb00b6 0x1ec04e883f1026))) (q (q (w 0x21e415f888c813b 0x76e486888883a3 0x231c38083611151 0x70422a8b0283db) (w 0x2c742a6849901b2 0xb7a0f7c5610732 0x115455a41f395ca 0x282c29d41f98a96)) (q (w 0x66c0d087cf0dd6 0x7f63a186e70c36 0x74c04987930a89 0x53e04e807b029e) (w 0x74e232848100a1 0x74c50a8561043d 0x85623487b483a7 0x6843e989430fb5))))) (q (q (q (q (w 0x8bc4244223833a 0x53c115c7931026 0x9b6117880e84d7 0x6160f5819b0309) (w 0xb62137c4cd0ead 0xa6433a812d030a 0x9fe0778408830b 0x196401580230239)) (q (w 0x3044c740238a9e 0xd2c4f78a2102f2 0x5bc177813f072a 0x1e7a015c0c307ca) (w 0x8d41f640c18f32 0x101c072819d008e 0x5a4061c01502ca 0x5e65768a5a823b))) (q (q (w 0x3ac07284bb071d 0xa4c3ee428781de 0x1f3416c807f0536 0x1f72145c7430c36) (w 0xa6c1498309071a 0xb6452d82958aae 0x207c40d81cb1522 0x1b9c30d88210ff2)) (q (w 0x184c5ac42a18e86 0x141c4a8804b0466 0xace07280eb02c6 0x87c1c9802d01f9) (w 0x205c3ff881281fb 0x28c215acacb103e 0x118c3ab42c588b6 0x5cc0e242d5902e)))) (q (q (q (w 0xbc623487ca82e7 0x2820dfc1bf0b75 0x1c442dd84551766 0x160c2bf42f38e86) (w 0x88611080ba85eb 0x8b204bc251012d 0x9441aa422d84a2 0x99613280ba85ef)) (q (w 0x2ea133c2670175 0x98c05d426984d2 0xbe61288b1684c7 0x262217fc8b30175) (w 0x94432c430384a2 0xc465b880ba8613 0x13c218bc2511725 0x9440fb432384a2))) (q (q (w 0x7ee12881fa83ef 0x2ea19bc73f0175 0x2d5405d41d783ae 0x29e12880a68677) (w 0x2ea0eec1dd0175 0x25405d43538f62 0x8e1288022812b 0xd9a05dc0070405)) (q (w 0x35c2f6420388b6 0xd2128c56101af 0x16cc07e43558dba 0x17b43978b7881fb) (w 0x99c2c0435d8be2 0x87c1e583e50cbe 0xd8628e8a410b66 0xc9453e81cf0be5))))))))) (q (q (q (q (q (q (q (q (w 0x239440f836d0a3e 0x1a40cd86490cde 0x102c324866f17a6 0x197400c808c80d3) (w 0x13ac40b812f08b6 0x3bc090804500de 0x1edc40c851f064a 0x192447288c70da2)) (q (w 0x23616380350816 0x188c16085910a55 0x189c0c8884f02b2 0x66c00b84eb0fd6) (w 0x484022812d00de 0x147c19280ef041e 0x4be16380350816 0x1a417382e5011a))) (q (q (w 0x1c3c1638361006a 0x2394463870111be 0xb0600086490cde 0xc21b2c14f1031) (w 0x1ec1b3c093029e 0x7fa160c2c106ca 0xc40c841ff829e 0x2ec0c180ef03c2)) (q (w 0xb04334814b006e 0xb0603f87fa8063 0xa5c0ce80f10ff5 0xd960e588e705b2) (w 0x87a1b5c25b10d9 0x1dc21bac3cb0b66 0x207c4a888e7008e 0x1f3c38343778f6e)))) (q (q (q (w 0xddc14c832d06ca 0x166c0cc8111055e 0x1984463868104f2 0x1d0c38886490cde) (w 0x14a429185b686cb 0x1be40fe86428707 0x9041fb889306ee 0x15445b685a90a4e)) (q (w 0x231c38085f5122e 0xabc13c86490cc2 0x1a042cd81990222 0x3c430441fd918e) (w 0x7f62b581fc870b 0xf421c5c0010062 0x67411a821b0166 0xb4c16b8047002a))) (q (q (w 0x72c4a888e70dd6 0xcac0e18706871b 0x1f3c14c832d0dd6 0x9e44ff838d103e) (w 0x81c504857a8727 0x1c1a1ccc27911ce 0xa641d0c3190412 0xb941cc881f0f9e)) (q (w 0xe4c171835905ce 0x1c0434085f50ad6 0x18843378661118e 0x1d0c388884f0c92) (w 0x1474191838b000e 0xed600085d90062 0xe3613c838d13fd 0x204c53182f514ed))))) (q (q (q (q (w 0xe1430842f59032 0xa5c104838305b2 0xb9c17282f50532 0x11c0ce8207071a) (w 0x15ac0e5895111ce 0xe82023c2790a3a 0xe4c1ac82e705ca 0x207c3e788750532)) (q (w 0x42ec856b008e 0x1c0434080bb0bea 0x18843378661118e 0x1c4447586ad0c92) (w 0xed41c580310e86 0x135c07789908063 0x1a417487770326 0xd413d864911ca))) (q (q (w 0xc4163800106c2 0x135c39e879e808f 0x7c4454832f09da 0x239414c838300d2) (w 0x1d0c38886490c42 0xb1c1b08035008e 0x11e01880010ad6 0x37c01784d71321)) (q (w 0x1a62fa81410eae 0x204c0348437049d 0x152c56785e880d3 0x127422a864b0b7a) (w 0xd74171867501b2 0x239401880690532 0x23ac35686490cde 0x11c00087430e22)))) (q (q (q (w 0x3bc26b82b480d3 0x1a401a80470062 0x66c0484047858e 0xc94107851f002e) (w 0x7c4454832d0123 0x19bc472803f05ca 0xa641c186490c42 0xfc17387430e22)) (q (w 0xb1c0348035008e 0xfe01880530ad6 0x166c0cc82e506ed 0x1a0440d811104f2) (w 0x11e3248661118e 0xfe00081fd007d 0xc601f80530061 0xa5c16c80150c11))) (q (q (w 0x1c1c30881cb12a2 0x22c18c819d0412 0xe4c1ac82e705ca 0xa641c180bb04f2) (w 0x3742388814807f 0x25417f835b038a 0xdb43cb83390eae 0x1edc51b86191572)) (q (w 0x231c34088251036 0x10f421c808680d3 0x11427581c5102e 0x1f3447e806f0242) (w 0x1edc2b582cd039e 0x2c42043c40b103e 0x115429e864b0aa2 0x36424f849d06fe)))))) (q (q (q (q (q (w 0x1b9c324866f05b2 0x11c425f40958e86 0x10e417f80dd151a 0x71416a88170876) (w 0x23f4037812109d6 0x21c04a82cb0f9a 0x121c03482e305d2 0x206c2ec826b011a)) (q (w 0xc447589131032 0x472034c81f0002 0xcac075861105a2 0x186455c84b30472) (w 0x1c441c1864911ca 0x23f2043c2990e86 0x184416681cf05a2 0x4bc454832d012a))) (q (q (w 0x21c17182e503e2 0x21cc444826b0332 0x1c441c182bf0fb6 0x1c04472866f0c42) (w 0x231c32487430d02 0xa6401880010ad6 0x1fc148406980d2 0xcb43ed8c4f00f2)) (q (w 0x1a045ec81710332 0x23632488e5118e 0x72c04ac0950069 0x5c4171888906ca) (w 0xe0c2ec82c70222 0x37e14c87430e22 0x11a08ec0470062 0x42b5806901be)))) (q (q (q (w 0xc042a340478062 0x160c10e40698176 0x1b448682070af6 0x147401880370532) (w 0x117c0df4047808e 0xf2c08041938dc2 0x1ddc174836c837f 0x73e60687990eae)) (q (w 0x6fc01a80ef13d6 0x14741638371102e 0x4475861f008e 0x13d408041bf8062) (w 0x65c3ab41fd8a2a 0x289c45487770506 0x7f4104c41d12ea 0x11c01881bf1026))) (q (q (w 0x30c47e41bf8002 0xe0c15f8c4f18d6 0x19243a188e50e22 0x15ac1b880c38532) (w 0x7f60df851d0062 0xc7c3d6828308cd 0xafc3ed88490126 0x7f43a187110706)) (q (w 0xc42b581bf0532 0x5fc13741bf808e 0x6520a1c16f0286 0xfba0cac0bb18d6) (w 0xcc407d81fd82de 0xada11cc143032a 0x59407d84cd026a 0xf7407dc1950662))))) (q (q (q (q (w 0x5bc02380310286 0x408e81bf0063 0x22c30440478ad6 0x26dc16c829701e2) (w 0xc601880468117 0x11e27581bd13dd 0x8fa08ec51f0242 0x247c461416585d2)) (q (w 0xb1440b41bd8e7a 0x13cc47541bf9032 0x106211fc81708b6 0xa643a187110706) (w 0xba40718288849f 0xba436b8bda81c7 0x9be46386810f1a 0xcfc2988a270eed))) (q (q (w 0x2c9c4fc87a50eae 0x192447280ef0102 0x13043db88eb0d82 0xa5e07784f88513) (w 0xe6a092c1250061 0xcb419581e90336 0x19bc55f8ab90dd6 0x1d0c38883830c92)) (q (w 0xe0448041e98532 0xcc4345866f0c42 0x7fc30f811c856b 0x7fe2b582c71682) (w 0x7fa04fc0d5013d 0x7cc06ac03505ee 0x7ce16381250062 0x53e01886dd029d)))) (q (q (q (w 0x205c15584a30451 0x2ae40ac87b71036 0xc429981e90c32 0x53c163803501de) (w 0xb1c17b81f302b3 0xd0c097881683ff 0x102c380866f0e22 0x231c32487430c3e)) (q (w 0x14cc1638b4101da 0xb9c0a7812f8062 0xbdc0ff81f305ca 0x7bc16f414f858e) (w 0x7be28b8031024a 0x53c0f782c701a9 0xc436e80ec81ab 0x173c23d805081db))) (q (q (w 0x662028cadf043e 0x4be463812f0d02 0x4ba0a7c2510be1 0xbdc076815905ca) (w 0x27a06ac0d5058e 0x75c19d8bc9181e 0x27e0188125058e 0xe5432f82690a99)) (q (w 0x155441e82df0ac2 0x27c0f7803501de 0xb1c092803105ee 0x35443487c71032) (w 0xcec6078bc8813f 0x1e04018812503ae 0x206414c819102ca 0xd422d8714825f))))))) (q (q (q (q (q (q (w 0x216c097851701da 0x35440c8299013e 0xd3204fc2c705ee 0x60c04f40d5857a) (w 0x5666078a52825f 0x1c442db818b1269 0xbdc19d41658e86 0xb1c0ac8a671792)) (q (w 0x4bc04f8031024a 0x62e487809e82b3 0x5640c582fd10b5 0x27c05d812f1032) (w 0x68c578828c813f 0x5662b0828c825f 0x299c09785d10bd2 0xcec0ac82f8825f))) (q (q (w 0x27a097c12f0366 0x16f40b2415989ae 0xd414685610bd2 0x27c097851700a2) (w 0x5641638031024a 0x1a1a028c09f09d2 0xb8c1778ac3112e 0xdfc02883710bda)) (q (w 0x23ac35688c70d02 0x2c8c5a7409f824a 0x5bc00388f90f7e 0x20e410f85d3013e) (w 0x11042a4854f15e2 0x75c1328263078e 0xffc2ce83170af2 0xc4028812506e2)))) (q (q (q (w 0x1154268409f9132 0xa6420385bb0242 0x7b2097c7430e22 0xdc08e415984f2) (w 0x81c097811d9032 0x192447283e50afa 0x68e01b849a8317 0x93c15f879310e5)) (q (w 0xa641c180510ad6 0x6ce3a187110346 0x145c1038577025d 0xf94116857c83af) (w 0x30ac2f641ed804a 0x1efc2db85bd0fe2 0x62c0d181b30532 0x74c01a859d0a2e))) (q (q (w 0xb1c0188051013e 0xbdc09287430e22 0x15042b6418b858e 0xbfc133815083a7) (w 0x5460c583df0afa 0x6ca0ebc1d70935 0x62c0a884e10cd2 0x75a0a8c18b080a)) (q (w 0x81c09782ef030e 0x27c28b857d03da 0x5440c583df06e6 0x30a04fc18b080a) (w 0x546028812f8ad6 0xd6c229418780d2 0x15842a084210852 0x120c0b285bd0bde))))) (q (q (q (q (w 0x15e42be87770a2e 0x6fc22d83c709ee 0x1b040c38819102e 0x1442ce809f11d6) (w 0x49401886dd006a 0x116c0c04187858e 0x20620c0c86701de 0x144097817382e6)) (q (w 0x62e0c3809f025f 0x62c0d1809f00d1 0x1cc3f44187830e 0x6b413f84fb02d6) (w 0x1a2c4728363067a 0xa0c36d82e505ce 0x1d5c16a843d031e 0x206c40c8825102e))) (q (q (w 0xbfc0a880310f6e 0x23e4028809f030e 0x21ca039c18705fe 0xafc0f887db023e) (w 0x7a431087110706 0x231c3248743049e 0x1a40d1411f8532 0x1a604f8073025e)) (q (w 0xb1c40b80ed0685 0x232039c0310a66 0x1443a187110706 0x102c039808d8532) (w 0x6641728afe80e7 0xe0c3ed81110b36 0xd4403940ed8532 0x3b60b880ec80e7)))) (q (q (q (w 0xc4299856b02e6 0x231c34080510bb2 0x49403987430e22 0x1a604f806906a2) (w 0x1eb204fc6ef0239 0x11c077813f0c6e 0x42439d4047843a 0x21cc19880ef0bfe)) (q (w 0x27c14c804710d2 0x160c36e81b1006a 0x941f2857d06a6 0x144018856b058e) (w 0x205a023c0690442 0xc429982c707d6 0x54204fc0470816 0x2c2023c09f008e))) (q (q (w 0x194c1d98bf70bee 0x184438086610e22 0xb9c46386490e86 0x44413c859b05ca) (w 0x15ac3db881b104a 0x4942ec80310a66 0x1c44076409f80a2 0x27c46387430d02)) (q (w 0x11c03983230a2e 0x4942ec85330ad6 0x1a411880510062 0x10d40ac811e808f) (w 0x47a039c7db1092 0xbb4439409f8ad6 0x27c24d40b190d2 0x14402385330bb2)))))) (q (q (q (q (q (w 0x1cc0b88031024a 0x14cc2b5849b0162 0x14401881250bb2 0xf043344047808e) (w 0x1ce018804711f2 0x83c53e81eb0cf9 0x2ec2b582190ca6 0x27e43487c70532)) (q (w 0xb9c03086170325 0x1c4404f89ff05ca 0x12c340866f0c42 0x231c32487431192) (w 0x21cc41e8331121a 0xa640c187c710d2 0x144299856b006e 0x11c05d80690462))) (q (q (w 0x11a030c0730062 0x1e5a023c06106a2 0x17b43cc85bd1246 0x49417182e90eee) (w 0x184237842c80c3 0x144412802101de 0xd419a881708b6 0xc409280470dba)) (q (w 0xc443b54061858e 0x219c0c08105078e 0x17642b587db1102 0xcd436e803500a2) (w 0xb1c0188125008e 0x3043bf406980c2 0x1a407181bd052e 0x11c19a86dd006a)))) (q (q (q (w 0x18414c82c70062 0x11c19a808c80d3 0x8e403080690062 0xc4023833500a2) (w 0x1ddc298875680c3 0x25d44548a270506 0xe0c0f8406989b2 0x7a445486210e22)) (q (w 0x25d414c86490e86 0x14cc2b5806909b2 0x1a602380510062 0x1fda009c0130c7d) (w 0x13344ba89910d1e 0x1ab408580130eae 0x1a04314873311ca 0x231c32488eb0412))) (q (q (w 0x206c41288171026 0x14401885330f6e 0x15ac0618061008e 0xb1c17b806900a2) (w 0xf740b780fa8027 0x14400980470286 0x1f941cf802c8027 0xd6c44f8100805b)) (q (w 0x28e410083c70eae 0x1ee42348445104a 0x1c0459c88211032 0x4c46f86f3118e) (w 0x6ba018c02d004a 0x11e009845508d2 0x146493822f1251 0xbc40e8859f04dd))))) (q (q (q (q (w 0xc4023844500a2 0x940008013005a 0xcdc1728a508063 0x2842b782070b12) (w 0x484022837d078e 0x3bc192851f00de 0x206c59c88210332 0x192447288c70d02)) (q (w 0xd400988df0de6 0x29f2023c2c70062 0x192433788af05c6 0x1865ad839680a3) (w 0xb8c2138b2b0be1 0xd41928a7d00de 0x87c0288061058e 0x19bc47284df09b6))) (q (q (w 0xc401a80010c92 0x1460238299058e 0x6141e3820d138d 0x4c400b860b0522) (w 0xc9428f820f00de 0x192433788e501de 0xb1c01a88df0de6 0x1d0c38882990706)) (q (w 0x1a0411181d10332 0x29437f4069918e 0xb9438c82910a32 0x29f41688131030a) (w 0x239407783250a3e 0x237c37986490cde 0x1d0c38882990706 0x1a04111819900e7)))) (q (q (q (w 0x1a2046c1d1118e 0x11c028808d0022 0x4c1638031006a 0x68a008c0010bb2) (w 0x874439403186ce 0xc4009822b0dc6 0x2ae2008c0110346 0xa4c22c8abf0452)) (q (w 0x23642db89350592 0x2b742a5837f0b7a 0x1c441ba83cb06f2 0x207c40d87b70e86) (w 0x205c00988211672 0x1fa438f85cc8063 0xa4c53a847701a2 0x116c0b283250a3e))) (q (q (w 0x17d4018803507ae 0x1b0432488e5058e 0x17643a1871111d6 0x208459c881f0f6e) (w 0x2c62018c8170026 0xb540e28a3906b6 0x208440c8031104a 0x1bcc46386d11672)) (q (w 0x44000801311be 0x218c09a81488063 0xa641c187d3010e 0x16da023c7430e22) (w 0x1c4414c85190486 0x3ac19940518e86 0x23d4203807101ca 0x14443088c11156)))))))) (q (q (q (q (w 0xa641c1864911ca 0x66402387430e22 0x1a600988c70d02 0x2b8c3e184c3080d) (w 0x11c034819d0ae6 0x1c4446386810332 0x4c46f86f30e86 0x21b4028886e808f)) (q (w 0x4c20583cb008e 0x66c0398862808f 0xc94107873d002e 0xb1c0cc8047006a) (w 0x19bc47288c70d02 0x42ec80130c92 0x4403d80310022 0x1d6409881e08023))) (q (q (w 0x19bc077820f0336 0x29414c80bb0c92 0x117c2db88df0de6 0x1d0c38885190b76) (w 0x224018c0bb0532 0xdc28c8c470a8e 0x4405d847f0052 0x4600987430e22)) (q (w 0x5e2023c167110d 0x23f401a80d9059e 0x192447282c70a3e 0x135c00840698026) (w 0x1ee19c8b3680e3 0x22a4172827d14a1 0x28e4027807b157e 0x6640388825170a)))) (q (q (q (w 0x206c40f8b391042 0x237c37988c70d02 0x107c39c404f8026 0xc7c2aa87a9096a) (w 0x1e9a03dc8450126 0xba404987870f32 0x24401a408783d2 0x3dc05285c7039a)) (q (w 0x19bc47282c704de 0xe0c46f86f30c92 0xa643a187110b6e 0x2afc58f81e48113) (w 0xb1c3cc853112ea 0x66404488c70d02 0x16dc2de88c70d02 0xa643a187110a32))) (q (w 0x1c40e88011010e 0x1e2a044c04f0026 0x11c171855506ba 0x68428c81e91086) (w 0x1c4414c8383058e 0x34403940478e86 0x23632488e5064a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(1,70730683825116388485349511),(3,1761313),(4,1116992772810154017),(5,15101190177),(6,54710497992602620552970380),(7,657604719695413264),(8,1035951072080224302),(9,15772106807),(13,264949393766436767773455810586),(14,123707273224246),(15,113812742193227),(16,1121523315909451977),(17,571996609764393329138481700911),(18,14698537099),(19,136903090692231),(20,126458870415393),(21,581901642195339221187691700257),(22,14430101639),(23,15100780689),(24,4612167960216325251105),(26,14362787926),(27,123157785034785),(30,175925820325917),(31,276896103710351863370182180962819162804752978960310305),(32,138553565610017),(33,139103321661585),(35,569514681699034200432332619808),(36,20605468088768029398858218124899270688),(38,58830448975883),(39,69521315139446882548695072),(40,75264118674063328778084407),(41,16980385825),(42,64080706283422559432220811),(43,58830852251686),(44,76473081495313526237380640),(45,450385803542265870),(46,127248593081333383692738582),(47,3984960645111929495594),(48,936862535436525614),(49,954876934013198478),(51,1135036308512653446),(52,69520097077875615878873114),(53,118203607154714),(54,138553498501153),(56,9335088449620334272558),(57,19940590370020729343136987556291543046),(59,16644890810),(61,4746640982535760170616792350474272),(62,2150183033501095941553142800908315),(64,1288072927828508679),(65,122414291183444772698456086),(67,569520427786039695461704908832),(68,69521315234092843467653152),(69,28685426659202458371493434346725726504663029956642),(70,19940590409643273228620947042546761760),(73,32439284269085),(74,616549756866900410716387688486),(75,648596970684858415),(77,130869909538296972991266830),(78,1008919578712399904),(80,58830449360938),(81,8264934056631018258465),(83,579418808837617502599097942063),(84,56826413423925238221193362),(85,128653330300961),(86,123709756244001),(93,704545),(94,68727597785148),(98,70730425426523139070091278),(100,16617195852106399555694371816974925830),(101,50029926727699),(102,1040445326866129038),(104,58830784421895),(105,1360118426701742121),(106,139104932954293),(107,1139547608614240440),(110,7933054828629254611086),(111,5111783783779882360262204372410400),(121,9335088385292863995920),(126,9335174024062515667148),(127,118211795673235),(129,7464233779847474707332663710523426),(131,15975330754186642194446),(134,1396146123604934675),(135,2150183023828508648882609380917277),(136,3758481440),(137,12618554831197564493894),(138,55616380669045303061651592),(139,3367551376800415157656411500290138221190660130),(140,6789226065828391362707),(141,55315034689386229911437448),(149,14362820694),(155,14942272559708702466054),(156,145657968880994446161760532878444728565770),(157,222846737750257574251306500102),(160,8301872570873602572304),(161,123707540848673),(167,1139547610426212536),(169,123708950913169),(170,1139547610627408053),(171,9150639022733335134295),(174,1035951624051015713),(176,24696889392),(180,157232310468622),(182,10551947481162623344662),(184,68723436544032),(187,247603725516224686323537100806),(190,123159127375905),(194,6287799534733717237344043440095238),(196,12214255649),(198,12415533088),(200,1008926175781453851),(202,76170370253875479742701601),(204,175925551767584),(207,12987516734273277575200),(209,123159128260666),(210,94018043199622),(211,98968060395688),(212,124804368777350),(213,13578425000093626638381),(214,14905419600110310195234),(219,56628540203025),(221,1008886590141939745),(227,14026547232),(231,8301967180557281869879),(232,76170960189362133862301728),(233,1135044010799030471),(234,411099983824577139094696388581190034382892),(236,13892812833),(237,9298194897142962077738),(238,1040455772629164078),(241,17614238563213073692367610128231448582),(244,3763401534204780331040),(251,1035925232282550319),(252,13651712137310282252386),(253,126455045496879),(254,123708950945825),(256,1657393389530521617),(257,9186888424105894625302),(258,12765628834200420999227),(260,623989788740098899834797744160),(263,1396163717200535590),(266,66196621674212228617781302),(267,9774940824157369249809953751065154881345405730826),(269,10994736881380184383498),(271,14228750536),(273,16913350691),(275,16949685427405916440410709178099908618),(285,1121523314298642585),(286,477413999382888477),(287,981886979187228730),(290,1121516168144158866),(292,3624255521),(293,1135036313881780394),(294,16913375373),(301,569518311243518187068040265760),(304,166029410197518),(309,1008919578711695392),(310,9297978721612069257248),(312,289708195437664667596891717671),(314,8080637785666252587147),(315,15975330753636013965329),(317,139103322103968),(322,265742617403465750),(323,23576710133417695477161994),(324,37388979689705435397356129125424095264),(325,2170465432223050018738192322396182),(326,16980385992),(330,17780554351677507673814890890219872294),(335,143617366974359995321851920390),(336,579425458483194308215118880790),(337,1515537),(338,102266662445202),(344,136351656902713),(345,262474420308425731350481559575),(346,15975443350225244577839),(347,1135026965348221018),(352,411077715827796721407849408258558233034767),(353,1121522764475728040),(365,58830784905258),(366,32438814507037),(367,16980336840),(375,14698479773),(377,8080367517457847828522),(379,12483739695),(385,8670987639222432776239),(387,1139547610493132953),(388,8523413684433464639535),(389,1499182),(394,16980181149),(397,3357699275819103510550),(398,12766128785990827458588),(401,8670987648569691291695),(402,1288077325875019790),(410,1058472921126363343),(416,2515266397298923014271456770277404),(417,4543799557759496958653334488203296),(421,1040445326933696657),(422,139104932528309),(426,127007486034006),(429,113809185431598),(431,2535600814590652685734022853492770),(432,76473745627646373356232750),(434,38219077714048011985206205643632271392),(436,47834259308599),(437,569520125960773473037858750496),(438,458769),(439,62871780058454819286024214),(440,1135036313882026191),(442,76473745605121778149613772),(445,16980336853),(449,24831107122),(454,792375328035974368406157058095),(455,12027664488512367419398),(456,12027736552154121953286),(457,33800793904509212887382192755900763537167381618735),(460,7464674525191846344338614927155247),(462,563008781253206042),(466,166037463359530),(467,569517102945257196904988704902),(468,8523382164185217736849),(473,7464223872398003729398358012690466),(476,38385657297646408386069731431332200480),(477,166029410254883),(478,123709286916241),(482,3959767069),(485,119861197529289),(487,1558295504352829451),(489,12175256455500821782538),(491,13651072556336153288754),(494,15101288481),(511,1135036313881641130),(513,792357796619918102712984354848),(516,127007486066774),(522,6789226065828122861703),(525,43433863675930),(527,123705595469969),(536,837770145669005344),(544,98967590625448),(546,1139531116678103247),(552,117112015798416),(555,138555109376028),(558,104584702257691367991533587),(563,1135030811692597264),(566,817072465820229513076214489098),(572,37783396465973088802471970),(574,1062978718434410635),(575,128657893703713),(577,1121498023584948377),(578,9298167921727169224736),(583,8486430115488344629263),(584,1540279456911474710),(585,1135009371148189728),(587,116562259992721),(589,1008919578711375904),(592,1058460275534078091),(595,252569087823042508302863040534),(599,1711502556964683836),(604,175934141857824),(610,190221619183690),(613,1558295504352788506),(614,123705796829329),(615,1121522765482352793),(618,76167713706561581011558432),(626,170158133145881779647278034333760393199622),(629,1058466322848104590),(639,1135033560404377661),(640,10470228001),(641,3948067150369521066031),(645,450403396600741920),(646,1058459725644046478),(653,1917155),(654,1884387),(655,1288077325875019802),(661,202317388062737),(674,1139531116073041948),(675,123159932780577),(677,136905574105288),(682,30226060341671992343396374),(684,767597786022712930382746411058),(687,927843781712404512),(691,1049465171444301974),(694,16913473768),(716,1058458625931321514),(717,4026916896),(719,8389484603),(729,139104932905173),(746,9335169522660099391660),(749,1058460275534569670),(751,8671005660219421368459),(754,500916415749494544845073526282705728561186),(757,13577925168710212747312),(764,25841274978329),(769,17614238563213073692367610128231489542),(771,424),(772,1751918947952836614),(773,8486466158039661658246),(774,1769933346462318598),(775,1787947744971800582),(776,14315123789751604543522),(777,1823976541990764550),(779,15089887040847405711394),(781,3449143),(783,3514655),(784,3547451),(787,193132550029904561722414415878),(792,1117005969499742240),(796,2028466291749552971558727704526862),(798,1117015865104793657),(802,14794739135668052885538),(804,432),(805,7785300018),(809,3186987),(810,126453501706273),(814,47834259308566),(815,1058466322848489614),(816,3547439),(817,203421664428114),(820,15033663521),(821,1558304301049831450),(822,127008023109782),(823,3547447),(827,1121520016501768337),(829,13208332681418425950255),(831,247724370401951767),(837,3547457),(838,30790016974870),(839,1751930493898776586),(840,50032745381907),(841,10201727009),(843,1824012830304206920),(847,3318087),(856,247617025176164644919093821456),(859,481918149437308975),(860,208915598876779),(861,819698566112337952),(864,3514711),(866,166029410222094),(870,3514715),(871,12766128801387346362446),(873,8486322008206566809616),(874,1558357078010716186),(878,15503909071),(883,3449191),(885,1396148323836420134),(888,265738768240222222),(889,3416427),(890,3481963),(895,112443752373287389384572978),(898,13208413751161735798863),(899,503638508511075218679651362702857299361826),(900,136354475212833),(903,3416435),(904,3449203),(910,120906233110589793607516210),(916,1612415116274950179),(918,1135043459364593742),(920,563016481660305512),(928,8389558380),(929,420),(930,2028456387322359838346022978994186),(941,113259361722383),(942,8634112177562647789606),(953,936862531476611143),(958,916146359718113035518801985586),(962,13355924651156800397354),(972,123708950945945),(988,837749804301860922),(990,118207903088787),(991,15033630753),(994,981864992377716826),(996,166029410254886),(998,2147663886),(1006,264949393471234821048244518918),(1009,1747451636638908488),(1010,118211392749703),(1012,1824007879146037254),(1015,255045873156951779398740230154),(1016,136904701190297),(1018,1657393389530382383),(1021,411077715827796721407849408258558233034758),(1023,12618036867212570648598),(1027,1823983689890152463),(1032,911161652310393251677830774818),(1038,450385803542265873),(1044,265738769448304654),(1063,203424282624101),(1089,10994750418568285085706),(1097,13429788191944845393964),(1103,113813011112078),(1104,166029410254865),(1106,1117019166458323040),(1108,4026925088),(1111,136903225057464),(1112,1121523315976560841),(1117,1585333595798167584),(1123,413),(1124,32989308665882),(1126,53332421509152),(1127,6510215200),(1131,3481959),(1132,58830784872486),(1135,416),(1136,66527366348848),(1138,3547423),(1139,11142297321521979711530),(1140,175925618925600),(1141,428),(1142,139104932765880),(1148,15033565217),(1150,2147696662),(1156,68723436552224),(1159,16980336673),(1161,3514721),(1168,8264992611671437213754),(1176,68726658236496),(1178,7785431122),(1180,3481903),(1184,66524144861216),(1191,26391433527334),(1192,463901001410535438),(1196,9150593984536427307062),(1197,3416445),(1200,436899197472956448),(1201,16913375404),(1204,3416411),(1210,138550948626493),(1212,1035930179346415677),(1214,66524144853024),(1216,708172432675303137889025908768),(1218,8389558379),(1224,10552519497145680920598),(1225,8389558349),(1229,3481969),(1232,1040445877024596103),(1238,8486484158686758821927),(1240,50031738748950),(1248,1117021357562339383),(1249,1441220603456782365),(1250,1666400589724663858),(1252,208915598762043),(1256,129207784136843),(1258,129207784038539),(1259,96723216208173269390852128),(1260,1058470171944542378),(1262,8634058060696819982379),(1263,936862535235256395),(1268,11031603344631304355874),(1272,208915598762044),(1273,1035927976699158551),(1276,1288072926284922897),(1279,175925887434799),(1281,226505905512480),(1288,1058466323049431179),(1289,1914056233065988110),(1292,15101173920),(1296,1058466322915647686),(1297,819734300642893839),(1300,15638077488),(1301,1745010702),(1303,58829979705423),(1304,53332421525578),(1306,8389484604),(1308,1630371791766306890),(1309,1139539912234213546),(1312,1139539913509298381),(1313,1657384043413250121),(1316,9150593986729276547159),(1317,136902688170168),(1318,14315123789751940145186),(1319,481917599077490714),(1320,247605539200129040543652315146),(1321,16979787809),(1322,1441220603389673501),(1323,6107619354),(1330,1612355193965133894),(1334,1139534414206156858),(1335,936862535503691847),(1336,13208350699117684908079),(1338,1540279456911474743),(1342,1396163716999209010),(1343,819754099772031030),(1346,1441182120482701337),(1347,119859250954267),(1349,1612355194233610278),(1350,53332421574688),(1352,886435798775119776134115835951),(1354,927827290380279867),(1362,136905573720217),(1366,1135036313881903306),(1367,29922832695026112912244742),(1368,9187577553474702426318),(1371,1441220604195110944),(1372,3758489632),(1374,481917599413035034),(1375,4026990624),(1387,50033685356566),(1389,113260167282721),(1392,119856431841313),(1394,1121523315976626377),(1396,1378133375638200343),(1401,1288072927291588630),(1402,1531950),(1403,1693422187489067064),(1404,981886985562406939),(1411,202317387915281),(1414,202324166148144),(1417,202317387923503),(1421,8486511180284925698087),(1423,16712106041),(1424,13651631037323959394354),(1427,188022327394323),(1429,1049465171377447046),(1434,1612345298024603689),(1436,1053968769124950074),(1437,127008761233513),(1439,1053968768856514614),(1442,202317388120111),(1446,1139547061005811892),(1447,8523413693231168536710),(1449,1139539913509134509),(1451,91277847448039477437923375),(1455,1657391190574424112),(1460,1558295504688332859),(1462,6979977264),(1463,1058466322915647630),(1467,136349643374625),(1474,68726658228266),(1475,927841582420713487),(1480,1135043460975263849),(1483,1117021365884239977),(1491,124806650757288),(1502,8486430115490425069607),(1512,9150620988537844391975),(1513,1396163716999208998),(1516,175925887361056),(1522,1008919572671488015),(1523,136905573703833),(1526,126454038577185),(1531,747805852612901954708832616486),(1542,123708950945937),(1547,7416419864085382987921),(1565,136901345615989),(1566,1053955570891857998),(1568,1117005969499996217),(1570,7859141725703172726934),(1575,86447494243346117275418638),(1584,1135035762783133774),(1586,8671005666816961405067),(1589,1135026965348057115),(1592,9298212957725321977899),(1603,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc94107801700e5 0x88c0cc8ab1006a 0x23944638681058e 0x16ec22a86490cde) (w 0x74402385b70b7a 0x176414c87430e22 0x1c402780130002 0xf2c2a5404f8112)) (q (w 0x16dc1eb85bd006a 0x1a40e78a8680e3 0x1c44163800100e2 0x208459c881f0e86) (w 0x4402788170026 0x136026866a80d3 0x16dc23a8461042e 0x1c4447586cd0b76))) (q (q (w 0x15bc2c385890e86 0x1ce46f86f3079a 0x1cc149804d14a1 0x1e141e6856f0b12) (w 0x23ac36680691026 0x207c40d88df0de6 0x13c40b88211672 0x4c46386810332)) (q (w 0x24c27687a8809b 0x1a6008804d0026 0x23401a83cb00a1 0x231c34082c70332) (w 0x403887c30bb2 0xb1c04380690a32 0x13c00887430e22 0x1e7a028c04d0532)))) (q (q (q (w 0x1c415b8093181a 0x1c4404385190002 0x13c14c81d10e86 0x4c02882c70022) (w 0x1f4c03d4051809a 0x3bc394855480d3 0x1b9c16380350efa 0x1d0c38882990706)) (q (w 0x11542de80011562 0x1a402385bb0b6e 0x1d0c38882990706 0x44027804d00a2) (w 0x5bc13d40478026 0x11c0298010809b 0x11c0a18010809f 0x5fc266876680a3))) (q (q (w 0x119a034c16f0156 0x5740bf80ad0062 0x13c028801100d2 0x2182038c013008e) (w 0x6540348a2f0062 0x2c14c877d0176 0x1d0c3888011009e 0x11c038800700a2)) (q (w 0xa6c38e40118026 0x8d406887dd0c8a 0x2f6417286c50f92 0x4440e585530aae) (w 0x207c59c8a911042 0x1a0416387b71036 0x1b9c3248661118e 0x4400987430e22))))) (q (q (q (q (w 0x72c17180948063 0xb1c442839306ca 0xe0c33788c70d02 0x4401887110532) (w 0x4c32486610e86 0x444be888b0bb2 0xd5c37540478026 0xa6435b81cb16ae)) (q (w 0x4dc27189ac809f 0x6643e481ad0392 0xcac196804f12f2 0x84455e86b70776) (w 0xc414c8383008e 0x19844638681058e 0x1d0c38886490cde 0x24d2018c5f50022))) (q (q (w 0x12343ee85bb055a 0x155c07880e90f92 0x208415081cb0cf6 0x206c40f8b391522) (w 0x1b9c3248661058e 0x4400987430e22 0xfc175838c808f 0x19844638681110a)) (q (w 0x1c4432486210cde 0x17d400880130e86 0xfe01880bb008e 0x84402789f30509) (w 0xc405d8047007e 0x19243378661058e 0x108c40940318022 0xf1c209842b00de)))) (q (q (q (w 0x28e43fa86c506fe 0x208441281cb0cf6 0x231c380881f1672 0x1d0c37386490cc2) (w 0x4400988df0de6 0x37c201403f8062 0x4c4638681058e 0x11e01f80310022)) (q (w 0xa64108804f03b5 0x72c04580ba809f 0x221402382b50662 0xe0c02787d3111a) (w 0x44018803f0532 0x198433786210e22 0x4600986490e86 0xc609880170309))) (q (q (w 0x83c07783250a3e 0x11e03b8010807f 0x13e00886dd0935 0x22c425382df102d) (w 0x146c24d80ef0816 0x1edc00885330026 0x13c16380351032 0x2b945364051808e)) (q (w 0x11c00880130a36 0x22c4536407180a2 0x9f40bb40738a36 0x29f455c829b0526) (w 0x2044fc814105d2 0x147c02280731026 0x17d400880ef064a 0x1edc324866f11ca)))))) (q (q (q (q (q (w 0x231c34081991036 0x1c416380350026 0x162028c04700a2 0x146c57286dd05be) (w 0x16600880770026 0x16401fc03f0069 0x192433788e5058e 0x16600880510a66)) (q (w 0xfc28d8ae50519 0x192433788e5058e 0x14403b80590026 0x1312028c0110a66) (w 0x204c40b83cd08b6 0x208401b804d09ae 0x4c47586cd0176 0x1664588314809b))) (q (q (w 0x4428d8669008e 0x144005801300a2 0x1c64878546808f 0x5f4038845b0409) (w 0x23ac36680bb08fe 0x11c0098051009a 0x2612023c05100a6 0x6416c865d0b62)) (q (w 0x1ee40578627002e 0x129c0228817004a 0xd407783250a3e 0x80420581dd009e) (w 0x146c16388190346 0x19bc47287010a66 0x209441087b70c92 0x4400988c7008e)))) (q (q (q (w 0x139c4ba8a34802f 0x2c1c28a8757077a 0x1c0436e88130412 0x20844128585118e) (w 0x25d425740198026 0xba43bb87990bda 0x1d5a022c82505c6 0x1141b68493181a)) (q (w 0x20942c288c70e66 0x11600980011042 0x10441bf8b3b1261 0x1341448a86809b) (w 0x8245838757099a 0xc9428f80451026 0x161400b8019006a 0x146c1638821104a))) (q (q (w 0x231c38080470022 0x5e009864911ca 0xb643e6803111f9 0x364324866f0532) (w 0x16f43258455093a 0x7a417182990bda 0xb1c00b8077007e 0x19bc47280110a66)) (q (w 0x50c01b40118c92 0x11fc2cf806c802f 0x4400b80470026 0x1a44e480408033) (w 0x4402380170032 0xbdc00988c70e66 0x6741dd4011858e 0x161419e83b28027))))) (q (q (q (q (w 0x6613c89d6802f 0xb9419e87010765 0x9e4088859b118e 0x5c4446403192fa) (w 0x1fe41368802807f 0xdec03140458022 0x160c295875506b6 0x11e1b883e50af2)) (q (w 0x20041b08a570069 0x1c040238af9008a 0x40088803118e 0x67a023c30b0a3a) (w 0x854222404d86b6 0x632016c025005a 0x2cac29c85f10b42 0x13e3a186e706fe))) (q (q (w 0x111c45782a30ea9 0x15bc027842680a3 0x237c379889f078e 0x87c0288061009a) (w 0x202c2d9802d09be 0x20244758913167e 0xb600080470022 0xd41e581f90939)) (q (w 0x20044d880d912c2 0x2cfc40187f9005a 0x11c00087430e22 0x2cd400d402d8022) (w 0xc2c0168044808f 0x1160e38b6e805b 0x1a2c2718ab7101d 0xa0c37886db0f2a)))) (q (q (q (w 0x1bc1ad8755033e 0x9b2022c803008a 0x11428d88b105be 0xd0c40040459006) (w 0x443fc86dd008a 0xb429980010816 0xb600882490616 0x1fe4197823d1151)) (q (w 0xaa408740458022 0x232455f82330502 0x49c19783c51152 0x1e542b58044809b) (w 0x116008802d003a 0x6a027c3cb0519 0x1fe4454801b8502 0x49c00888050f66))) (q (q (w 0xb400e8795065e 0x44022880b0ff2 0xb600882490616 0x166c08887010205) (w 0x10ac3b94045918e 0x1984195811680a3 0x9e4324859b0222 0x1f1c437821100c3)) (q (w 0x166a038c01110d2 0xbdc0164073865e 0x182423987e280ef 0x1ee41e380af1462) (w 0xec421584a1084a 0x206c3db8a8d119a 0x1d5c037807f00f2 0x231c40e805b1406))))))) (q (q (q (q (q (q (w 0x1edc40d8819102e 0xc8c0008077004e 0x2d1203dc02d0a3a 0x184437b85571126) (w 0xcb403f80790c12 0x16c0578a030656 0x2da443087c50b36 0x198400988c70e02)) (q (w 0x213c5b4885b0c92 0xc0c4b4870f078e 0xdd40958c6511be 0x1dc01385f51482) (w 0x1474191856b0002 0x912040c07b005a 0x4ac06e849d01fe 0xb8c06c8a570a1a))) (q (q (w 0x1d408888fd0ed6 0x313c635886700de 0x1dc47581710c3e 0xb428e83230002) (w 0x1ee03d8081010f 0xb7c32f834b012d 0x180a040c02507ca 0x16c253807f02c6)) (q (w 0x1edc40d8819102e 0x53a044c02d0816 0x4c03082071476 0xb8c3878661109e) (w 0x4408888df0c92 0x9c36e80810a66 0x22e016800100ee 0x20436e812b0112)))) (q (q (q (w 0x403b8027005a 0x23603d85330ad6 0x233c21581d31441 0x40168323090a) (w 0x1022048c08d00f6 0x1ec299856b0112 0xee443340898122 0x5c424287db1102)) (q (w 0x23403d8077005a 0xc7203dc0890122 0xf1c276823f00e6 0x319446f830312d2) (w 0xc8c03d804f0256 0x25d2039c02d0a3a 0x9dc4548757181a 0x1edc40d82790c92))) (q (q (w 0x1cc0438089805a 0x3844c8407380f6 0x10c40a0861f181a 0x1edc40d881d11d6) (w 0x1b740958077005a 0xb42fa80810116 0x40398077004e 0x295c433408180f6)) (q (w 0x204044817118d6 0xcd436e812b005a 0x87a039c07b00e6 0xec1d384970bb6) (w 0x3d408a80cf188a 0x5bc01385df0376 0xc1447c8669000e 0xac0d4407b8f7e))))) (q (q (q (q (w 0x9c0168323004a 0x403b807b0cd2 0x60c0c88a568057 0x1cc05d802b0a8e) (w 0x1bfa015c0730016 0x1e4403829f0e3e 0x1c3c157807380fe 0x2bc46f859b00b6)) (q (w 0x206c59c81110f72 0xac2ec80110f6e 0x1dc0008027005a 0x292c10f407b804a) (w 0x125c031842707b2 0x84405781388103 0x2043b3800f0ec6 0x1d403c801303aa))) (q (q (w 0xcac19682e300de 0x166c08888290cc2 0x9c13c80110c92 0x136c03b802d004a) (w 0x17d403d80010056 0x2bc03f87dc801f 0x1ee402d8b35170a 0x208440f8b39104a)) (q (w 0xabc3a186e71036 0x1d601681110b36 0x220463887ef129d 0x5c40ea80af00f2) (w 0x1d426a8829065a 0x44433082af0026 0x9e400886490b36 0x9c015800f005a)))) (q (q (q (w 0x1d601280770002 0x32c23080b30b75 0x16c38782af00e6 0x44440b88df0b36) (w 0x443db881b1672 0xb401580010bb2 0x78c1d5838e80f7 0x1d7429e8b6d10c6)) (q (w 0x253c2ab82110626 0x1d0c37387ef035a 0x1fc403860d0d3a 0x231c380816100f2) (w 0x4ac26787888103 0x293c47e80e701b6 0xb4000829d025a 0xcb404081d4810f))) (q (q (w 0x166c0888829055e 0xb4205801104f2 0x4c04386490cc2 0xac03b86490cc2) (w 0x1d603a807b005a 0x171434b40818bea 0x1d045218439035a 0x166c1578b350416)) (q (w 0x4445c285850fea 0x206c410881f1672 0x198437381710026 0x1d0c24280750e02) (w 0xb401588c70c92 0xabc00b40758102 0x89c0b184a6802f 0x5c41282df102e)))))) (q (q (q (q (q (w 0x44403c86dd0256 0x206425c827900b6 0x1764205881b1042 0x231c38086810a66) (w 0xb432486610026 0x206000851b1162 0x58403082df18e1 0x14cc008827902e2)) (q (w 0x198400988c70e02 0x146c458802d0c92 0x277403040878002 0x4413c81610772) (w 0x231c3808533005a 0x14cc0408071010e 0xb432486610026 0x1c603b802b00ea))) (q (q (w 0xb44c08c0d0f51 0x12203ac0710056 0x1984108851901a6 0x75403a80498c92) (w 0xcac196884f0026 0x1c3c30f8661065e 0x23ac324859b0222 0x3c027807b11be)) (q (w 0xac00085d90022 0xb413c85f500e2 0x3c010828c801f 0x122007c0710002) (w 0x88c01f88891102 0x17640b8859b0222 0x224016802b0002 0x182010c071001e)))) (q (q (q (w 0x4c55b816118e2 0x1c0433082790112 0x14cc46386490d02 0xac008800f0042) (w 0x182a007c071005a 0x60c13c80c500de 0x9c01482db078e 0x11fc1088077000e)) (q (w 0x4016802b006e 0x7640008059001e 0x86007802b0a36 0xdc23f82111709) (w 0x3c036802d0056 0x151c09a839c804f 0xac23f8037005a 0xbbc007802100da))) (q (q (w 0x8401380291162 0xac0ec80010a36 0x3c0ec81fd001e 0x860378106801f) (w 0x3c008826b1005 0x9c007809c804f 0x212461e8730804f 0x235c2a987050e5a)) (q (w 0x1464023402b8c0e 0x49c01e832f11ae 0x1e543038681009a 0x201400e8809118e) (w 0xc2c00887f90f66 0x3c2af402d804e 0x9e43ad8829007b 0x3c0168027005e))))) (q (q (q (q (w 0x5842858a94807f 0x4c01e82790b36 0x181c4cd8939007e 0xef2016c02d001e) (w 0x25d4171851511da 0xfe017859b0222 0x49c197801b05b9 0x201400e8795009a)) (q (w 0x9c00887f90f66 0x65c3b6401b8616 0x97c3ad802f007e 0x24e400785f903d6) (w 0x1c1c08882790c0e 0xcbc1968211061e 0x24240b080610656 0x9e401e80130b36))) (q (q (w 0xb429980270022 0x181c49c899b0bb2 0x6c00087430e22 0x9e00882490037) (w 0xb60fd81f70145 0x19742a384551421 0x23ac36083870ffe 0xae4006403d8176)) (q (w 0xf406c82e1054a 0x5bc4e889d5005a 0xa4334800f02fa 0x440c487bf060a) (w 0x9d2006c1bb0a3a 0x1e1416d8547078e 0x194006847f0422 0x3c0be80070376)))) (q (q (q (w 0x181c37a80370cd2 0xc140b784150052 0x4400d81890f7e 0xe4161400d8002) (w 0x3d40678115182e 0x1efc1828669001a 0x4008801b0312 0x120433b400d804e)) (q (w 0xb62668501154a 0x624000816f001a 0x87a006c0110036 0xc1422888af1432) (w 0x3c47c86930a2a 0x6c0c4800102de 0x145c33140398022 0x258a01ecb4f05c2))) (q (q (w 0x81c23e85990b2a 0x116c01e81c10f92 0x87c1f182ef0a8e 0xc14003816f188a) (w 0x1c443038939004e 0x8ec00780bb0e86 0x400680110312 0xe400d86690f7e)) (q (w 0x5b41778546807b 0x19a40dd803d01b2 0x23ac30f8037004e 0x440c4823b02fa) (w 0x1efc01c8001001a 0x5bc08c801b001e 0x440c483050cd2 0xf600d87bf0002)))))))) (q (q (q (q (q (q (q (w 0xcc170811b0549 0x5bc00281df01f2 0x153a002c0110312 0x11fc28d8211074a) (w 0x8ec00283a3007a 0x3400386071272 0x3c01b86690072 0x6c0c487bf060a)) (q (w 0xb401380010022 0x624000816f0072 0x56a000c0110036 0x2002c0c7017e) (w 0x2e14447400d861a 0x270457b400f910e 0x202c445888d172e 0x2008c8c70e4a))) (q (q (w 0x894000401b868a 0xb60a38000804f 0x2019c1450001 0xc9c0004037827a) (w 0xf61a480008073 0x201fc00d0435 0x2bd40004047869e 0x13619080008093)) (q (w 0x2482027c3470001 0x345744059801a 0x1960068bf680c3 0x4ea036c00d0681) (w 0x2d4c0004071801a 0x1de006888280eb 0xaca000c0a90001 0x34039407b801a)))) (q (q (q (w 0x2d459f85ba801b 0x203a039c0e50166 0x203a040c809170a 0x21e00e87951386) (w 0x23f2040c0811015 0x23ac30f8169002a 0x256422d8368802b 0x1b0401a81131492)) (q (w 0x1564401408991d6 0x221c0db87688117 0x22345c88a70811b 0x122048c80f1112) (w 0x58401040938c62 0x24c380827909d6 0x8602488c70c92 0x2f4417580451011))) (q (q (w 0x1f24009811102c2 0x24e4463870104f2 0x17d410380458c0e 0xa2049c0490ad6) (w 0x2c4c473842b0a2a 0x81c5a6858304f2 0x181c49c88c70e02 0x1340c4816f0092)) (q (w 0x91c2ea40938126 0x136049804d169a 0x9e43e4848f04b9 0xdc430389390127) (w 0x2aba04ac0490a3a 0x264c23640978196 0x1e42df86a9100e 0x2f444d68617035a))))) (q (q (q (q (w 0xcf419c816104ba 0x4c02282790f92 0x24e446387010b36 0x276318840b0c0e) (w 0x9744d6815f14ad 0x181c49c82790f92 0x25404e80490176 0x15ac013844103ce)) (q (w 0x20204ac2070092 0x276008800f12fa 0xa45f6841f09fd 0x22845c280bd0eca) (w 0x24e4008800f0122 0x12404e860711ae 0x3e0268207012a 0x112026c07b02d1))) (q (q (w 0x1f3203dc56b0bea 0x964160404d809a 0x44413c805b055e 0x69c05781e70706) (w 0xe40008075051e 0x1ec0ce859b0652 0x237c303870f1272 0x1ee00780490a3a)) (q (w 0x6b404ac1f51689 0x2d3404fc2310b06 0x1e405786130baa 0x58402d800100fe) (w 0x9e40098329055e 0x231c380859b0222 0x12403d86071272 0x10c31e407b801e)))) (q (q (q (w 0x3cc1c682b10012 0x1240bf818302f6 0x1a0449c861b0312 0x2646386070e86) (w 0x3cc53880531149 0x1240bf818302f6 0x62430388d70012 0x27c1ff407b80f6)) (q (w 0x27e13c81610af6 0x2442c280950fb9 0x201c04f8011013a 0x26c000807f015e) (w 0x4c19482af02c2 0x235c2cd811104f2 0x181c32487011272 0x3c024851d118e))) (q (q (w 0x92c01c409580f6 0x40028038813b 0x162bd824b049a 0x115a04fc28f0071) (w 0x5bc28e8175000a 0x2ddc0a9808c800b 0x221a046c04916be 0x237c4ad808d0d72)) (q (w 0x16145a288a504f2 0x60c46387010092 0x140c0158846811b 0x210c17585e48057) (w 0x1fd4046802b110e 0x1400880910b0a 0x62413c801302c2 0x24e446b80950176)))))) (q (q (q (q (q (w 0x1ec46386070e02 0xd2002c049001e 0x290427580fd04b6 0x1474473809301e6) (w 0x1fea007c04904f2 0x81c12c8001015e 0x2a140cc800f0023 0xabc1948681000a)) (q (w 0x207435d859b0222 0x192404d807f00de 0x58430389390026 0x124463870104f2) (w 0x14dc593800c801f 0x231c3808b4500be 0x181c49c87c904f2 0x1fbc07380828057))) (q (q (w 0x1f240158241035a 0x44415786071272 0x192404d80790b36 0x231c380827902c2) (w 0x29fc01a81e70022 0x13ac03a83751002 0x3c40487fd1482 0x1aec04d806f00fe)) (q (w 0x17d400285d90a3a 0x23ac360861f0c92 0x24e400988df0e1e 0x44415783290c0e) (w 0x1c0413c81610b36 0x192007c049118e 0x25a015c23513d2 0x2d1443085b70b12)))) (q (q (q (w 0x17b42a884df0b7a 0xabc17185f101fa 0x1e403f859b0222 0x24e400986490136) (w 0x1c0413c81610c0e 0x29a02fc049118e 0x9416f84970076 0x17c01a836b09b6)) (q (w 0x1d9433f82c90a12 0x24c442878701e6 0x44410388e70f92 0x26c037881d0d76) (w 0x181c49c80130c92 0x2a14380827902c2 0x12446386810332 0x6b40e581aa804b))) (q (q (w 0x2bc30987fb0dda 0x17640cc80250002 0x1a0446f870f000a 0x166c08882af0652) (w 0x26c03c807f001e 0x181c49c80130c92 0x231c380827902c2 0x2dc17940258092)) (q (w 0x447e8801040e 0x3405780730196 0x26c0128b3f1016 0x19242fa80050bb2) (w 0x24e400988df0e1e 0x44415783290c0e 0x1c0413c81610b36 0x360078049118e))))) (q (q (q (q (w 0x3e11b89e900ed 0xcf443087e90359 0x19fc444837111fa 0x166c4a788e70126) (w 0x44417286810332 0x9e40b0805b00fe 0x24e400988c70e02 0x1fc00880258c0e)) (q (w 0x58419482e500b6 0x166c08880130332 0x1c04340851d04f2 0x463038939118e) (w 0x10e41e380c90989 0x200455688cd0876 0x21c1b8850d1006 0x1bc03f8079170e))) (q (q (w 0x207402d82790eaa 0x147400887b3100a 0x231c34088eb0d9a 0xee329803e8023) (w 0x17e44280171111 0x1fec10380af0001 0x1fc02f81cb11ce 0x58404d832905ca)) (q (w 0x166c08880130332 0x1c04340864904f2 0x63038939118e 0x23640378051170d) (w 0x16c3fa8a3904b2 0x203c59f80811016 0x43d988051012 0x231c38088df0de6)))) (q (q (q (w 0xb4a000c5d90022 0x2008c29305ca 0x60028049001a 0x14745e982e30731) (w 0x24e446387010176 0x72c3a1861b0c0e 0x360c480530052 0x236402b829507ad)) (q (w 0x213c2a3800d08fe 0x19a401484e30396 0x62405d800700a6 0x272006c8df0e1e) (w 0xbc3d34051840e 0x1240e586d31636 0x1f24147805080cb 0x5d40bf806505b2))) (q (q (w 0x2ec28e80ef0306 0x186c30389390312 0x11fa028c0490e86 0x1fc3ee806980d2) (w 0xb6412f82e70536 0x1945e980110f92 0x60c0ba817f02c2 0x2ec02480ef04f2)) (q (w 0x24e446387010312 0x1963a1861b0c0e 0x4024800d00a2 0x14943ee4001800a) (w 0x1cc075827300ae 0x187c3e68951009a 0x186c008871111d6 0x41a002c19d0e86))))))) (q (q (q (q (q (q (w 0x27a006c25904a6 0x9840264057840e 0x181c49c88eb0c3e 0x293434782d6809b) (w 0x20fc3dd80111282 0x2143a1861b1882 0x954022407b80f2 0x1162fa856b0092)) (q (w 0x21940d687e900d5 0x250411a81610332 0x253c0ce80210b36 0x1c0434082a7008a) (w 0x1fc0e58001118e 0x86024856b009a 0x116009887d0ff5 0xb6405b859b04f2))) (q (q (w 0x3bc28f897d0332 0x72c03f8021006a 0x187c00082a7009a 0x24e4463868111d6) (w 0x1243a1861b0c0e 0x25f444340218ad6 0x159a010c0490042 0xb8c2f482d701b2)) (q (w 0x1362e881b5069a 0x13401a8b1f17a5 0x1243a1861b0396 0x1544183404d8ba2) (w 0x1345428b450f0e 0x401080d50b06 0x12446387010d02 0x1360dc83fe8043)))) (q (q (q (w 0x134103851d0049 0x124000851d0042 0xee01d86108043 0x23a4173802b0f91) (w 0x17aa015c2790b36 0x203406a85d10b06 0x20143d985f50206 0x1a443f7406b85c6)) (q (w 0xcf410383c70f92 0x1ac407804d155a 0x288c275850d1002 0x23a40378079170e) (w 0x202413c859b00b6 0x15ac01087b3100a 0x1a0400082a70a3a 0x181c49c88c70e02))) (q (q (w 0xa1c14540218092 0x84c0ce85570a16 0x235c53883af0a4a 0x1360e588d90c0e) (w 0x8d402680790075 0xb9c3e4800502c2 0x9e42cd88e90026 0x24e446387010d02)) (q (w 0xa9c002c1cb0c0e 0x17c0aa88868077 0x166c47482eb0652 0x1a0401d87cf04f2) (w 0x28201dc8c70e02 0x9641bf842b13be 0x235c5458a6511c2 0x2362026c06f0c0e))))) (q (q (q (q (w 0x3421583c714de 0x203c04087f51472 0x2e1c026880d02aa 0x16c13c832900de) (w 0x202459f880b0b36 0x8401d87b3100a 0x181c32487010dea 0x360008049118e)) (q (w 0x181a010c1cb129d 0x394086403b9426 0x1bc2758b8680bf 0x144006408d8092) (w 0x19540218bec80a3 0x2f9c00440298052 0x15ac01c82bb14a6 0x3402880010036))) (q (q (w 0x81c13c80208003 0xa40c480490002 0x34032800d00a2 0x66419c800e8003) (w 0x22242cd8031004a 0x1a042b587cf10ea 0x1ef40334009918e 0x23f406c89d10fca)) (q (w 0x23ac30f851f006a 0x6643fd400d8242 0x1eec0088bd904f2 0x240e5800d107e) (w 0x540b480e500f2 0x48428e841b11fa 0x1a04475861f0002 0x186c3038939118e)))) (q (q (q (w 0x2ab2004c0490e86 0x143440188010daa 0x2e1c511808706e2 0x201402d827900de) (w 0x1b3434080090f66 0x147402488eb118e 0x1fea004c0010242 0x9e40cc82e5059a)) (q (w 0x21d4006c8e917b2 0x1f940d2400f8f9e 0x29041ba802d13b2 0x11200dc51d13a2) (w 0x444be82790332 0x3c0e5801b0b36 0x24e44638681002a 0x3643a1861b0c0e))) (q (q (w 0x23f4077803501ca 0x409080490012 0x2f6411a803e8043 0x1eec40386570f92) (w 0x5a403c8021177a 0x187c340893901ca 0x23ac463860711fa 0x409080490836)) (q (w 0x19c417d40218ad6 0xd407380e10c26 0x203453f801b03ce 0x166c157810300d6) (w 0x1d403c82790222 0x187c38080d902d2 0x231c47e80150ffa 0x48428e841b11d6)))))) (q (q (q (q (q (w 0x20143d985f50ad6 0x400480491012 0x1a0400740098042 0x543038939118e) (w 0x3e09088fd0092 0x3c0e580110009 0x409088fd00e6 0x243a187110c36)) (q (w 0x13437f40058092 0x166c13c8061055e 0x1c44463868111d2 0x202c4048b3f0e86) (w 0x1c7c332841b0ffa 0x1c4447e8073100e 0x409081690e86 0x24024864911ca))) (q (q (w 0x3e2fa80050f66 0x16ac1e38c870a7d 0x161451c825904aa 0x1b9c46387010102) (w 0x2cfc46f86f30e86 0x203c037880b1012 0x106c0b487fd001e 0x48432488e5000a)) (q (w 0x1602480010012 0xd4336883f0019 0x23f428f80d901ca 0x231c340808500fe) (w 0x1924330801311ca 0x9e40b087fa8013 0x1c04340859b0332 0xaa43248661118e)))) (q (q (q (w 0x1fc02f82d905ae 0x192433080130cde 0xf4c1bf831a801b 0x15c41e383f50852) (w 0x3e46f86f30142 0x231c3808b0d06dd 0xa4c172868c8023 0x183c353800f155e)) (q (w 0x21403f807900de 0x1240e1825902c6 0x11dc1d68270801f 0x2c9c34684910c96) (w 0x161c00780b70172 0x9640b080110b12 0x231c380800d04ae 0x198400988eb0d82))) (q (q (w 0xd40b180490c92 0x12400280090dba 0x1bb40d581ac801b 0x48c2a2883a801f) (w 0xb9400788070106 0x23a44be859b0332 0x1c043408085107e 0x198400988e5118e)) (q (w 0x3a008c1630c92 0xb7c17288630fd2 0x25f42cd81991162 0x3443c801911d2) (w 0x14cc00980090022 0x12403f851b000a 0x198446387010d02 0x95c4a0400d8c92))))) (q (q (q (q (w 0x46042884700f6 0x12432486610d89 0x5416688e8802b 0x1243e688c70d02) (w 0x16a006c00d002b 0x6602488050f66 0x22ec401401b801a 0x44440682b10086)) (q (w 0xff403140218092 0x22c42f685cf043e 0x1b4408882e30042 0x288c36e8035118e) (w 0x3400d806f170e 0x3600280490a36 0x4602480110029 0x20c0a784df1075))) (q (q (w 0xb8c17382e5001e 0x166c38088e502c6 0x231c32480090222 0x1eec41f85d90a66) (w 0x4400a8049010a 0xe4453a4011800a 0x1a7c403845f164e 0x1c040098161001e)) (q (w 0xb9c17286c10cc2 0x166c4758649118e 0x3e03f82790222 0x6e00886dd0009) (w 0x54007c97d001d 0x102c00285330092 0x4600d80350022 0x6e0248b870031)))) (q (q (q (w 0x33406b40258022 0x1bc51182e30a1a 0x9413c805b1572 0x4440287b30092) (w 0x62006c005001a 0x244c01040198022 0xd400c8a2311d6 0x4400680250dba)) (q (w 0x192a006c0050092 0xac40382c90172 0xb9c17285f7035a 0x166c34586610b1e) (w 0x192400480310222 0x2143dd883f0a66 0x5400680851092 0x2600280490ad6))) (q (q (w 0x1eec4248c610061 0x142998015010a 0x260048049001a 0x463e680ef06a9) (w 0x5600286dd0011 0xd4024840b001d 0x240088533002a 0x3e00d8009800a)) (q (w 0x295404680330f29 0x1a2c40287b300b6 0x1312008c0490c92 0x10e452b84a300fa) (w 0x2334546845b0762 0x102c40280111002 0x1b7401a88eb0d9a 0x244078005001e))))))))) (q (q (q (q (q (q (w 0x1e52008c56b001a 0x200c00ac01d14aa 0x124324868b0022 0x460068009101e) (w 0x23a42cd88bb002d 0x1a2c475891304f2 0x200c46387010c92 0x1b7401a87b30a66)) (q (w 0x4400a880b101e 0x203c02486490d16 0x24002800f001a 0x14942938b44800b) (w 0x1602380048013 0x2c9a006c04110e5 0x1c414d845f1642 0x97c02581c10392))) (q (q (w 0x5f45f28af30076 0x23ac360861f01de 0x1d0c38886490cc2 0x4c1ee800f8176) (w 0x60c26086490cc2 0x124002827902ea 0xec09080568023 0x1645f28af30406)) (q (w 0x14c334817d0a8e 0x23ac30f80ef0bea 0x1dc2d440158176 0x184c2a686570aa2) (w 0x19740e081c906fe 0x117401d825f0266 0x151c5f28af308b6 0x1b0430f80ef02fa)))) (q (q (q (w 0x192433088eb0d9a 0x5e05d88c70e02 0x15b200cc02f15c1 0x5400b85151452) (w 0x4432486610026 0x6240b7818304f2 0x462b58049000a 0x18e200bc9930e89)) (q (w 0xf3c2528745085e 0x2b5c22e80850cba 0x223c42487db08b6 0x1b34360861f10ce) (w 0x243c002401b91d6 0x62413c800e803b 0x198400981750306 0x7422b84d90c92))) (q (q (w 0x5d400880490982 0x8d4036401d800a 0x8614981c30076 0x22c5e9827913fe) (w 0x17d4029863d17ca 0x1a2c0ba81830312 0x192433080130cde 0x2ec46387010012)) (q (w 0x11740998016804b 0x151c2df84a515e6 0x1c384808902fa 0x23ac36686c10c3e) (w 0x6c32486610026 0x243a1805d004a 0x62407788c70e02 0x139426240178176))))) (q (q (q (q (w 0x117432e83ad0712 0x1b0430f801908b6 0x198400988eb0d9a 0x231c38080090c92) (w 0x3bc3a1805d0092 0x11e41af40198176 0x178c25282930386 0x211c3468bd31326)) (q (w 0x6462082790e5a 0x9400d8457002e 0x1c9402e80130012 0x1d0c330866f0e02) (w 0x5d400e8649118e 0x2ec0c480ef0022 0x460248533000a 0x7643381290f59))) (q (q (w 0x963d48a2f0f3d 0x4a40a689f110c5 0x1b3c579801d004a 0x23ac366861f000e) (w 0x7605d88c70e66 0xf74260800f0311 0x4c0ba818304f2 0x12400286490cc2)) (q (w 0x5f45178546801f 0x343fa842b0a2a 0x5bc0348279002a 0x12405d88c70e02) (w 0xd7a006c0050306 0x6413c8c611326 0xbac2df8bd30386 0x14c00e81570036)))) (q (q (q (w 0x24007800d002e 0x198433787010026 0x1240088649118e 0x1405d818901de) (w 0xbc56d40098a66 0x28ac3ad808517ca 0x2ec0c480ef0306 0x40908049000a)) (q (w 0x19a2004c0470012 0x146c184400d85de 0xe5422389a1008e 0x1241d483e5001a) (w 0x1433488f90012 0x340238000801b 0x3600286690066 0x3600683dd0009))) (q (q (w 0xdc28d85770071 0x268421081bb0612 0x13bc1478055092e 0x5bc024803d0406) (w 0x6243df866911f2 0x2ec22d865d06fe 0x13c01c400f800a 0x30ec2da4011804e)) (q (w 0xffa00ac517174e 0x4400a80230906 0x5bc3f88203051e 0xdfc0c487430e22) (w 0x4605d845b0cba 0x28ac265806f003d 0xa00ac8eb0d9a 0x4428d8309011e)))))) (q (q (q (w 0xdfc00780150242 0x240c480ef0cba 0x116c3df866911f2 0x1405d80490a8e) (w 0x82001c047001a 0x22c5e989ff02be 0x213c13c82eb002a 0x1c441bf84a90026)) (q (w 0x2b5c34586610cde 0x1c32487430112 0x151c22d86690296 0x2ec0c480ef0e12) (w 0xa4c3588810801f 0x16fc4e282791326 0x3c1d684a9094a 0x624077808915ae))) (q (q (w 0x116c47c80990816 0x231c38087090a8e 0x213c32486610026 0x1c05d87430e22) (w 0x140248003008e 0x22001c009001a 0xc003c0050016 0x19741bf80148007)) (q (w 0x62400080ef0242 0x151c22d80030012 0x11c00280bb001a 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108 h110
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2499601 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4040,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u110 (R u98 Z1942 98) 110),(R u110 Z3220 110)⟩,⟨⟨(R u15 Z318 15),Z4151,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u56 (R u32 Z1200 32) 56),(R u110 (R u98 Z2160 98) 110),Z3614⟩,⟨Z558,Z1428,(R u63 (R u15 Z2398 15) 63),Z3826⟩,⟨(R u15 Z786 15),Z1751,(R (R Z2752 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1053,(R (R Z2005 u111 111) u119 119),Z3339⟩,⟨Z384,Z1267,(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨Z618,(R u95 Z1475 95),Z2541,Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,(R u56 Z2872 56),Z3952⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4107,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),Z2039,Z3488⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),Z2276,Z3722⟩,⟨Z652,Z1525,Z2623,Z3882⟩,⟨Z917,(R u98 Z1838 98),(R u57 Z2968 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2083 57),Z3543⟩,⟨(R u15 Z519 15),(R Z1391 u123 123),(R u110 Z2364 110),Z3774⟩,⟨(R u15 Z729 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2681,Z3909⟩,⟨Z964,Z1887,(R (R Z3092 u59 59) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u98 Z1950 98),Z3317⟩,⟨⟨Z329,Z4157,Z329,Z329⟩,(R (R Z1230 u96 96) u120 120),Z2174,Z3618⟩,⟨Z565,Z1440,Z2435,Z3831⟩,⟨(R u32 Z794 32),Z1764,(R u56 Z2757 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,(R (R Z2010 u111 111) u119 119),Z3392⟩,⟨Z403,(R u18 Z1290 18),Z2229,Z3670⟩,⟨(R u15 Z622 15),Z1500,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),Z2046,Z3495⟩,⟨(R u65 Z450 65),Z1343,(R (R Z2300 u46 46) u61 61),Z3733⟩,⟨Z664,Z1536,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z934,Z1854,Z2977,Z4000⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,(R u95 Z1172 95),Z2103,Z3574⟩,⟨Z528,(R u32 Z1400 32),(R u110 Z2369 110),Z3789⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 (R u1 Z1666 1) 34),(R Z2699 u120 120),Z3916⟩,⟨(R u18 Z971 18),Z1894,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1038,Z1965,Z3323⟩,⟨Z336,Z1236,(R Z2193 u59 59),Z3633⟩,⟨Z599,Z1453,(R (R Z2459 u46 46) u64 64),Z3837⟩,⟨Z814,Z1769,(R u56 Z2769 56),Z3942⟩⟩,⟨⟨⟨Z139,Z4091,Z139,Z139⟩,Z1076,Z2016,Z3445⟩,⟨(R u1 Z417 1),(R u18 Z1302 18),Z2235,Z3691⟩,⟨(R u15 Z632 15),(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1129,(R Z2060 u120 120),Z3505⟩,⟨Z489,(R Z1362 u31 31),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨(R Z695 u46 46),(R u127 (R u95 Z1594 95) 127),Z2647,Z3899⟩,⟨Z938,Z1872,Z3004,Z4006⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4139,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u56 Z1186 56),Z2117,Z3586⟩,⟨Z532,(R u32 Z1406 32),(R u110 Z2375 110),Z3801⟩,⟨(R u15 Z778 15),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨(R u18 Z983 18),Z1905,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,(R Z1983 u55 55),Z3331⟩,⟨Z353,(R u57 Z1248 57),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3641⟩,⟨(R Z614 u108 108),(R (R Z1469 u31 31) u61 61),(R u57 Z2499 57),Z3842⟩,⟨(R (R Z824 u79 79) u96 96),Z1780,Z2789,Z3947⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,(R u18 Z1087 18),(R u56 Z2025 56),Z3463⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2241,Z3706⟩,⟨Z638,(R u32 Z1513 32),(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1141,(R u57 Z2070 57),Z3536⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u110 Z2359 110),Z3763⟩,⟨(R u110 Z716 110),(R u32 Z1618 32),Z2656,Z3904⟩,⟨Z951,Z1880,Z3071,Z4014⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4143,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u56 (R u32 Z1191 32) 56),(R u34 Z2132 34),Z3595⟩,⟨Z546,(R u32 Z1413 32),(R u63 Z2390 63),Z3813⟩,⟨(R u15 Z782 15),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R (R (R Z3198 u46 46) u61 61) u64 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),(R u110 Z3222 110)⟩,⟨⟨Z319,Z4152,Z319,Z319⟩,(R u56 (R u32 Z1202 32) 56),(R u110 (R u98 Z2161 98) 110),Z3615⟩,⟨(R Z559 u79 79),Z1429,(R u63 Z2399 63),Z3827⟩,⟨(R u32 (R u15 Z787 15) 32),Z1752,Z2753,Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R Z2006 u111 111),Z3341⟩,⟨Z400,(R Z1285 u121 121),Z2224,Z3661⟩,⟨(R u15 Z619 15),(R u95 Z1476 95),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),(R u56 Z2875 56),Z3953⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4108,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1103 82),Z2041,Z3489⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2294,Z3726⟩,⟨Z653,Z1532,Z2630,Z3883⟩,⟨Z922,(R u98 Z1841 98),(R u57 Z2969 57),Z3997⟩⟩,⟨⟨⟨Z244,Z4128,Z244,Z244⟩,(R u95 Z1157 95),Z2086,Z3559⟩,⟨Z522,Z1394,(R u110 Z2365 110),Z3784⟩,⟨(R u15 Z735 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2682,Z3910⟩,⟨Z966,Z1888,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4045,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1027,Z1958,Z3318⟩,⟨⟨Z330,Z4160,Z330,Z330⟩,(R (R Z1233 u96 96) u120 120),Z2179,Z3619⟩,⟨Z575,(R Z1441 u96 96),Z2453,Z3832⟩,⟨Z795,Z1765,Z2762,Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z2011,Z3397⟩,⟨Z404,(R u18 Z1293 18),Z2230,Z3684⟩,⟨Z628,(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u18 Z890 18),(R u34 Z1800 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2052,Z3496⟩,⟨(R u65 Z452 65),Z1344,(R Z2302 u61 61),Z3735⟩,⟨Z671,Z1545,(R Z2643 u119 119),Z3895⟩,⟨Z935,Z1860,Z2978,Z4002⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,(R Z1178 u119 119),(R (R Z2114 u97 97) u121 121),Z3575⟩,⟨(R u15 Z529 15),(R u32 Z1401 32),(R u110 Z2370 110),Z3792⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 (R u1 Z1668 1) 34),Z2700,Z3917⟩,⟨(R u18 Z972 18),Z1898,(R (R Z3119 u123 123) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4053,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,Z1971,Z3325⟩,⟨Z342,(R u57 Z1239 57),(R Z2195 u59 59),Z3635⟩,⟨Z608,Z1455,(R Z2460 u64 64),Z3839⟩,⟨Z816,Z1777,Z2778,Z3943⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u18 Z1077 18),(R u56 Z2017 56),Z3456⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2236,Z3696⟩,⟨(R u15 Z633 15),Z1506,Z2594,Z3873⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R u57 Z2932 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1130,(R Z2063 u120 120),Z3517⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),(R u110 Z2356 110),Z3759⟩,⟨Z702,(R u127 (R u95 Z1597 95) 127),(R u56 Z2652 56),Z3900⟩,⟨Z940,Z1874,Z3007,Z4007⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4140,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u32 Z1187 32),(R u34 Z2119 34),Z3589⟩,⟨Z536,(R u32 Z1407 32),(R u110 Z2380 110),Z3803⟩,⟨(R u15 Z779 15),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨(R u18 Z984 18),(R u34 Z1906 34),(R (R Z3123 u108 108) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1048,(R Z1984 u55 55),Z3333⟩,⟨Z377,(R u57 Z1251 57),(R (R Z2218 u108 108) u111 111),Z3642⟩,⟨(R Z615 u108 108),(R (R Z1470 u31 31) u61 61),Z2511,Z3845⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R Z2802 u120 120),Z3949⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,(R u18 Z1088 18),(R u56 Z2028 56),Z3464⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2242,Z3716⟩,⟨Z643,(R u32 Z1514 32),(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4124,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),(R u57 Z2076 57),Z3538⟩,⟨(R u15 Z513 15),(R u95 Z1372 95),(R u110 Z2361 110),Z3764⟩,⟨Z718,(R u32 Z1620 32),(R u56 Z2664 56),Z3906⟩,⟨Z961,Z1881,Z3085,Z4015⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4144,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u56 Z1192 56),(R u110 (R u98 Z2148 98) 110),Z3596⟩,⟨Z547,Z1418,(R u63 (R u15 Z2392 15) 63),Z3816⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R (R Z3199 u61 61) u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R u110 (R u98 Z1948 98) 110),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4153,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1211,(R u98 Z2163 98),Z3616⟩,⟨(R Z560 u79 79),Z1430,(R u63 (R u15 Z2401 15) 63),Z3829⟩,⟨(R u32 Z791 32),Z1754,(R u56 Z2755 56),Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,(R (R Z2008 u111 111) u119 119),Z3384⟩,⟨Z401,(R Z1286 u121 121),Z2226,Z3663⟩,⟨(R u15 Z620 15),(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),(R u56 Z2878 56),Z3954⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2042,Z3491⟩,⟨(R u65 Z447 65),Z1337,(R (R Z2297 u46 46) u61 61),Z3730⟩,⟨Z654,Z1533,Z2636,Z3884⟩,⟨Z924,(R Z1850 u108 108),(R u57 Z2971 57),Z3998⟩⟩,⟨⟨⟨Z275,Z4131,Z275,Z275⟩,(R u95 Z1166 95),Z2091,Z3560⟩,⟨(R u15 Z524 15),(R u32 Z1395 32),(R u110 Z2367 110),Z3786⟩,⟨(R u15 Z737 15),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2693,Z3912⟩,⟨Z967,Z1892,(R (R Z3094 u59 59) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1959,Z3319⟩,⟨⟨Z332,Z4161,Z332,Z332⟩,(R (R Z1234 u96 96) u120 120),Z2185,Z3620⟩,⟨Z594,Z1447,(R (R Z2456 u46 46) u64 64),Z3833⟩,⟨(R u32 Z796 32),Z1766,(R u56 Z2767 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,Z2013,Z3424⟩,⟨Z405,(R u18 Z1297 18),Z2231,Z3686⟩,⟨(R u15 Z630 15),(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),Z2055,Z3498⟩,⟨Z455,Z1349,(R u110 Z2307 110),Z3739⟩,⟨Z674,Z1546,(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨Z936,Z1866,Z2991,Z4004⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4135,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,(R (R Z2115 u97 97) u121 121),Z3577⟩,⟨(R u15 Z530 15),Z1403,(R u110 Z2371 110),Z3799⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 (R u1 Z1669 1) 34),Z2706,Z3918⟩,⟨(R u18 Z974 18),(R Z1900 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,(R Z1979 u55 55),Z3327⟩,⟨Z345,(R u57 Z1242 57),(R Z2196 u59 59),Z3637⟩,⟨Z612,Z1464,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3840⟩,⟨Z818,Z1778,Z2787,Z3944⟩⟩,⟨⟨⟨Z175,Z4099,Z175,Z175⟩,(R u18 Z1081 18),(R u56 Z2019 56),Z3460⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),Z2239,Z3697⟩,⟨(R u15 Z634 15),Z1510,Z2598,Z3874⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4119,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1132,Z2064,Z3521⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),(R u110 Z2357 110),Z3760⟩,⟨(R u110 Z704 110),(R (R u95 (R Z1600 u79 79) 95) u96 96),(R u56 Z2653 56),Z3901⟩,⟨Z941,Z1875,(R Z3015 u121 121),Z4008⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4141,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u56 Z1189 56),(R u34 Z2125 34),Z3591⟩,⟨Z541,(R u32 Z1411 32),(R u63 Z2385 63),Z3806⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z3177,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z1985,Z3335⟩,⟨Z378,(R u57 Z1254 57),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3644⟩,⟨(R Z616 u108 108),(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u121 121),Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R Z2805 u120 120),Z3950⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4105,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1089 18),(R u56 Z2031 56),Z3465⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),Z2245,Z3718⟩,⟨Z650,(R u32 Z1515 32),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2965,Z3994⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),Z2077,Z3540⟩,⟨(R u15 Z517 15),(R u95 Z1373 95),(R u110 Z2362 110),Z3765⟩,⟨(R u15 Z725 15),(R u32 Z1623 32),(R u56 Z2665 56),Z3907⟩,⟨Z962,Z1882,Z3087,Z4016⟩⟩,⟨⟨⟨Z316,Z4149,Z316,Z316⟩,(R u56 (R u32 Z1197 32) 56),(R u98 Z2151 98),Z3602⟩,⟨Z548,Z1423,(R u63 Z2394 63),Z3817⟩,⟨(R u15 Z784 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2750 u119 119) u125 125),Z3929⟩,⟨(R u82 Z1000 82),(R u110 (R u98 Z1936 98) 110),(R (R (R Z3200 u46 46) u61 61) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u110 (R u98 Z1949 98) 110),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z323,Z4156,Z323,Z323⟩,Z1214,Z2170,Z3617⟩,⟨(R Z564 u79 79),Z1436,(R u63 (R u15 Z2402 15) 63),Z3830⟩,⟨(R u32 Z793 32),Z1763,(R u56 Z2756 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,(R (R Z2009 u111 111) u119 119),Z3385⟩,⟨Z402,Z1288,Z2228,Z3665⟩,⟨(R u15 Z621 15),(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2044,Z3493⟩,⟨(R u65 Z449 65),Z1341,(R (R Z2299 u46 46) u61 61),Z3732⟩,⟨Z663,Z1534,(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z926,Z1852,(R u57 Z2972 57),Z3999⟩⟩,⟨⟨⟨Z276,Z4132,Z276,Z276⟩,(R u95 Z1169 95),Z2094,Z3572⟩,⟨(R u15 Z525 15),(R u32 Z1399 32),(R u110 Z2368 110),Z3787⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 (R u1 Z1663 1) 34),(R Z2696 u120 120),Z3913⟩,⟨Z970,Z1893,(R (R Z3096 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4049,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1037,Z1962,Z3321⟩,⟨⟨Z333,Z4167,Z333,Z333⟩,Z1235,(R Z2191 u59 59),Z3632⟩,⟨Z597,Z1452,(R (R Z2458 u46 46) u64 64),Z3835⟩,⟨(R u32 Z797 32),Z1768,(R u56 Z2768 56),Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1072,(R u56 Z2014 56),Z3427⟩,⟨Z406,(R u18 Z1299 18),Z2233,Z3688⟩,⟨(R u15 Z631 15),(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R Z2058 u120 120),Z3500⟩,⟨Z486,Z1355,(R u110 Z2309 110),Z3756⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3898⟩,⟨Z937,Z1867,Z3003,Z4005⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,(R u32 Z1184 32),(R (R Z2116 u97 97) u121 121),Z3579⟩,⟨(R u15 Z531 15),Z1404,(R u110 Z2374 110),Z3800⟩,⟨Z777,(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨(R u18 Z981 18),(R Z1903 u97 97),(R (R Z3121 u108 108) u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1044,(R Z1982 u55 55),Z3328⟩,⟨(R Z347 u79 79),Z1247,Z2211,Z3639⟩,⟨(R Z613 u108 108),(R Z1468 u31 31),Z2488,Z3841⟩,⟨Z821,Z1779,Z2788,Z3945⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,(R u18 Z1083 18),(R u56 Z2021 56),Z3462⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2240,Z3703⟩,⟨Z637,(R u32 Z1512 32),Z2604,Z3875⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1135,(R u57 Z2067 57),Z3524⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R u110 Z2358 110),Z3762⟩,⟨(R u110 Z715 110),(R u32 Z1617 32),(R u56 Z2654 56),Z3902⟩,⟨Z950,Z1877,(R Z3016 u121 121),Z4013⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4142,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1190 32),(R u34 Z2131 34),Z3593⟩,⟨Z542,(R u32 Z1412 32),(R u63 Z2388 63),Z3810⟩,⟨(R u15 Z781 15),(R u98 Z1737 98),Z2745,Z3924⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z3195,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1052,Z1988,Z3337⟩,⟨Z380,Z1256,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3649⟩,⟨(R Z617 u108 108),(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,(R u56 Z2871 56),Z3951⟩⟩,⟨⟨⟨Z194,Z4106,Z194,Z194⟩,(R u18 Z1093 18),Z2033,Z3467⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),Z2247,Z3719⟩,⟨Z651,(R u32 Z1516 32),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R u57 Z2966 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2080 57),Z3542⟩,⟨(R u15 Z518 15),(R u95 Z1384 95),(R u110 Z2363 110),Z3773⟩,⟨(R u15 Z726 15),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2671,Z3908⟩,⟨Z963,Z1886,Z3091,Z4017⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4150,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1199 32),(R u98 Z2152 98),Z3613⟩,⟨Z554,Z1424,(R u63 Z2396 63),Z3823⟩,⟨(R u32 (R u15 Z785 15) 32),Z1746,(R Z2751 u125 125),Z3930⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R (R Z3201 u46 46) u61 61) u64 64),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
